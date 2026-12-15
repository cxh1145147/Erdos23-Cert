# Erdos23-Cert 统一形式化构建与核验门禁
# 用法：pwsh -ExecutionPolicy Bypass -File scripts/verify_all.ps1

$ErrorActionPreference = "Stop"
$RepoRoot = Split-Path -Parent $PSScriptRoot
$LeanDir = Join-Path $RepoRoot "lean"

$AllowedAxioms = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::Ordinal)
foreach ($ax in @("propext", "Classical.choice", "Quot.sound")) {
    [void]$AllowedAxioms.Add($ax)
}

function Strip-LeanComments {
    param([string]$Text)
    # 简易剥离块注释与单行注释，避免文档注释中提及 sorry 等关键词引起误报
    $noBlock = [regex]::Replace($Text, "/-[\s\S]*?-/", "")
    $noLine = [regex]::Replace($noBlock, "--[^\r\n]*", "")
    return $noLine
}

function Assert-NoForbiddenTokens {
    param([string]$RootDir)
    $pattern = "\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b"
    $leanFiles = Get-ChildItem -Path $RootDir -Filter "*.lean" -Recurse | Where-Object {
        $_.FullName -notmatch "[\\/]WIP[\\/]"
    }
    $violations = @()
    foreach ($f in $leanFiles) {
        $raw = Get-Content -Path $f.FullName -Raw
        $clean = Strip-LeanComments -Text $raw
        $matches = [regex]::Matches($clean, $pattern)
        foreach ($m in $matches) {
            $violations += ("{0}: forbidden token '{1}'" -f $f.FullName, $m.Value)
        }
    }
    if ($violations.Count -gt 0) {
        $violations | ForEach-Object { Write-Error $_ }
        throw ("Found {0} forbidden token(s) in formal Lean modules." -f $violations.Count)
    }
    Write-Host ("Scanned {0} Lean file(s): no sorry/admit/axiom/native_decide/implemented_by/unsafe found." -f $leanFiles.Count) -ForegroundColor Green
}

function Assert-AxiomAudit {
    param(
        [string[]]$Lines,
        [string[]]$ExpectedTheorems
    )
    $text = ($Lines -join "`n")
    if ($text -cmatch "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler") {
        throw "Axiom audit failed: detected forbidden axiom (sorryAx / ofReduceBool / trustCompiler)!"
    }
    $found = [System.Collections.Generic.Dictionary[string, string[]]]::new([System.StringComparer]::Ordinal)
    foreach ($line in $Lines) {
        if ($line -cmatch "'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]") {
            $thm = $Matches[1]
            $raw = $Matches[2]
            $axioms = @()
            foreach ($part in ($raw -split ",")) {
                $tok = $part.Trim()
                if ($tok) {
                    if (-not $AllowedAxioms.Contains($tok)) {
                        throw "Axiom audit failed: theorem '$thm' uses non-standard axiom '$tok'"
                    }
                    $axioms += $tok
                }
            }
            $found[$thm] = $axioms
        } elseif ($line -cmatch "'([^']+)'\s+does not depend on any axioms") {
            $found[$Matches[1]] = @()
        }
    }
    foreach ($exp in $ExpectedTheorems) {
        if (-not $found.ContainsKey($exp)) {
            throw "Axiom audit failed: missing expected theorem '$exp' in #print axioms output"
        }
    }
    Write-Host ("Verified {0}/{1} expected theorem(s) strictly within [propext, Classical.choice, Quot.sound]" -f $ExpectedTheorems.Count, $ExpectedTheorems.Count) -ForegroundColor Green
}

Write-Host "=== [1/3] 正式 Lean 模块禁用词静态扫描 ===" -ForegroundColor Cyan
Assert-NoForbiddenTokens -RootDir (Join-Path $LeanDir "Erdos23")

Write-Host "=== [2/3] Lean 4 + Mathlib 构建 (lake build) ===" -ForegroundColor Cyan
Push-Location $LeanDir
try {
    lake build
    if ($LASTEXITCODE -ne 0) { throw "lake build failed with exit code $LASTEXITCODE" }

    Write-Host "=== [3/3] 公理白名单审计 (AuditAxioms.lean) ===" -ForegroundColor Cyan
    $auditOut = lake env lean AuditAxioms.lean 2>&1 | ForEach-Object { "$_" }
    if ($LASTEXITCODE -ne 0) {
        $auditOut | ForEach-Object { Write-Host $_ }
        throw "AuditAxioms.lean failed with exit code $LASTEXITCODE"
    }
    $auditOut | ForEach-Object { Write-Host $_ }

    # 随阶段推进，将新完成的正式定理加入此处白名单校验
    $expectedTheorems = @(
        "Erdos23.erdos_23_n0",
        "Erdos23.hasCut_of_card_five",
        "Erdos23.erdos_23_n1",
        "Erdos23.erdos_23_n1_tight",
        "Erdos23.hasCut_of_card_ten",
        "Erdos23.erdos_23_n2",
        "Erdos23.hasCut_of_card_fifteen",
        "Erdos23.erdos_23_n3",
        "Erdos23.erdos_23_le_three",
        "Erdos23.blowupC5_cliqueFree_three",
        "Erdos23.blowupC5_tight",
        "Erdos23.erdos_23_tight_all",
        "Erdos23.erdos_23_n3_tight"
    )
    Assert-AxiomAudit -Lines $auditOut -ExpectedTheorems $expectedTheorems
} finally {
    Pop-Location
}

Write-Host ""
Write-Host "ALL CHECKS PASSED: Lean build + forbidden-token scan + strict #print axioms audit!" -ForegroundColor Green
