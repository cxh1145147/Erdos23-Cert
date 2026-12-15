# Erdos23-Cert 统一形式化构建与核验门禁
# 用法：pwsh -ExecutionPolicy Bypass -File scripts/verify_all.ps1

$ErrorActionPreference = "Stop"
$RepoRoot = Split-Path -Parent $PSScriptRoot
$LeanDir = Join-Path $RepoRoot "lean"
$ExpectedSpecSha256 = "0e320fe891d047f43634df194928c5e5bc9884d3682fd5ada63ac0efaa462737"

$AllowedAxioms = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::Ordinal)
foreach ($ax in @("propext", "Classical.choice", "Quot.sound")) {
    [void]$AllowedAxioms.Add($ax)
}

function Assert-FrozenSpec {
    param([string]$Path)
    $spec = [System.IO.File]::ReadAllText($Path).Replace("`r`n", "`n")
    $sha256 = [System.Security.Cryptography.SHA256]::Create()
    try {
        $bytes = [System.Text.Encoding]::UTF8.GetBytes($spec)
        $actual = [System.Convert]::ToHexString($sha256.ComputeHash($bytes)).ToLowerInvariant()
    } finally {
        $sha256.Dispose()
    }
    if ($actual -cne $ExpectedSpecSha256) {
        throw "Frozen Spec.lean changed: expected $ExpectedSpecSha256, got $actual. Review the specification change before updating the pinned digest."
    }
    Write-Host "Frozen Spec.lean digest verified." -ForegroundColor Green
}

function Strip-LeanComments {
    param([string]$Text)
    # 词法级剥离 Lean 嵌套块注释 /- ... -/ 与单行注释 -- ...（保留字符串字面量，避免误报或漏报）
    $sb = [System.Text.StringBuilder]::new($Text.Length)
    $i = 0
    $n = $Text.Length
    $blockDepth = 0
    $inLine = $false
    $inString = $false
    while ($i -lt $n) {
        $ch = $Text[$i]
        $next = if ($i + 1 -lt $n) { $Text[$i + 1] } else { [char]0 }
        if ($inLine) {
            if ($ch -eq "`n") {
                $inLine = $false
                [void]$sb.Append($ch)
            }
            $i++
            continue
        }
        if ($blockDepth -gt 0) {
            if ($ch -eq '/' -and $next -eq '-') {
                $blockDepth++
                $i += 2
                continue
            }
            if ($ch -eq '-' -and $next -eq '/') {
                $blockDepth--
                [void]$sb.Append(' ')
                $i += 2
                continue
            }
            if ($ch -eq "`n") { [void]$sb.Append($ch) }
            $i++
            continue
        }
        if ($inString) {
            [void]$sb.Append($ch)
            if ($ch -eq '\' -and $i + 1 -lt $n) {
                [void]$sb.Append($next)
                $i += 2
                continue
            }
            if ($ch -eq '"') { $inString = $false }
            $i++
            continue
        }
        if ($ch -eq '-' -and $next -eq '-') {
            $inLine = $true
            $i += 2
            continue
        }
        if ($ch -eq '/' -and $next -eq '-') {
            $blockDepth = 1
            $i += 2
            continue
        }
        if ($ch -eq '"') {
            $inString = $true
            [void]$sb.Append($ch)
            $i++
            continue
        }
        [void]$sb.Append($ch)
        $i++
    }
    return $sb.ToString()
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

function Write-ArtifactDigests {
    param([string]$RootDir)
    $relPaths = @(
        "lean/lean-toolchain",
        "lean/lake-manifest.json",
        "lean/Erdos23.lean",
        "lean/AuditAxioms.lean",
        "lean/Erdos23/Spec.lean",
        "lean/Erdos23/Sanity.lean",
        "lean/Erdos23/FlipArithmetic.lean",
        "lean/Erdos23/CutBasic.lean",
        "lean/Erdos23/GreedyCut.lean",
        "lean/Erdos23/NeighborhoodFlip.lean",
        "lean/Erdos23/CaseN3.lean",
        "lean/Erdos23/BlowupC5.lean",
        "lean/Erdos23/CaseN12.lean"
    )
    $sha256 = [System.Security.Cryptography.SHA256]::Create()
    try {
        foreach ($rel in $relPaths) {
            $full = Join-Path $RootDir $rel
            $txt = [System.IO.File]::ReadAllText($full).Replace("`r`n", "`n")
            $hash = [System.Convert]::ToHexString($sha256.ComputeHash([System.Text.Encoding]::UTF8.GetBytes($txt))).ToLowerInvariant()
            Write-Host ("  {0,-35} {1}" -f $rel, $hash)
        }
    } finally {
        $sha256.Dispose()
    }
}

Write-Host "=== [1/5] 冻结规格与源码摘要检查 (LF-normalized SHA-256) ===" -ForegroundColor Cyan
Assert-FrozenSpec -Path (Join-Path $LeanDir "Erdos23/Spec.lean")
Write-ArtifactDigests -RootDir $RepoRoot

Write-Host "=== [2/5] 正式 Lean 模块禁用词静态扫描 ===" -ForegroundColor Cyan
Assert-NoForbiddenTokens -RootDir (Join-Path $LeanDir "Erdos23")

Write-Host "=== [3/5] Lean 4 + Mathlib 构建 (lake build) ===" -ForegroundColor Cyan
Push-Location $LeanDir
try {
    lake build
    if ($LASTEXITCODE -ne 0) { throw "lake build failed with exit code $LASTEXITCODE" }

    Write-Host "=== [4/5] 公理白名单审计 (AuditAxioms.lean) ===" -ForegroundColor Cyan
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

    Write-Host "=== [5/5] 单线程内核重放 (leanchecker) ===" -ForegroundColor Cyan
    $previousLeanThreads = $env:LEAN_NUM_THREADS
    try {
        $env:LEAN_NUM_THREADS = "1"
        lake env leanchecker -v Erdos23
        if ($LASTEXITCODE -ne 0) { throw "leanchecker failed with exit code $LASTEXITCODE" }
    } finally {
        $env:LEAN_NUM_THREADS = $previousLeanThreads
    }
} finally {
    Pop-Location
}

Write-Host ""
Write-Host "ALL CHECKS PASSED: frozen specification + source scan + Lean build + axiom audit + kernel replay!" -ForegroundColor Green
