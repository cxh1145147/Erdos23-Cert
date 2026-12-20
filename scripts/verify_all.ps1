# Erdos23-Cert unified build and kernel verification gate
# Usage: pwsh -NoProfile -ExecutionPolicy Bypass -File scripts/verify_all.ps1
# Optional switches: -IncludeNumericalAudit -IncludePythonChecks -FreshReplay

param(
    [switch]$IncludeNumericalAudit,
    [switch]$IncludePythonChecks,
    [switch]$FreshReplay
)

$ErrorActionPreference = "Stop"
$RepoRoot = Split-Path -Parent $PSScriptRoot
$LeanDir = Join-Path $RepoRoot "lean"
$ExpectedSpecSha256 = "0e320fe891d047f43634df194928c5e5bc9884d3682fd5ada63ac0efaa462737"

$AllowedAxioms = [System.Collections.Generic.HashSet[string]]::new(
    [System.StringComparer]::Ordinal)
foreach ($ax in @("propext", "Classical.choice", "Quot.sound")) {
    [void]$AllowedAxioms.Add($ax)
}

function Get-ProjectLeanFiles {
    param([string]$RootDir)
    return @(Get-ChildItem -Path $RootDir -Filter "*.lean" -Recurse | Where-Object {
        $_.FullName -notmatch "[\\/](\.lake|WIP)[\\/]"
    } | Sort-Object -Property FullName)
}

function Assert-FrozenSpec {
    param([string]$Path)
    $spec = [System.IO.File]::ReadAllText($Path).Replace("`r`n", "`n")
    $sha256 = [System.Security.Cryptography.SHA256]::Create()
    try {
        $bytes = [System.Text.Encoding]::UTF8.GetBytes($spec)
        $actual = [System.Convert]::ToHexString(
            $sha256.ComputeHash($bytes)).ToLowerInvariant()
    } finally { $sha256.Dispose() }
    if ($actual -cne $ExpectedSpecSha256) {
        throw "Frozen Spec.lean changed: expected $ExpectedSpecSha256, got $actual."
    }
    Write-Host "Frozen Spec.lean digest verified." -ForegroundColor Green
}

function Strip-LeanComments {
    param([string]$Text)
    # Lexically strip Lean nested block comments /- ... -/ and line comments -- ...
    # while preserving string literals to prevent false positives or missed tokens.
    $sb = [System.Text.StringBuilder]::new($Text.Length)
    $i = 0; $n = $Text.Length
    $blockDepth = 0; $inLine = $false; $inString = $false
    while ($i -lt $n) {
        $ch = $Text[$i]
        $next = if ($i + 1 -lt $n) { $Text[$i + 1] } else { [char]0 }
        if ($inLine) {
            if ($ch -eq "`n") { $inLine = $false; [void]$sb.Append($ch) }
            $i++; continue
        }
        if ($blockDepth -gt 0) {
            if ($ch -eq '/' -and $next -eq '-') { $blockDepth++; $i += 2; continue }
            if ($ch -eq '-' -and $next -eq '/') {
                $blockDepth--; [void]$sb.Append(' '); $i += 2; continue
            }
            if ($ch -eq "`n") { [void]$sb.Append($ch) }
            $i++; continue
        }
        if ($inString) {
            [void]$sb.Append($ch)
            if ($ch -eq '\' -and $i + 1 -lt $n) {
                [void]$sb.Append($next); $i += 2; continue
            }
            if ($ch -eq '"') { $inString = $false }
            $i++; continue
        }
        if ($ch -eq '-' -and $next -eq '-') { $inLine = $true; $i += 2; continue }
        if ($ch -eq '/' -and $next -eq '-') { $blockDepth = 1; $i += 2; continue }
        if ($ch -eq '"') { $inString = $true; [void]$sb.Append($ch); $i++; continue }
        [void]$sb.Append($ch); $i++
    }
    return $sb.ToString()
}

function Assert-NoForbiddenTokens {
    param([string]$RootDir)
    $pattern = "\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|" +
               "sorryAx|ofReduceBool|trustCompiler)\b|decide\s*\+native"
    $leanFiles = Get-ProjectLeanFiles -RootDir $RootDir
    $violations = @()
    foreach ($f in $leanFiles) {
        $clean = Strip-LeanComments -Text (Get-Content -Path $f.FullName -Raw)
        foreach ($m in [regex]::Matches($clean, $pattern)) {
            $violations += ("{0}: forbidden token '{1}'" -f $f.FullName, $m.Value)
        }
    }
    if ($violations.Count -gt 0) {
        $violations | ForEach-Object { Write-Error $_ }
        throw ("Found {0} forbidden token(s) in formal Lean modules." -f $violations.Count)
    }
    $msg = "Scanned {0} Lean file(s): no forbidden tokens found."
    Write-Host ($msg -f $leanFiles.Count) -ForegroundColor Green
}

function Assert-AxiomAudit {
    param([string[]]$Lines, [string[]]$ExpectedTheorems)
    $text = ($Lines -join "`n")
    if ($text -cmatch "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler") {
        throw "Axiom audit failed: detected forbidden axiom!"
    }
    $found = [System.Collections.Generic.Dictionary[string, string[]]]::new(
        [System.StringComparer]::Ordinal)
    foreach ($line in $Lines) {
        if ($line -cmatch "'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]") {
            $thm = $Matches[1]; $axioms = @()
            if ($found.ContainsKey($thm)) {
                throw "Axiom audit failed: duplicate entry for '$thm'"
            }
            foreach ($part in ($Matches[2] -split ",")) {
                $tok = $part.Trim()
                if ($tok) {
                    if (-not $AllowedAxioms.Contains($tok)) {
                        throw "Axiom audit failed: '$thm' uses disallowed axiom '$tok'"
                    }
                    $axioms += $tok
                }
            }
            $found[$thm] = $axioms
        } elseif ($line -cmatch "'([^']+)'\s+does not depend on any axioms") {
            $thm = $Matches[1]
            if ($found.ContainsKey($thm)) {
                throw "Axiom audit failed: duplicate entry for '$thm'"
            }
            $found[$thm] = @()
        }
    }
    $expectedSet = [System.Collections.Generic.HashSet[string]]::new(
        [System.StringComparer]::Ordinal)
    foreach ($exp in $ExpectedTheorems) {
        [void]$expectedSet.Add($exp)
        if (-not $found.ContainsKey($exp)) {
            throw "Axiom audit failed: missing expected theorem '$exp'"
        }
    }
    foreach ($k in $found.Keys) {
        if (-not $expectedSet.Contains($k)) {
            throw "Axiom audit failed: unexpected extra theorem '$k'"
        }
    }
    $msg = "Verified {0}/{1} expected theorem(s) strictly within " +
           "[propext, Classical.choice, Quot.sound]"
    Write-Host ($msg -f $found.Count, $ExpectedTheorems.Count) -ForegroundColor Green
}

function Assert-LeanCheckerModules {
    param([string[]]$Lines, [string]$LeanRoot)
    $replayed = [System.Collections.Generic.HashSet[string]]::new(
        [System.StringComparer]::Ordinal)
    foreach ($line in $Lines) {
        if ($line -cmatch "^replaying\s+(\S+)$") { [void]$replayed.Add($Matches[1]) }
    }
    $expected = @("Erdos23") + @(
        Get-ChildItem -Path (Join-Path $LeanRoot "Erdos23") -Filter "*.lean" |
            Sort-Object -Property BaseName |
            ForEach-Object { "Erdos23.$($_.BaseName)" }
    )
    foreach ($mod in $expected) {
        if (-not $replayed.Contains($mod)) {
            throw "leanchecker failed to replay expected module '$mod'"
        }
    }
    $msg = "Verified leanchecker replayed {0}/{1} Erdos23 module(s)."
    Write-Host ($msg -f $expected.Count, $expected.Count) -ForegroundColor Green
}

function Write-ArtifactDigests {
    param([string]$RootDir, [string]$LeanRoot)
    $static = @(
        "lean/lean-toolchain", "lean/lakefile.toml",
        "lean/lake-manifest.json", "scripts/verify_all.ps1",
        "n5/exactnine.py", "n5/reversenine.py", "n5/coefficients.py",
        "n5/testnine.py", "n5/regenerate.py", "n5/verify_lean.py"
    )
    $rawArtifacts = @("n5/nine.json", "n5/coefficients.csv")
    $leanRels = @(Get-ProjectLeanFiles -RootDir $LeanRoot | ForEach-Object {
        [System.IO.Path]::GetRelativePath($RootDir, $_.FullName).Replace("\", "/")
    })
    $relPaths = [System.Collections.Generic.List[string]]::new()
    foreach ($p in ($static + $leanRels)) {
        if (Test-Path (Join-Path $RootDir $p)) { $relPaths.Add($p) }
    }
    $relPaths.Sort([System.StringComparer]::Ordinal)
    $sha256 = [System.Security.Cryptography.SHA256]::Create()
    try {
        foreach ($rel in $relPaths) {
            $full = Join-Path $RootDir $rel
            $txt = [System.IO.File]::ReadAllText($full).Replace("`r`n", "`n")
            $bytes = [System.Text.Encoding]::UTF8.GetBytes($txt)
            $hash = [System.Convert]::ToHexString(
                $sha256.ComputeHash($bytes)).ToLowerInvariant()
            Write-Host ("  {0,-35} {1}" -f $rel, $hash)
        }
        foreach ($rel in $rawArtifacts) {
            $full = Join-Path $RootDir $rel
            if (Test-Path $full) {
                $bytes = [System.IO.File]::ReadAllBytes($full)
                $hash = [System.Convert]::ToHexString(
                    $sha256.ComputeHash($bytes)).ToLowerInvariant()
                Write-Host ("  {0,-35} {1} (raw)" -f $rel, $hash)
            }
        }
    } finally { $sha256.Dispose() }
}

Write-Host ("=== [1/5] Frozen Spec check & " +
    "LF-normalized SHA-256 digests ===") -ForegroundColor Cyan
Assert-FrozenSpec -Path (Join-Path $LeanDir "Erdos23/Spec.lean")
Write-ArtifactDigests -RootDir $RepoRoot -LeanRoot $LeanDir

Write-Host ("=== [2/5] Lexical forbidden-token scan " +
    "across Lean files ===") -ForegroundColor Cyan
Assert-NoForbiddenTokens -RootDir $LeanDir

Write-Host "=== [3/5] Lean 4 + Mathlib build (lake build) ===" -ForegroundColor Cyan
Push-Location $LeanDir
try {
    lake build
    if ($LASTEXITCODE -ne 0) { throw "lake build failed with exit code $LASTEXITCODE" }

    Write-Host ("=== [4/5] Axiom whitelist audit " +
        "(AuditAxioms.lean) ===") -ForegroundColor Cyan
    $auditOut = lake env lean AuditAxioms.lean 2>&1 | ForEach-Object { "$_" }
    if ($LASTEXITCODE -ne 0) {
        $auditOut | ForEach-Object { Write-Host $_ }
        throw "AuditAxioms.lean failed with exit code $LASTEXITCODE"
    }
    $auditOut | ForEach-Object { Write-Host $_ }

    $expectedTheorems = @(
        "Erdos23.erdos_23_n0", "Erdos23.hasCut_of_card_five", "Erdos23.erdos_23_n1",
        "Erdos23.erdos_23_n1_tight", "Erdos23.hasCut_of_card_ten", "Erdos23.erdos_23_n2",
        "Erdos23.hasCut_of_card_fifteen", "Erdos23.erdos_23_n3",
        "Erdos23.erdos_23_le_three", "Erdos23.hasCut_of_card_twenty",
        "Erdos23.erdos_23_n4", "Erdos23.erdos_23_le_four",
        "Erdos23.blowupC5_cliqueFree_three", "Erdos23.blowupC5_tight",
        "Erdos23.erdos_23_tight_all", "Erdos23.erdos_23_n3_tight",
        "Erdos23.erdos_23_n4_tight", "Erdos23.blowupC5_pentagon_partition",
        "Erdos23.blowupC5_upper_exact", "Erdos23.genCheck_sound",
        "Erdos23.d7_opt_root_classified", "Erdos23.d7_arb_root_bounds",
        "Erdos23.d8_min_r8_ge_three", "Erdos23.d8_local_filter_classified",
        "Erdos23.d8_global_verify", "Erdos23.capacity_bound_necessary_at_u_zero"
    )
    Assert-AxiomAudit -Lines $auditOut -ExpectedTheorems $expectedTheorems

    # Check the explicit 25-vertex statements independently of the n <= 4 audit.
    $nineOut = lake env lean AuditNine.lean 2>&1 | ForEach-Object { "$_" }
    if ($LASTEXITCODE -ne 0) {
        $nineOut | ForEach-Object { Write-Host $_ }
        throw "AuditNine.lean failed with exit code $LASTEXITCODE"
    }
    $nineOut | ForEach-Object { Write-Host $_ }
    Assert-AxiomAudit -Lines $nineOut -ExpectedTheorems @(
        "Erdos23.N5.hasCut25", "Erdos23.N5.delete25",
        "Erdos23.erdos_23_n5", "Erdos23.erdos_23_n5_sharp",
        "Erdos23.erdos_23_tight_all"
    )

    if ($IncludeNumericalAudit) {
        Write-Host "=== [4b] Optional numerical audit (AuditNumbers.lean) ===" -ForegroundColor Cyan
        $numOut = lake env lean AuditNumbers.lean 2>&1 | ForEach-Object { "$_" }
        if ($LASTEXITCODE -ne 0) {
            $numOut | ForEach-Object { Write-Host $_ }
            throw "AuditNumbers.lean failed with exit code $LASTEXITCODE"
        }
        $numOut | ForEach-Object { Write-Host $_ }
        Assert-AxiomAudit -Lines $numOut -ExpectedTheorems @(
            "Erdos23.N5.Tower.Numbers.label_counts",
            "Erdos23.N5.Tower.Numbers.four_step_count",
            "Erdos23.N5.Tower.Numbers.two_step_count",
            "Erdos23.N5.Tower.Numbers.rule_counts",
            "Erdos23.N5.Tower.Numbers.extrema"
        )
    }

    Write-Host ("=== [5/5] Single-threaded kernel replay " +
        "(leanchecker) ===") -ForegroundColor Cyan
    $previousLeanThreads = $env:LEAN_NUM_THREADS
    try {
        $env:LEAN_NUM_THREADS = "1"
        $checkOut = lake env leanchecker -v Erdos23 2>&1 | ForEach-Object { "$_" }
        $checkOut | ForEach-Object { Write-Host $_ }
        if ($LASTEXITCODE -ne 0) { throw "leanchecker failed with exit code $LASTEXITCODE" }
        Assert-LeanCheckerModules -Lines $checkOut -LeanRoot $LeanDir
        if ($FreshReplay) {
            Write-Host "=== [5b] Optional fresh replay (TowerTheorem) ===" -ForegroundColor Cyan
            $freshOut = lake env leanchecker --fresh -v Erdos23.TowerTheorem 2>&1 |
                ForEach-Object { "$_" }
            $freshOut | ForEach-Object { Write-Host $_ }
            if ($LASTEXITCODE -ne 0) { throw "fresh replay failed with exit code $LASTEXITCODE" }
        }
    } finally { $env:LEAN_NUM_THREADS = $previousLeanThreads }
} finally { Pop-Location }

if ($IncludePythonChecks) {
    Write-Host "=== [Extra] Independent n5 Python certificate checks ===" -ForegroundColor Cyan
    Push-Location $RepoRoot
    try {
        python -B n5/exactnine.py n5/nine.json
        if ($LASTEXITCODE -ne 0) { throw "exactnine.py failed" }
        python -B n5/coefficients.py
        if ($LASTEXITCODE -ne 0) { throw "coefficients.py failed" }
        python -B -O n5/testnine.py
        if ($LASTEXITCODE -ne 0) { throw "testnine.py failed" }
        python -B n5/regenerate.py
        if ($LASTEXITCODE -ne 0) { throw "regenerate.py failed" }
    } finally { Pop-Location }
}

Write-Host ""
Write-Host ("ALL CHECKS PASSED: frozen specification + source scan + " +
    "Lean build + axiom audit + kernel replay!") -ForegroundColor Green
