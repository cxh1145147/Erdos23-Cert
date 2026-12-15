# Erdos23-Cert 环境与工具链健康检查（只读，不消耗模型额度）
# 用法：pwsh -ExecutionPolicy Bypass -File scripts/check_env.ps1

$ErrorActionPreference = "Stop"
$RepoRoot = Split-Path -Parent $PSScriptRoot
$LeanDir = Join-Path $RepoRoot "lean"

function Show-ToolStatus {
    param(
        [string]$Label,
        [string]$CommandName,
        [string[]]$VersionArgs = @("--version")
    )
    $cmd = Get-Command $CommandName -ErrorAction SilentlyContinue
    if (-not $cmd) {
        Write-Host ("[MISSING] {0,-12} 未找到命令 '{1}'" -f $Label, $CommandName) -ForegroundColor Red
        return $false
    }
    try {
        $ver = (& $CommandName @VersionArgs 2>&1 | Select-Object -First 1)
        Write-Host ("[OK]      {0,-12} {1} ({2})" -f $Label, $ver, $cmd.Source) -ForegroundColor Green
        return $true
    } catch {
        Write-Host ("[WARN]    {0,-12} 命令存在但版本探测失败: {1}" -f $Label, $_.Exception.Message) -ForegroundColor Yellow
        return $false
    }
}

Write-Host "=== Erdos23-Cert 环境检查 ===" -ForegroundColor Cyan
Write-Host ("工作目录: {0}" -f $RepoRoot)

$ok = $true
$ok = (Show-ToolStatus -Label "Git" -CommandName "git") -and $ok
$ok = (Show-ToolStatus -Label "Python" -CommandName "python") -and $ok
$ok = (Show-ToolStatus -Label "Codex CLI" -CommandName "codex") -and $ok
$ok = (Show-ToolStatus -Label "Claude Code" -CommandName "claude") -and $ok

Push-Location $LeanDir
try {
    $ok = (Show-ToolStatus -Label "Lean 4" -CommandName "lean") -and $ok
    $ok = (Show-ToolStatus -Label "Lake" -CommandName "lake") -and $ok
    $mathlibPkg = Join-Path $LeanDir ".lake\packages\mathlib"
    if (Test-Path $mathlibPkg) {
        Write-Host "[OK]      Mathlib      已就绪 (.lake/packages/mathlib)" -ForegroundColor Green
    } else {
        Write-Host "[WARN]    Mathlib      尚未下载，请在 lean/ 目录执行 lake exe cache get" -ForegroundColor Yellow
    }
} finally {
    Pop-Location
}

if (Test-Path (Join-Path $RepoRoot ".git")) {
    Write-Host "[OK]      Git Repo     已初始化独立仓库" -ForegroundColor Green
} else {
    Write-Host "[WARN]    Git Repo     尚未执行 git init" -ForegroundColor Yellow
}

if (-not $ok) {
    throw "存在缺失的工具链依赖，请先修复上方 [MISSING] 项。"
}
Write-Host "环境检查通过。" -ForegroundColor Green
