# DeepSeek 杂活与辅助脚本调用封装（通过 Claude Code CLI）
# 使用用户 ~/.claude/settings.json 中已配置的 DeepSeek 模型，不修改全局配置
#
# 用法示例：
#   pwsh -ExecutionPolicy Bypass -File scripts/invoke_deepseek_claude.ps1 -Prompt "列出目录结构" -Effort high -DryRun
#   pwsh -ExecutionPolicy Bypass -File scripts/invoke_deepseek_claude.ps1 -PromptFile docs/prompts/py_tool.md -Effort max

param(
    [string]$Prompt = "",
    [string]$PromptFile = "",
    [string]$Model = "deepseek-v4.1-flash-1214",
    [ValidateSet("low", "medium", "high", "xhigh", "max")]
    [string]$Effort = "high",
    [ValidateSet("plan", "acceptEdits", "dontAsk", "bypassPermissions")]
    [string]$PermissionMode = "acceptEdits",
    [string]$Tag = "deepseek_chore",
    [switch]$DryRun
)

$ErrorActionPreference = "Stop"
$RepoRoot = Split-Path -Parent $PSScriptRoot
$LogsDir = Join-Path $RepoRoot "docs\logs"
New-Item -ItemType Directory -Force -Path $LogsDir | Out-Null

if ($PromptFile) {
    if (-not (Test-Path $PromptFile)) { throw "PromptFile not found: $PromptFile" }
    $Prompt = Get-Content -Path $PromptFile -Raw
}
if (-not $Prompt.Trim()) {
    throw "请通过 -Prompt 或 -PromptFile 提供任务指令。"
}

$Timestamp = Get-Date -Format "yyyyMMdd_HHmmss"
$OutFile = Join-Path $LogsDir ("{0}_{1}_{2}.jsonl" -f $Timestamp, $Tag, $Effort)

# 使用 --strict-mcp-config 避免非交互模式加载外部 MCP 挂死，用 stream-json --verbose 实时落盘
$ArgsList = @(
    "-p",
    "--model", $Model,
    "--effort", $Effort,
    "--permission-mode", $PermissionMode,
    "--strict-mcp-config",
    "--output-format", "stream-json",
    "--verbose"
)

Write-Host "=== DeepSeek (Claude Code CLI) 调用参数 ===" -ForegroundColor Cyan
Write-Host ("Model          : {0}" -f $Model)
Write-Host ("Effort         : {0}" -f $Effort)
Write-Host ("PermissionMode : {0}" -f $PermissionMode)
Write-Host ("Workdir        : {0}" -f $RepoRoot)
Write-Host ("LogFile        : {0}" -f $OutFile)

if ($DryRun) {
    Write-Host "[DRY-RUN] 未实际调用 claude。" -ForegroundColor Yellow
    return
}

Push-Location $RepoRoot
try {
    $Prompt | & claude @ArgsList 2>&1 | Tee-Object -FilePath $OutFile
    if ($LASTEXITCODE -ne 0) {
        throw "claude exited with code $LASTEXITCODE"
    }
} finally {
    Pop-Location
}
Write-Host ("完成，输出日志已写入: {0}" -f $OutFile) -ForegroundColor Green
