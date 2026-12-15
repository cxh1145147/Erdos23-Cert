# GPT 主证明调用封装（通过 Codex CLI，默认 gpt-6.3-astra）
# 严格遵守全局规则：显式设置 model_reasoning_effort，严禁添加 --ephemeral
#
# 用法示例：
#   pwsh -ExecutionPolicy Bypass -File scripts/invoke_gpt_codex.ps1 -Prompt "请检查 Spec.lean" -Effort medium -DryRun
#   pwsh -ExecutionPolicy Bypass -File scripts/invoke_gpt_codex.ps1 -PromptFile docs/prompts/t1_1.md -Effort xhigh

param(
    [string]$Prompt = "",
    [string]$PromptFile = "",
    [ValidateSet("low", "medium", "high", "xhigh")]
    [string]$Effort = "high",
    [string]$Model = "gpt-6.3-astra",
    [ValidateSet("read-only", "workspace-write")]
    [string]$Sandbox = "workspace-write",
    [string]$Tag = "gpt_proof",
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
$OutFile = Join-Path $LogsDir ("{0}_{1}_{2}.md" -f $Timestamp, $Tag, $Effort)
$EffortConfig = "model_reasoning_effort=`"$Effort`""

# 注意：严禁添加 --ephemeral，确保保留 Codex 本地会话日志供用量统计
# 使用 "-" 通过 stdin 传入提示词，避免非 TTY 环境下 codex exec 阻塞在 "Reading additional input from stdin..."
$ArgsList = @(
    "exec",
    "-m", $Model,
    "-c", $EffortConfig,
    "-s", $Sandbox,
    "-C", $RepoRoot,
    "-o", $OutFile,
    "-"
)

Write-Host "=== GPT (Codex CLI) 调用参数 ===" -ForegroundColor Cyan
Write-Host ("Model   : {0}" -f $Model)
Write-Host ("Effort  : {0}" -f $Effort)
Write-Host ("Sandbox : {0}" -f $Sandbox)
Write-Host ("Workdir : {0}" -f $RepoRoot)
Write-Host ("LogFile : {0}" -f $OutFile)

if ($DryRun) {
    Write-Host "[DRY-RUN] 未实际调用 codex exec。" -ForegroundColor Yellow
    return
}

$Prompt | & codex @ArgsList
if ($LASTEXITCODE -ne 0) {
    throw "codex exec exited with code $LASTEXITCODE"
}
Write-Host ("完成，最终输出已写入: {0}" -f $OutFile) -ForegroundColor Green
