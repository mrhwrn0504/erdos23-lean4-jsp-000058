# One-command reproducible Lean 4.36 axiom audit & forbidden-token scan
# Author / Identifier: jsp-000058

$ErrorActionPreference = "Stop"
$scriptDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$repoRoot = Split-Path -Parent $scriptDir
Push-Location $repoRoot

try {
    Write-Host "[1/2] Running forbidden-token scan on Erdos23/*.lean ..."
    $badTokens = Get-ChildItem -Path "Erdos23" -Filter "*.lean" -Recurse |
        Select-String -Pattern '\b(sorry|admit|axiom|opaque|native_decide)\b'
    if ($badTokens) {
        Write-Host "FORBIDDEN TOKENS FOUND:" -ForegroundColor Red
        $badTokens | ForEach-Object { Write-Host "  $($_.Path):$($_.LineNumber): $($_.Line)" }
        exit 1
    }
    Write-Host "      OK: 0 forbidden tokens."

    Write-Host "[2/2] Running full #print axioms audit on Erdos23.lean ..."
    $out = lake env lean Erdos23.lean 2>&1
    $ec = $LASTEXITCODE
    $total = 0
    $noax = 0
    $bad = 0
    foreach ($line in $out) {
        if ($line -match 'depends on axioms: \[(.*)\]') {
            $total++
            $axs = $Matches[1] -split ',\s*'
            foreach ($a in $axs) {
                if ($a -notin @('propext', 'Classical.choice', 'Quot.sound')) {
                    $bad++
                    Write-Host "BAD_AXIOM: $line" -ForegroundColor Red
                }
            }
        } elseif ($line -match 'does not depend on any axioms') {
            $total++
            $noax++
        } elseif ($line -match 'error:') {
            $bad++
            Write-Host "ERR: $line" -ForegroundColor Red
        }
    }
    Write-Host "RESULT: EXIT=$ec TOTAL=$total NO_AXIOMS=$noax BAD=$bad"
    if ($ec -ne 0 -or $bad -ne 0) {
        exit 1
    }
    Write-Host "AUDIT PASSED (standard Lean axioms only)." -ForegroundColor Green
} finally {
    Pop-Location
}
