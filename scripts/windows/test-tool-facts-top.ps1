# Exercise the linked Stage 2 compiler without a diagnostic override (#7344).
param([Parameter(Mandatory)][string]$Vesper)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest

$compiler = (Resolve-Path -LiteralPath $Vesper).Path
$fuel = 1000
$schema = 'vesper.tool-facts/1'
$kind = 'top'
$cases = @(
    @{ Name = 'empty'; Source = 'fn main() {}'; Count = 0 }
    @{ Name = 'live'; Source = 'linear struct Ticket {} fn main() -> Ticket { Ticket {} }'; Count = 1 }
    @{ Name = 'consumed'; Source = 'linear struct Ticket {} fn main() { let Ticket {} = Ticket {}; }'; Count = 0 }
)
$previousExplain = $env:VESPER_DECLINE_WHY
$work = [IO.Directory]::CreateTempSubdirectory('vesper-top-')
try {
    $env:VESPER_DECLINE_WHY = $null
    foreach ($case in $cases) {
        $name = $case.Name
        $source = Join-Path $work.FullName "$name.ves"
        $output = Join-Path $work.FullName "$name.json"
        [IO.File]::WriteAllText($source, $case.Source)
        & $compiler tool-facts $kind --source $source --entry main --fuel $fuel --out $output
        if ($LASTEXITCODE -ne 0) {
            throw "tool-facts top failed on $name with exit code $LASTEXITCODE"
        }
        $facts = Get-Content -LiteralPath $output -Raw | ConvertFrom-Json
        if ($facts.schema -cne $schema -or $facts.kind -cne $kind -or
            $facts.observer_truncated -ne $false -or $facts.effect_stack.Count -ne 0 -or
            $facts.obligations.Count -ne $case.Count) {
            throw "Unexpected tool-facts top document for $name"
        }
        if ($case.Count -eq 1 -and
            ($facts.obligations[0].kind -cne 'Ticket' -or $facts.obligations[0].serial -ne 0)) {
            throw "Expected the live Ticket with serial 0 for $name"
        }
        Write-Output "Passed tool-facts top for $name"
    }
} finally {
    $env:VESPER_DECLINE_WHY = $previousExplain
    $work.Delete($true)
}
