param(
    # Run the Pester suites only, without the slower mutation run.
    [switch]$SkipMutation
)

# Run the Pester suites beside this file for the PowerShell entry points in
# scripts/windows, then PSMutant over the same scripts with
# psmutant.config.json, which fails the run when any mutant survives.
# `aspect ci tests powershell` runs this.

$ErrorActionPreference = 'Stop'

# Pinned so that every run, local or in CI, tests with the same tools.
$pesterVersion = '5.7.1'
$psMutantVersion = '0.9.3'
$gallery = 'PSGallery'
$passed = 'Passed'
$root = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '../../..'))

function Import-PinnedModule([string]$Name, [string]$Version) {
    $installed = Get-Module -ListAvailable -Name $Name | Where-Object { $_.Version -eq [version]$Version }
    if (!$installed) {
        Install-Module -Name $Name -RequiredVersion $Version -Repository $gallery -Scope CurrentUser -Force -SkipPublisherCheck
    }
    Import-Module -Name $Name -RequiredVersion $Version
}

Import-PinnedModule 'Pester' $pesterVersion
$configuration = New-PesterConfiguration
$configuration.Run.Path = $PSScriptRoot
$configuration.Run.PassThru = $true
$tests = Invoke-Pester -Configuration $configuration
if ($tests.Result -cne $passed) {
    [Console]::Error.WriteLine("PowerShell tests did not pass: $($tests.FailedCount) failed")
    exit 1
}
if ($SkipMutation) { exit 0 }

Import-PinnedModule 'PSMutant' $psMutantVersion
Push-Location -LiteralPath $root
try {
    $mutation = Invoke-PSMutation -ConfigFile (Join-Path $PSScriptRoot 'psmutant.config.json')
} finally {
    Pop-Location
}
exit $mutation.ExitCode
