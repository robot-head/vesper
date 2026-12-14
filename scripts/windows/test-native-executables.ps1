param([switch]$Verified)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false

$toolRoot = Resolve-Path (Join-Path $PSScriptRoot '../..')
$root = if ($env:PLATFORM_WORKSPACE) { Resolve-Path -LiteralPath $env:PLATFORM_WORKSPACE } else { $toolRoot }
$previousBuildUi = $env:VESPER_BUILD_UI
Push-Location $root
try {
    $env:VESPER_BUILD_UI = 'simple'
    if (!$env:VESPER_NATIVE_BINARY) {
        throw 'Set VESPER_NATIVE_BINARY to the compiler executable.'
    }
    $compiler = (Resolve-Path -LiteralPath $env:VESPER_NATIVE_BINARY).Path
    $casesPath = 'scripts/native-example-cases.txt'
    if (!(Test-Path -LiteralPath $casesPath -PathType Leaf)) {
        $casesPath = Join-Path $toolRoot $casesPath
    }
    $cases = @(Get-Content -LiteralPath $casesPath | Where-Object { $_ })
    if (!$cases.Count) {
        throw 'No native example cases.'
    }
    $artifacts = [IO.Directory]::CreateTempSubdirectory('vesper-native-')
    try {
        # Every case runs, so one refusal does not hide the others.
        $failures = @()
        foreach ($case in $cases) {
            $name, $expected = $case -split ':', 2
            $output = Join-Path $artifacts.FullName "$name${env:VESPER_NATIVE_SUFFIX}"
            & $compiler build "examples/$name.ves" -o $output
            if ($LASTEXITCODE -ne 0) {
                $failures += "${name}: build failed with exit code $LASTEXITCODE"
                continue
            }
            & $output
            if ($LASTEXITCODE -ne [int]$expected) {
                $failures += "${name}: expected $expected, got $LASTEXITCODE"
                continue
            }
            Write-Output "${name}: host exit $expected"
        }
        # The Stage 2 CLI job also exercises the verified COFF object and
        # its default MSVC linker. Historical checkouts run the examples only.
        if ($Verified) {
            $source = 'crates/vesper-port-harness/tests/stage2_executable/hello/src/lib.ves'
            $expected = 42
            $output = Join-Path $artifacts.FullName 'verified.exe'
            & $compiler build --codegen verified $source -o $output
            if ($LASTEXITCODE -ne 0) {
                $failures += "verified: build failed with exit code $LASTEXITCODE"
            } else {
                & $output
                if ($LASTEXITCODE -ne $expected) {
                    $failures += "verified: expected $expected, got $LASTEXITCODE"
                } else {
                    Write-Output "verified: host exit $expected"
                }
            }
            if (Test-Path -LiteralPath ([IO.Path]::ChangeExtension($output, 'vesper.obj'))) {
                $failures += 'verified: temporary COFF object left behind'
            }
        }
        if ($failures) {
            $failures | ForEach-Object { [Console]::Error.WriteLine($_) }
            if (!$Verified) {
                throw "$($failures.Count) of $($cases.Count) native example cases failed"
            }
            throw "$($failures.Count) native executable check(s) failed"
        }
    } finally {
        $artifacts.Delete($true)
    }
} finally {
    $env:VESPER_BUILD_UI = $previousBuildUi
    Pop-Location
}
exit 0
