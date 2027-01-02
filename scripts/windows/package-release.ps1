param(
    [Parameter(Mandatory)][string]$Vesper
)

# Package the Windows x64 toolchain for a wave's release
# (.github/workflows/release.yml): vesper.exe, the tools it builds from their
# packages and the receipt checker, as one zip under target/release. The tool
# list is `windows_tools` of `aspect ci release-plan`, in RELEASE_TOOLS. The
# archive is kept only if the compiler in it builds and runs a program, and runs
# a script that imports a standard package. A tool
# that does not build is listed beside the archive and fails the script.

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false

$hostName = 'x86_64-windows'
$receiptChecker = 'tools/receipt-component/vesper-receipt-checker.wasm'
$receiptRuntime = 'vesper-receipt-runtime.exe'
$wasmtime = '@wasmtime//:wasmtime'
$example = 'examples/fibonacci.ves'
$exampleExit = 55
# A script that imports a standard package. It exits as the example does.
$stdScript = 'tests/fixtures/release/std_script.ves.in'
# The sources a program's standard imports resolve to, as release-archive
# lays them out (.aspect/release.axl).
$sources = @{
    'packages/vesper-std'  = 'share/vesper/std'
    'packages/vesper-ffi'  = 'share/vesper/vesper-ffi'
}
$assets = 'target/release'

function Invoke-Tool([string]$Tool, [string[]]$Arguments) {
    & $Tool @Arguments
    if ($LASTEXITCODE -ne 0) { throw "$Tool failed with exit code $LASTEXITCODE" }
}

# Build one Bazel target and return the path of its first output.
function Get-BazelOutput([string]$Label) {
    Invoke-Tool 'bazel' @('build', $Label) | Out-Host
    $outputs = @(& bazel cquery --output=files $Label)
    if ($LASTEXITCODE -ne 0 -or !$outputs) { throw "Bazel did not return an output for $Label" }
    return (Resolve-Path -LiteralPath $outputs[0]).Path
}

if (!$env:TAG) { throw 'Set TAG to the release tag.' }
if (!$env:RELEASE_TOOLS) { throw 'Set RELEASE_TOOLS to the tool list.' }
$tools = $env:RELEASE_TOOLS | ConvertFrom-Json

$root = (Resolve-Path (Join-Path $PSScriptRoot '../..')).Path
Push-Location $root
try {
    $env:VESPER_BUILD_UI = 'simple'
    $compiler = (Resolve-Path -LiteralPath $Vesper).Path
    $name = "vesper-$($env:TAG)-$hostName"
    $work = [IO.Directory]::CreateTempSubdirectory('vesper-release-')
    try {
        $stage = Join-Path $work.FullName $name
        New-Item -ItemType Directory -Path $stage | Out-Null
        Copy-Item -LiteralPath $compiler -Destination (Join-Path $stage 'vesper.exe')
        $missing = @()
        foreach ($tool in $tools) {
            $arguments = @('build', $tool.package, '-o', (Join-Path $stage "$($tool.name).exe"))
            foreach ($library in $tool.libraries) {
                $arguments += @('--link-search', (Split-Path -Parent (Get-BazelOutput $library)))
            }
            & $compiler @arguments
            if ($LASTEXITCODE -ne 0) {
                [Console]::Error.WriteLine("$($tool.name) did not build")
                $missing += $tool.name
            }
        }
        # Only the executables ship, not what a build left beside them.
        $expected = @('vesper.exe') + @($tools | ForEach-Object { "$($_.name).exe" })
        Get-ChildItem -LiteralPath $stage -File | Where-Object { $expected -notcontains $_.Name } | Remove-Item -Force
        Copy-Item -LiteralPath $receiptChecker -Destination $stage
        Copy-Item -LiteralPath (Get-BazelOutput $wasmtime) -Destination (Join-Path $stage $receiptRuntime)

        foreach ($source in $sources.Keys) {
            $files = @(& git ls-files $source)
            if ($LASTEXITCODE -ne 0 -or !$files) { throw "git listed no files under $source" }
            foreach ($file in $files) {
                $target = Join-Path $stage ($sources[$source] + $file.Substring($source.Length))
                New-Item -ItemType Directory -Force -Path (Split-Path -Parent $target) | Out-Null
                Copy-Item -LiteralPath $file -Destination $target
            }
        }

        $packed = Join-Path $work.FullName "$name.zip"
        Compress-Archive -Path $stage -DestinationPath $packed

        $smoke = Join-Path $work.FullName 'smoke'
        Expand-Archive -LiteralPath $packed -DestinationPath $smoke
        Copy-Item -LiteralPath $example -Destination (Join-Path $smoke 'example.ves')
        Copy-Item -LiteralPath $stdScript -Destination (Join-Path $smoke 'std_script.ves')
        $unpacked = Join-Path $smoke "$name/vesper.exe"
        Push-Location $smoke
        try {
            Invoke-Tool $unpacked @('--version')
            Invoke-Tool $unpacked @('build', 'example.ves', '-o', 'example.exe')
            & ./example.exe
            if ($LASTEXITCODE -ne $exampleExit) {
                throw "$example built from $name.zip exited $LASTEXITCODE, not $exampleExit"
            }
            & $unpacked run std_script.ves
            if ($LASTEXITCODE -ne $exampleExit) {
                throw "$stdScript run from $name.zip exited $LASTEXITCODE, not $exampleExit"
            }
        } finally {
            Pop-Location
        }

        New-Item -ItemType Directory -Force -Path $assets | Out-Null
        Copy-Item -LiteralPath $packed -Destination $assets
        if ($missing) {
            Set-Content -LiteralPath (Join-Path $assets "$name.zip.missing") -Value $missing
            [Console]::Error.WriteLine("$name lacks $($missing -join ', ')")
            exit 1
        }
    } finally {
        Remove-Item -LiteralPath $work.FullName -Recurse -Force -ErrorAction SilentlyContinue
    }
} finally {
    Pop-Location
}
# The smoke test leaves $LASTEXITCODE at its expected 55, which the workflow
# step would otherwise report as its own status.
exit 0
