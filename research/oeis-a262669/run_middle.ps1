param(
    [ValidateRange(1,16)][int]$Threads = 6,
    [ValidateRange(0,5)][int]$FirstBand = 0,
    [ValidateRange(0,5)][int]$LastBand = 5
)

$ErrorActionPreference = 'Stop'
if ($LastBand -lt $FirstBand) { throw 'LastBand must not precede FirstBand.' }
[System.Diagnostics.Process]::GetCurrentProcess().PriorityClass = 'BelowNormal'
$inputDirectory = Join-Path $PSScriptRoot 'finite-middle'
$source = Join-Path $PSScriptRoot 'VerifySelected.cs'
$sourceHash = (Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash.ToLowerInvariant()
$destination = Join-Path $inputDirectory ('verified-' + $sourceHash.Substring(0,12))
[System.IO.Directory]::CreateDirectory($destination) | Out-Null
Add-Type -Path $source -CompilerOptions '/optimize+'
$partSizes = @(8192,8192,8192,4096,2048,256)
$caps = @(4000000,8000000,16000000,32000000,64000000,128000000)

for ($band = $FirstBand; $band -le $LastBand; $band++) {
    $inputFile = Join-Path $inputDirectory "middle-band-$band.bin"
    $records = [System.IO.FileInfo]::new($inputFile).Length / 16
    if ($records -ne [int]$records) { throw "Truncated input for band $band" }
    $inputHash = (Get-FileHash -LiteralPath $inputFile -Algorithm SHA256).Hash.ToLowerInvariant()
    $out = Join-Path $destination ("band-$band-" + $inputHash.Substring(0,12))
    [System.IO.Directory]::CreateDirectory($out) | Out-Null
    [FareySelectedVerifier]::Prepare($caps[$band])
    for ($start = 0; $start -lt $records; $start += $partSizes[$band]) {
        $count = [int][Math]::Min($partSizes[$band],$records-$start)
        $part = Join-Path $out ('part-{0:D7}.json' -f $start)
        $raw = [System.IO.Path]::ChangeExtension($part,'counts')
        $valid = $false
        if ([System.IO.File]::Exists($part) -and [System.IO.File]::Exists($raw)) {
            try {
                $old = ([System.IO.File]::ReadAllText($part) | ConvertFrom-Json)
                $valid = $old.firstIndex -eq $start -and $old.count -eq $count -and
                    [System.IO.FileInfo]::new($raw).Length -eq 4*$count -and
                    (Get-FileHash -LiteralPath $raw -Algorithm SHA256).Hash.ToLowerInvariant() -eq $old.halfCountsSHA256
            } catch { $valid = $false }
        }
        if (-not $valid) {
            $report = [FareySelectedVerifier]::Run($inputFile,$start,$count,$Threads,$part) | ConvertFrom-Json
            $status = [ordered]@{ band=$band; nextIndex=$start+$count; totalInBand=$records;
                lastOrder=$report.lastOrder; failures=$report.failures.Count;
                milliseconds=$report.milliseconds; timeUtc=[datetime]::UtcNow.ToString('o') }
            $statusFile = Join-Path $destination 'current.json'
            [System.IO.File]::WriteAllText($statusFile+'.next',($status | ConvertTo-Json))
            [System.IO.File]::Move($statusFile+'.next',$statusFile,$true)
            if ($start -eq 0 -or $report.failures.Count -gt 0 -or $start+$count -eq $records) {
                Write-Output ("band {0}: {1}/{2} orders, last n={3}, failures in part={4}" -f $band,($start+$count),$records,$report.lastOrder,$report.failures.Count)
            }
        }
    }
}
Write-Output ('Finished requested bands. Results in ' + $destination)
