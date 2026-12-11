# Lift functions from the x86_64 Linux 6.18.67 vmlinux (see import.ps1) with pcode2coq.
#   .\lift.ps1 '<python regex over Ghidra function names>'   e.g. '^(strspn|strcspn)$'
# Uses the same patched lifter and driver as the glibc 2.44 lifts
# (Examples\claude_glibc_2_44\lifter\pcode2coq, lift_each.py): --globalAddressing --typeCheck,
# no static-memory section, one file per function in ..\programs, failures recorded and
# skipped (..\programs\lifter\lift_index.txt, lift_failures.txt).
param([Parameter(Mandatory=$true)][string]$Regex)
$ErrorActionPreference = 'Continue'
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
$out  = "$here\..\programs"; New-Item -ItemType Directory -Force $out | Out-Null; $out = (Resolve-Path $out).Path; New-Item -ItemType Directory -Force "$out\lifter" | Out-Null
$glibc = (Resolve-Path "$here\..\..\..\claude_glibc_2_44\lifter").Path
$env:GHIDRA_INSTALL_DIR = if ($env:LIFT_GHIDRA) { $env:LIFT_GHIDRA } else { "$env:USERPROFILE\Desktop\ghidra_12.1_PUBLIC" }
if (-not $env:JAVA_HOME) { $env:JAVA_HOME = 'C:\Program Files\Java\jdk-21.0.12.1' }
$env:PATH = "$env:JAVA_HOME\bin;$env:PATH"
$launcher = "$env:GHIDRA_INSTALL_DIR\Ghidra\Features\PyGhidra\support\pyghidra_launcher.py"
& py $launcher "$env:GHIDRA_INSTALL_DIR" --console --headless "$env:USERPROFILE\research\ghidra_projects" linux_6_18_x86_64 `
  -process vmlinux-6.18.67 -noanalysis -readOnly `
  -scriptPath "$here;$glibc" -preScript mkfuncs.py $Regex -postScript lift_each.py "$glibc\pcode2coq" "$out" $Regex *> "$here\last_lift.log"
Select-String -Path "$here\last_lift.log" -Pattern 'Written:|FAILED:|Traceback' | ForEach-Object { $_.Line }
# Prefix every new program with lk_ so it cannot clash with same-named modules elsewhere
# in the Picinae tree (see postprocess.py).
& py "$here\postprocess.py"
