# Lift functions from glibc 2.44 (Ubuntu 26.10, libc6 2.44-1ubuntu2) with pcode2coq.
#   .\lift.ps1 '<python regex over Ghidra function names>'
# Binary: libc.so.6, sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207,
# imported and auto-analyzed in the Ghidra 12.1 project
# Follows skills/lifting: pcode2coq with --globalAddressing --typeCheck, one file per
# function.  The lifter is our patched copy in lifter/pcode2coq (see README), not
# tools/ghidra-lifter.  lift_each.py drives the same library entry point as
# pcode2coq_headless.py but records a failing function (lift_failures.txt) and goes on.
param([Parameter(Mandatory=$true)][string]$Regex)
# Not 'Stop': PowerShell 5.1 turns the JVM's stderr warnings into terminating errors.
$ErrorActionPreference = 'Continue'
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
$root = (Resolve-Path "$here\..\..\..").Path            # Picinae
$out  = (Resolve-Path "$here\..").Path                  # Examples/claude_glibc_2_44
# GHIDRA_INSTALL_DIR on this machine still names Ghidra 11.2 (no pyghidraRun); override with LIFT_GHIDRA.
$env:GHIDRA_INSTALL_DIR = if ($env:LIFT_GHIDRA) { $env:LIFT_GHIDRA } else { "$env:USERPROFILE\Desktop\ghidra_12.1_PUBLIC" }
if (-not $env:JAVA_HOME) { $env:JAVA_HOME = 'C:\Program Files\Java\jdk-21.0.12.1' }
$env:PATH = "$env:JAVA_HOME\bin;$env:PATH"
$log = "$here\last_lift.log"
# Call pyghidraRun's Python launcher directly: pyghidraRun.bat goes through cmd.exe,
# which would split the regex at every '|'.  --console: otherwise the launcher
# discards the headless run's output.
$launcher = "$env:GHIDRA_INSTALL_DIR\Ghidra\Features\PyGhidra\support\pyghidra_launcher.py"
& py $launcher "$env:GHIDRA_INSTALL_DIR" --console --headless "$env:USERPROFILE\research\ghidra_projects" glibc_2_44 `
  -process libc.so.6 -noanalysis -readOnly `
  -scriptPath "$here" -postScript lift_each.py "$here\pcode2coq" "$out" $Regex *> $log
Select-String -Path $log -Pattern 'Written:|FAILED:|Traceback' | ForEach-Object { $_.Line }
