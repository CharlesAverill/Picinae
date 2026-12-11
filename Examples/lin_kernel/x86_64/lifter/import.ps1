# Import and auto-analyze the x86_64 Linux 6.18.67 vmlinux into the Ghidra 12.1 project
# %USERPROFILE%\research\ghidra_projects\linux_6_18_x86_64 (one-time; ELF addresses kept,
# i.e. kernel text at 0xffffffff81000000).  The vmlinux comes from ..\build\build_kernel.sh
# (WSL distro "Ubuntu", ~/linux_pure/linux-6.18.67/vmlinux), copied to
# %USERPROFILE%\research\linux_pure\vmlinux-6.18.67 (the launcher mangles \\wsl.localhost paths).
#   .\import.ps1 [path-to-vmlinux]
param([string]$Vmlinux = "$env:USERPROFILE\research\linux_pure\vmlinux-6.18.67")
$ErrorActionPreference = 'Continue'
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
$env:GHIDRA_INSTALL_DIR = if ($env:LIFT_GHIDRA) { $env:LIFT_GHIDRA } else { "$env:USERPROFILE\Desktop\ghidra_12.1_PUBLIC" }
if (-not $env:JAVA_HOME) { $env:JAVA_HOME = 'C:\Program Files\Java\jdk-21.0.12.1' }
$env:PATH = "$env:JAVA_HOME\bin;$env:PATH"
$launcher = "$env:GHIDRA_INSTALL_DIR\Ghidra\Features\PyGhidra\support\pyghidra_launcher.py"
New-Item -ItemType Directory -Force "$env:USERPROFILE\research\ghidra_projects" | Out-Null
& py $launcher "$env:GHIDRA_INSTALL_DIR" --console --headless "$env:USERPROFILE\research\ghidra_projects" linux_6_18_x86_64 `
  -import $Vmlinux -overwrite -analysisTimeoutPerFile 14400 *> "$here\import.log"
Select-String -Path "$here\import.log" -Pattern 'ERROR|Import succeeded|Analysis|REPORT' | Select-Object -Last 15 | ForEach-Object { $_.Line }
