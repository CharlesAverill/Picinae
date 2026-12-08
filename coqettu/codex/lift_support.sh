#!/usr/bin/env bash
set -euo pipefail
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
project_dir=${COQETTU_GHIDRA_PROJECT_DIR:-/tmp/coqettu-codex-ghidra}
project_name=${COQETTU_GHIDRA_PROJECT_NAME:-musl_x86}
ghidra_dir=${GHIDRA_INSTALL_DIR:-/home/ixb/research/programs/ghidra_12.0_PUBLIC}
output_dir=${COQETTU_LIFT_OUTPUT_DIR:-$script_dir/x86}
binary="$script_dir/../alpine_musl/x86/lib/libc.musl-x86.so.1"
mkdir -p "$project_dir" "$script_dir/.build"
if [[ -f "$project_dir/$project_name.gpr" ]]; then
  input=(-process ld-musl-i386.so.1 -noanalysis)
else
  input=(-import "$binary")
fi
"$ghidra_dir/support/pyghidraRun" --headless "$project_dir" "$project_name" \
  "${input[@]}" -scriptPath "$script_dir" -postScript lift_support.py "$output_dir" \
  2>&1 | tee "$script_dir/.build/support-lift.log"
if rg -q '^ERROR|Traceback|ValueError' "$script_dir/.build/support-lift.log"; then exit 1; fi
rg -q 'Written: .*/pc_thunk_bx_i386.v' "$script_dir/.build/support-lift.log"

rg -q 'Written: .*/pc_thunk_ax_i386.v' "$script_dir/.build/support-lift.log"
