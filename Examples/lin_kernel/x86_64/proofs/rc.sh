#!/bin/bash
# Compile one file (a lift in ../programs or a proof here) with a memory cap, as the
# correctness-verification skill asks:  bash rc.sh <file.v> [GB, default 8]
# Under an address-space cap OCaml 5 needs OCAMLRUNPARAM=d=8 to start (see
# ../../../claude_glibc_2_44/lifter/typecheck.sh).
command -v rocq >/dev/null || eval "$(opam env --switch=rocq_switch 2>/dev/null)"
cd "$(dirname "$0")"
export OCAMLRUNPARAM=${OCAMLRUNPARAM:-d=8}
ulimit -v $(( ${2:-8} * 1000000 ))
/usr/bin/time -f "%e s, %M KB peak" rocq c -R ../../../../artifact/picinae-core Picinae -Q ../../../claude_glibc_2_44 Picinae.Examples.claude_glibc_2_44 -R .. Picinae.Examples.lin_kernel.x86_64 \
  -w -deprecated-missing-stdlib -w -deprecated-syntactic-definition "$1"
