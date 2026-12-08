#!/bin/bash
# Type-check every lifted program here (each file ends in `Theorem welltyped ...
# Picinae_typecheck`).  Needs Picinae (../..) built through Picinae_amd64.vo.
#   bash lifter/typecheck.sh [-j N] [files...]      (writes lifter/typecheck.txt)
# Memory cap per skills/picinae-correctness-verification: 8 GB per file, so a runaway
# check fails fast.  Rerun a known-heavy file with CAP=13000000.
# Under an address-space cap OCaml 5 (Rocq 9) aborts at startup ("Not enough heap
# memory to reserve minor heaps") because it reserves minor heaps for its default
# maximum number of domains; OCAMLRUNPARAM=d=8 lowers that maximum.  Also do not
# add `ulimit -s unlimited`, which triggers the same abort.
command -v rocq >/dev/null || eval "$(opam env --switch=rocq_switch 2>/dev/null)"
cd "$(dirname "$0")/.."
J=3
if [ "$1" = "-j" ]; then J=$2; shift 2; fi
FILES=("$@"); [ ${#FILES[@]} -eq 0 ] && FILES=(*_amd64.v)
export CAP=${CAP:-8000000}
export OCAMLRUNPARAM=${OCAMLRUNPARAM:-d=8}
printf '%s\n' "${FILES[@]}" | xargs -P "$J" -I{} bash -c \
  'ulimit -v $CAP; if out=$(rocq c -R ../.. Picinae {} 2>&1); then echo "ok {}"; else echo "FAIL {}: $(echo "$out" | grep -m1 -E "Error|error|out of memory|Stack overflow" )"; fi' \
  | sort > lifter/typecheck.txt
grep -c '^ok' lifter/typecheck.txt; grep '^FAIL' lifter/typecheck.txt
