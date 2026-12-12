#!/bin/bash
# Build and check everything in this folder: the shared lemma files, the lifted
# programs (<fn>_amd64.v, each type-checked by its `welltyped` theorem) and the proofs.
#
#   bash build.sh                 build everything, one file at a time
#   bash build.sh -j 3            up to 3 files at once (each may use up to its memory cap)
#   bash build.sh -n              print the build order and caps, build nothing
#   bash build.sh FILE.v ...      build only these files (their dependencies must be built)
#
# Needs Rocq 9 and Picinae itself built (run `make` in ../..).  Files are compiled in
# dependency order, worked out from their `Require Import` lines, so a file is never
# compiled before a file it imports.
#
# Memory: each file runs under `ulimit -v` (skills/picinae-correctness-verification),
# 8 GB by default and 13 GB for the files listed in HEAVY.  With -j N, the total can reach
# N times the cap; keep it below your RAM.  OCAMLRUNPARAM=d=8 is needed under a cap:
# otherwise OCaml 5 reserves heaps for its default number of domains and aborts at startup.
#
# Results go to build.log (one "ok"/"FAIL" line per file).  Expected: every file ok.  Six
# proofs end in Admitted, each with a note in the file (see docs/rebuild.md); Rocq accepts
# those files, so they still show as ok.  strcmp_avx2 alone takes about an hour.
set -u
cd "$(dirname "$0")"
command -v rocq >/dev/null || eval "$(opam env --switch=rocq_switch 2>/dev/null)"
command -v rocq >/dev/null || { echo "rocq not found (Rocq 9 is needed)" >&2; exit 1; }
[ -f ../../artifact/picinae-core/Picinae_amd64.vo ] || { echo "Picinae is not built: run make in ../.. first" >&2; exit 1; }

J=1; DRY=0
while [ $# -gt 0 ]; do
  case "$1" in
    -j) J=$2; shift 2 ;;
    -n) DRY=1; shift ;;
    *) break ;;
  esac
done

# Files built with 13 GB: the first three need more than 8 GB; the AVX2 ones were
# checked at 13 GB.
HEAVY="amd64_pthread_mutex_lock_proof.v amd64_lfind_proof.v amd64_strsep_proof.v
       amd64_strlen_avx2_proof.v amd64_strchr_avx2_proof.v amd64_strcmp_avx2_proof.v
       amd64_memset_avx2_proof.v"
HEAVY=$(echo $HEAVY)   # one line, so the " name " match below works
export OCAMLRUNPARAM=${OCAMLRUNPARAM:-d=8}
export TMO=${TMO:-7200}          # seconds per file

# "level file" lines: level 0 imports no file of this folder, level k imports some file
# of level k-1.  Files of one level can be built in parallel.
plan=$(python3 - "$@" <<'EOF'
import re, sys, glob
files = sorted(glob.glob('*.v'))
local = {f[:-2] for f in files}
deps = {}
for f in files:
    s = re.sub(r'\(\*.*?\*\)', '', open(f, encoding='utf-8').read(), flags=re.S)
    names = set()
    for m in re.finditer(r'^\s*(?:From\s+\S+\s+)?Require\s+(?:Import\s+|Export\s+)?([^.]*)\.', s, re.M):
        for n in m.group(1).split():
            n = n.split('.')[-1]
            if n in local and n != f[:-2]:
                names.add(n)
    deps[f[:-2]] = names
level = {}
def lv(n, seen=()):
    if n in level: return level[n]
    if n in seen: raise SystemExit('import cycle at ' + n)
    level[n] = 1 + max((lv(d, seen + (n,)) for d in deps[n]), default=-1)
    return level[n]
want = [a[:-2] if a.endswith('.v') else a for a in sys.argv[1:]] or sorted(local)
for n in sorted(want, key=lambda n: (lv(n), n)):
    if n not in local: raise SystemExit('no such file here: %s.v' % n)
    print(lv(n), n + '.v')
EOF
) || exit 1

cap_of() { case " $HEAVY " in *" $1 "*) echo 13000000 ;; *) echo 8000000 ;; esac; }

if [ $DRY = 1 ]; then
  echo "$plan" | while read -r l f; do echo "level $l  cap $(( $(cap_of "$f") / 1000000 )) GB  $f"; done
  exit 0
fi

build_one() {
  f=$1; cap=$2; start=$(date +%s)
  if out=$( (ulimit -v "$cap"; timeout "$TMO" rocq c -R ../../artifact/picinae-core Picinae -R . Picinae.Examples.claude_glibc_2_44 \
             -w -deprecated-missing-stdlib -w -deprecated-syntactic-definition "$f") 2>&1 ); then
    echo "ok $f ($(( $(date +%s) - start )) s)"
  else
    echo "FAIL $f ($(( $(date +%s) - start )) s): $(echo "$out" | grep -m1 -E 'Error|error|out of memory|allocation failure' )"
  fi
}
export -f build_one

: > build.log
for l in $(echo "$plan" | awk '{print $1}' | sort -un); do
  echo "$plan" | awk -v l="$l" '$1 == l {print $2}' | while read -r f; do echo "$f $(cap_of "$f")"; done \
    | xargs -P "$J" -L 1 bash -c 'build_one "$0" "$1"' | tee -a build.log
done
echo "$(grep -c '^ok' build.log) ok, $(grep -c '^FAIL' build.log) failed (see build.log)"
! grep -q '^FAIL' build.log
