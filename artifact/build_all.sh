#!/bin/bash
# Check every proof of the paper's evaluation with Rocq.
#
#   artifact/build_all.sh [-j N] [CAMPAIGN ...]
#
# CAMPAIGNs, built in this order by default:
#   core         Picinae itself (ISA models, theory, simplifier, ARMv6-M, memsolve)
#   glibc235     Campaign 1: glibc 2.35, x64 and ARMv8      (Examples/claude)
#   glibc244     Port of campaign 1 to glibc 2.44, x64     (Examples/claude_glibc_2_44)
#   linux        Campaign 3: Linux 6.18.67, x64            (Examples/lin_kernel/x86_64)
#   musl-claude  Campaign 2: musl 1.2.6, x64    (Claude)   (coqettu/claude/x86_64)
#   musl-codex   Campaign 2: musl 1.2.6, x86    (GPT-6.1-Sol) (coqettu/codex/x86)
#   musl-kimi    Campaign 2: musl 1.2.6, ARMv7  (K3.1)     (coqettu/kimi/armv7)
#   musl-grok    Campaign 2: musl 1.2.6, ARMv8  (Grok-bot) (coqettu/grok-bot/aarch64)
#
# Every campaign is built with `make -k`, so one failing file does not stop the
# others.  Logs go to artifact/logs/<campaign>.log.  Afterwards, run
# artifact/count.py to see which files were checked and to recompute the paper's
# counts.
#
# Memory: each rocq process is capped by the campaign's own Makefile (8 GB; up
# to 13 GB for a few glibc 2.44 proofs).  With -j N the total can reach N times
# that.  Keep N * 8 GB within your RAM, or run the whole script inside a
# memory-limited container or cgroup, e.g.
#   systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 artifact/build_all.sh -j 2
# so that the kernel stops a runaway proof instead of the machine thrashing.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"
J=2
while [ $# -gt 0 ]; do
  case "$1" in
    -j) J=$2; shift 2 ;;
    -j*) J=${1#-j}; shift ;;
    -h|--help) sed -n '2,30p' "$0"; exit 0 ;;
    *) break ;;
  esac
done
ALL="core glibc235 glibc244 linux musl-claude musl-codex musl-kimi musl-grok"
CAMPAIGNS=${*:-$ALL}

command -v rocq >/dev/null || { echo "rocq not found (Rocq 9.1 is needed)" >&2; exit 1; }
export OCAMLRUNPARAM=${OCAMLRUNPARAM:-d=8}   # OCaml 5 under ulimit -v (see glibc 2.44 build.sh)
mkdir -p artifact/logs

G244=Examples/claude_glibc_2_44
G244_LIBS="amd64_common.v amd64_cstring.v amd64_simd.v amd64_avx2.v"

run() {  # name, command...
  local name=$1; shift
  local log=artifact/logs/$name.log start=$(date +%s) rc
  echo "== $name: $* (log: $log)"
  ( "$@" ) > "$log" 2>&1; rc=$?
  printf '== %s: exit %d after %d min\n' "$name" "$rc" $(( ($(date +%s) - start) / 60 ))
  return 0
}

for c in $CAMPAIGNS; do
  case "$c" in
    core)        run core make -k -j"$J" ;;
    glibc235)    run glibc235 make -k -j"$J" -C Examples/claude ;;
    glibc244)    run glibc244 bash $G244/build.sh -j "$J" ;;
    linux)
      # The Linux proofs import shared amd64 lemma files from the glibc 2.44 port.
      missing=$(for f in $G244_LIBS; do [ -f $G244/${f%.v}.vo ] || echo $f; done)
      [ -z "$missing" ] || run linux-deps bash $G244/build.sh $missing
      run linux make -k -j"$J" -C Examples/lin_kernel/x86_64/proofs ;;
    musl-claude) run musl-claude make -k -j"$J" -C coqettu/claude/x86_64 ;;
    musl-codex)  run musl-codex make -k -j"$J" -C coqettu/codex/x86 ;;
    musl-kimi)   run musl-kimi make -k -j"$J" -C coqettu/kimi/armv7 ;;
    musl-grok)   run musl-grok make -k -j"$J" -C coqettu/grok-bot/aarch64 ;;
    *) echo "unknown campaign: $c (expected one of: $ALL)" >&2; exit 2 ;;
  esac
done
echo "Done.  Run: python3 artifact/count.py"
