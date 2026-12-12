#!/bin/sh
# Link the root build's compiled Picinae files into artifact/picinae-core/.
#
# Each campaign maps artifact/picinae-core (not the whole repository) to the
# logical name Picinae, so that `Require Import Picinae_amd64.` finds the core,
# while same-named files of other campaigns (e.g. amd64_common.v in both glibc
# directories) stay invisible and cannot make a Require ambiguous.
# Run by the root Makefile after building; safe to run again.
cd "$(dirname "$0")/picinae-core" || exit 1
for v in *.v; do
  b=${v%.v}
  [ -f ../../$b.vo ] || { echo "link_core: ../../$b.vo missing; run make at the repository root" >&2; exit 1; }
  for ext in vo vos vok glob; do
    [ -e ../../$b.$ext ] && ln -sfn ../../$b.$ext $b.$ext
  done
done
exit 0
