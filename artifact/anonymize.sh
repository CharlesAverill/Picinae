#!/bin/bash
# Make an anonymized copy of this artifact for double-blind review.
#
#   artifact/anonymize.sh OUTDIR
#
# Exports the committed tree (no .git), plus the untracked musl binaries
# in coqettu/alpine_musl, to OUTDIR/picinae, writes OUTDIR/picinae.tar.gz,
# and checks that no identifying string is left.  The repository itself
# is not modified.
#
# Changes made to the copy:
# * author and institution names, emails, user names, hosts and home
#   directories are replaced (in .v files only inside comments, which
#   the script verifies);
# * the Grok-bot Ghidra project database (coqettu/grok-bot/aarch64/ghidra),
#   which records local paths in binary form, is left out.  It is only used
#   to re-lift, and lift.sh recreates it from the binary;
# * this script itself is left out.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
OUT=${1:?usage: artifact/anonymize.sh OUTDIR}
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
DST=$OUT/picinae
case "$DST" in "$ROOT"|"$ROOT"/*) echo "OUTDIR must be outside the repository" >&2; exit 1 ;; esac
rm -rf "$DST"; mkdir -p "$DST"

cd "$ROOT"
git archive --format=tar HEAD | tar -x -C "$DST"
[ -d coqettu/alpine_musl ] && cp -a coqettu/alpine_musl "$DST/coqettu/"
rm -rf "$DST/coqettu/grok-bot/aarch64/ghidra" "$DST/artifact/anonymize.sh"

# Same-length replacements keep the ASCII-art banners of the core files aligned.
# Order matters: specific patterns before general ones.
SED=(
  -e 's/Kevin W\. Hamlen/Anonymous      /g'
  -e 's/The University of Texas at Dallas/Anonymous Institution            /g'
  -e 's/Proved by Kevin Hamlen/Proved by an author/g'
  -e 's/\\author{[^}]*\\\\\[1ex\]/\\author{Anonymous Authors \\\\[1ex]/'
  -e 's/Ilan Buzzetti      (Ilan\.Buzzetti@UTDallas\.edu)/Anonymous/g'
  -e 's/Shreya Soman       (Shreya\.Soman@UTDallas\.edu)/Anonymous/g'
  -e 's/[A-Za-z.]*@UTDallas\.edu/anonymous@example.org/g'
  -e 's/Charles Averill\|Ilan Buzzetti\|Shreya Soman\|Kevin Hamlen/Anonymous/g'
  -e 's/UTD-SL2lab/anonymous/g'
  -e 's#/home/charlesaverill#/home/user#g; s#/home/ixb#/home/user#g; s#-home-ixb-#-home-user-#g'
  -e 's/Shreya EDIT/EDIT/g; s/IXB_EDIT/EDIT/g'
  -e "s/ixb's own hands/hand edits/g"
  -e 's#\bixb/##g; s#\bbuzzetti/##g; s#\bhenry/##g'
  -e 's/(\*                    ixb                        \*)/(*                                               *)/'
  -e 's/\bdebixb\b/the build host/g'
  -e "s/\\b\\(Ilan\\|Garry\\)'s\\b/the user's/g"
  -e 's/\b\(Ilan\|Garry\)\b/the user/g'
  -e 's/\bixb\b/user/g'
)
PAT='Hamlen|Averill|charlesaverill|Buzzetti|Soman|Shreya|\bIlan\b|Garry|UTDallas|UT ?Dallas|University of Texas|\bUTD\b|SL2lab|\bixb\b|debixb|/home/ixb|IXB'

cd "$DST"
mapfile -t files < <(grep -rlIE "$PAT" . || true)
for f in "${files[@]}"; do
  case "$f" in *.v) cp "$f" "$f.orig" ;; esac
  sed -i "${SED[@]}" "$f"
done

# .v files: the code outside comments must be unchanged.
python3 - <<'EOF'
import os, sys
def strip(s):
    out, depth, i, n = [], 0, 0, len(s)
    while i < n:
        if s.startswith('(*', i): depth += 1; i += 2
        elif depth and s.startswith('*)', i): depth -= 1; i += 2
        elif depth: i += 1
        elif s[i] == '"':
            j = s.find('"', i + 1); j = n if j < 0 else j + 1
            out.append(s[i:j]); i = j
        else: out.append(s[i]); i += 1
    return ''.join(out)
bad = 0
for d, _, fs in os.walk('.'):
    for f in fs:
        if f.endswith('.v.orig'):
            p = os.path.join(d, f)
            a, b = open(p).read(), open(p[:-5]).read()
            if strip(a) != strip(b):
                print('code changed:', p[:-5]); bad += 1
            os.remove(p)
sys.exit(bad)
EOF

left=$(grep -rlaE "$PAT" . || true)
if [ -n "$left" ]; then
  echo "identifying strings remain in:" >&2; echo "$left" >&2; exit 1
fi

cd "$OUT"
tar --owner=0 --group=0 --numeric-owner --sort=name -czf picinae.tar.gz picinae
echo "anonymized copy: $DST"
echo "archive:         $OUT/picinae.tar.gz ($(du -h picinae.tar.gz | cut -f1))"
