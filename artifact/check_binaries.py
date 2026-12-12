#!/usr/bin/env python3
"""Check binaries against the SHA-256 hashes cited by the lifted programs.

    python3 artifact/check_binaries.py            # list the binaries the lifts cite
    python3 artifact/check_binaries.py PATH ...   # hash these files / every file under these dirs

Every lifted program begins with a header naming the binary it was lifted from
and its SHA-256, e.g.

    (* Automatically generated with pcode2coq
    arch: amd64
    file: ld-musl-x86_64.so.1
    SHA256: cc3e0200...

Given directories, this script hashes every file in them and reports, for each
cited (file, hash) pair, whether a file with that hash was found.
"""
import hashlib, os, re, sys
from collections import defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SKIP = {'.git', 'artifact', 'wip'}


def cited():
    pairs = defaultdict(set)  # (file, sha) -> set of lifted .v files
    for d, sub, files in os.walk(ROOT):
        sub[:] = [s for s in sub if s not in SKIP]
        for f in files:
            if not f.endswith('.v'):
                continue
            p = os.path.join(d, f)
            if os.path.islink(p):
                continue
            head = open(p, encoding='utf-8', errors='replace').read(3000)
            if 'Automatically generated' not in head[:600]:
                # Proof headers (PROVENANCE section) cite "Binary: <path> ... sha256 <hash>".
                for m in re.finditer(r'(?:Binary:\s*(\S+)|libc\.so\.6)[^\n]*(?:\n[^\n]*){0,2}?sha256\s+\(?([0-9a-f]{64})', head):
                    pairs[(os.path.basename(m.group(1) or 'libc.so.6').rstrip(','), m.group(2))].add(os.path.relpath(d, ROOT))
                continue
            fm = re.search(r'^file:\s*(\S+)', head, re.M)
            hm = re.search(r'^SHA256:\s*([0-9a-fA-F]{64})', head, re.M)
            if fm and hm:
                pairs[(fm.group(1), hm.group(1).lower())].add(os.path.relpath(d, ROOT))
    return pairs


def main():
    pairs = cited()
    found = {}
    for d in sys.argv[1:]:
        walk = [(os.path.dirname(d), [], [os.path.basename(d)])] if os.path.isfile(d) else os.walk(d)
        for dd, _, files in walk:
            for f in files:
                p = os.path.join(dd, f)
                if os.path.isfile(p):
                    h = hashlib.sha256(open(p, 'rb').read()).hexdigest()
                    found.setdefault(h, p)
    bad = 0
    for (name, sha), dirs in sorted(pairs.items()):
        where = ', '.join(sorted(dirs))
        if not sys.argv[1:]:
            print(f"{name:<28} {sha[:16]}...  cited in {where}")
        elif sha in found:
            print(f"ok       {name:<28} {sha[:16]}...  = {found[sha]}")
        else:
            bad += 1
            print(f"MISSING  {name:<28} {sha[:16]}...  (cited in {where})")
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
