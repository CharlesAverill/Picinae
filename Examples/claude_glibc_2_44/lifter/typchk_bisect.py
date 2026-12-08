"""Locate the first ill-typed operation in a lifted program (skills/picinae-sleigh §5:
"binary-search statement prefixes with typchk_stmt to locate the first invalid operation").

  python lifter/typchk_bisect.py <fn>_amd64.v                 # phase 1: which instructions
  python lifter/typchk_bisect.py <fn>_amd64.v 0x1c1234 ...    # phase 2: which statement

Writes lifter/bisect_<fn>.v: the program definition from the lift (without its welltyped
theorem) followed by Eval commands.  Compile with the same limits as typecheck.sh:

  ulimit -v 8000000; OCAMLRUNPARAM=d=8 rocq c -R ../.. Picinae lifter/bisect_<fn>.v

Phase 1 prints the addresses whose statement fails typchk_stmt (as Picinae_typecheck
checks it: typchk_stmt q x64typctx x64typctx).  Phase 2 binary-searches each given
instruction's statement prefixes and prints (address, n): statement n (from 1) is the
first one after which the prefix no longer type-checks.
"""
import pathlib
import re
import sys

src = pathlib.Path(sys.argv[1])
addrs = sys.argv[2:]
text = src.read_text()
name = re.search(r"Definition (\w+) : program", text).group(1)
body = text[:text.index("Theorem welltyped")]
# Drop the lifter's static-memory proof (xbits_none / solve_equality / SMCorrect): it is
# independent of well-typedness and can fail or exhaust memory on its own.
body = re.sub(r"Theorem xbits_none:.*?(?=\(\* \* \*)", "", body, flags=re.S)

def split_top(s):
    parts, depth, cur, i = [], 0, "", 0
    while i < len(s):
        if s.startswith("$;", i) and depth == 0:
            parts.append(cur.strip()); cur = ""; i += 2; continue
        depth += {"(": 1, ")": -1}.get(s[i], 0)
        cur += s[i]; i += 1
    parts.append(cur.strip())
    return [p for p in parts if p]

insns = {}
for m in re.finditer(r"^\| (0x[0-9a-f]+) => Some \((\d+),(.*?)\n\)\s*$", body, re.S | re.M):
    insns[m.group(1)] = split_top(re.sub(r"\(\*.*?\*\)", " ", m.group(3), flags=re.S))

def seq(stmts):
    out = stmts[-1]
    for st in reversed(stmts[:-1]):
        out = "Seq (%s) (%s)" % (st, out)
    return out

def ok(q):
    return "match typchk_stmt (%s) x64typctx x64typctx with Some _ => true | None => false end" % q

out = [body, "(* ---- typchk_stmt bisection (lifter/typchk_bisect.py) ---- *)",
       "Require Import List.  Import ListNotations."]
if not addrs:
    out += ["Definition insn_ok (a:N) : bool := match %s (fun _ => 0) a with "
            "| Some (_, q) => %s | None => true end." % (name, ok("q")),
            "Eval vm_compute in List.filter (fun a => negb (insn_ok a)) [%s]." % "; ".join(insns)]
else:
    for a in addrs:
        st = insns[a]
        # binary search for the shortest ill-typed prefix, done by Rocq one Eval at a time
        # is awkward; the prefixes are few per instruction, so evaluate them all.
        out.append("Eval vm_compute in (%s, S (List.length (List.filter (fun b:bool => b) [%s])))."
                   % (a, "; ".join(ok(seq(st[:k])) for k in range(1, len(st) + 1))))
dst = src.parent / "lifter" / ("bisect_%s.v" % src.stem)
dst.write_bytes(("\n".join(out) + "\n").encode())
print("wrote", dst, "(%d instructions%s)" % (len(insns), ", phase 2: " + " ".join(addrs) if addrs else ""))
