"""Post-process freshly lifted kernel programs (lift.ps1 runs this).

1. Prefix: programs/<fn>_amd64.v becomes programs/lk_<fn>_amd64.v (reason below).
2. UD2: the `Nop; Jmp (Var (V_TEMP n))` pcode2coq makes of UD2 becomes `Exn 6` (see below).
3. lift_index.txt: file names get the prefix, and signed addresses are printed unsigned.
All three steps are idempotent.

Rocq resolves a short `Require Import foo_amd64.` against every module under the
`-R <Picinae> Picinae` tree.  Several kernel names (strlen, strcmp, bsearch, ...) already
exist as modules in Examples/claude, Examples/claude_glibc_2_44 or coqettu/, so an
unprefixed kernel `bsearch_amd64.vo` would make those builds fail with "matches several
files".  This renames programs/<fn>_amd64.v to programs/lk_<fn>_amd64.v and the program
`<fn>_amd64` inside it to `lk_<fn>_amd64`.  Files that already start with lk_ are left
alone, so it is safe to run more than once.

    python postprocess.py            (from this directory)
"""
import pathlib
import re

prog_dir = pathlib.Path(__file__).resolve().parent.parent / "programs"
for f in sorted(prog_dir.glob("*_amd64.v")):
    if f.name.startswith("lk_"):
        continue
    old = f.stem                      # e.g. strlen_amd64
    new = "lk_" + old
    text = f.read_text()
    text = re.sub(r"\b%s\b" % re.escape(old), new, text)
    target = prog_dir / (new + ".v")
    target.write_text(text)
    f.unlink()
    print("%s -> %s" % (f.name, target.name))

# UD2 (the kernel's BUG()/WARN() trap): SLEIGH gives it as CALLOTHER
# invalidInstructionException followed by an indirect branch through a temporary that
# nothing assigns, which pcode2coq lifts as `Nop; Jmp (Var (V_TEMP n))`.  That is not
# well-typed, and the Nop hides the trap.  The instruction raises #UD, CPU exception
# vector 6, which Picinae states directly as `Exn 6` (the trace ends with Raise 6).
UD2 = re.compile(
    r"(\| 0x[0-9a-f]+ => Some \(2,\n)"
    r"\tNop \(\* Unmodeled Op: CALLOTHER invalidInstructionException \*\) \$;\n"
    r"\tJmp \(Var \(V_TEMP 0x[0-9a-f]+\)\)\n\)")
for f in sorted(prog_dir.glob("lk_*_amd64.v")):
    text = f.read_text()
    new, n = UD2.subn(r"\1\tExn 6 (* UD2 raises #UD; rewritten by lifter/postprocess.py *)\n)", text)
    if n:
        f.write_text(new)
        print("%s: %d UD2 -> Exn 6" % (f.name, n))

index = prog_dir / "lifter" / "lift_index.txt"
if index.exists():
    lines = []
    for line in index.read_text().splitlines():
        line = re.sub(r"(?<![\w])(?!lk_)(\w+_amd64)\.v\b", r"lk_\1.v", line)
        # lift_each.py prints Address.getOffset() signed: 0x-7e9e89c0 means 0xffffffff81617640.
        line = re.sub(r"0x-([0-9a-f]+)", lambda m: "0x%x" % ((1 << 64) - int(m.group(1), 16)), line)
        lines.append(line)
    index.write_text("\n".join(lines) + "\n")
