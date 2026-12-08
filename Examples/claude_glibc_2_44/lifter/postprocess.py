"""Name the lifts that glibc 2.44 exports under one name at several addresses.

Run after lift.ps1 (lift_each.py suffixes a repeated name with its entry address):
  * memcpy: keep memcpy@GLIBC_2.2.5 (SSE2 code, 0x1c2030) as memcpy_amd64; drop the
    PLT stub (0x1286a0) and the memcpy@@GLIBC_2.14 IFUNC resolver (0x1b8930).
  * cf{get,set}{i,o}speed: the @GLIBC_2.2.5 versions (0x29b9xx) become *_compat_amd64;
    the plain names stay the @@GLIBC_2.42 defaults.
Also rewrites lift_index.txt to the final file names.
"""
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
OUT = HERE.parent

DROP = ["memcpy_amd64.v", "memcpy_0x1b8930_amd64.v"]           # PLT stub, IFUNC resolver
RENAME = {
    # Internal IFUNC targets: Ghidra names them FUN_<addr> in the stripped binary; the
    # symbols come from libc6-dbg's libc.so.6.debug (BuildID 5c6ef14e...), names as in 2.35.
    # glibc 2.38+ dropped __strspn_sse2/__strcspn_sse2; the non-SSE4.2 fallbacks are the
    # C functions __strspn_generic/__strcspn_generic.
    "FUN_001c1760": "memchr_sse2",
    "FUN_001c9110": "strlen_sse2",
    "FUN_001cede0": "strnlen_sse2",
    "FUN_001cfa40": "strspn_generic",
    "FUN_001cf7c0": "strcspn_generic",
    "FUN_0029f400": "strlen_avx2",
    "FUN_0029e820": "strchr_avx2",
    "FUN_0029ec50": "strcmp_avx2",
    "FUN_0029bf20": "memcmp_avx2",
    "FUN_0029c680": "memmove_avx",
    "FUN_0029d080": "memset_avx2",
    "memcpy_0x1c2030": "memcpy",
    "cfgetospeed_0x29b940": "cfgetospeed_compat",
    "cfgetispeed_0x29b950": "cfgetispeed_compat",
    "cfsetospeed_0x29b960": "cfsetospeed_compat",
    "cfsetispeed_0x29b9c0": "cfsetispeed_compat",
}

index = (HERE / "lift_index.txt").read_text().splitlines()
if (OUT / "memcpy_0x1c2030_amd64.v").exists():      # fresh lift output, not yet processed
    for name in DROP:
        (OUT / name).unlink(missing_ok=True)
        index = [l for l in index if not l.endswith(" " + name)]
for old, new in RENAME.items():
    src = OUT / (old + "_amd64.v")
    if not src.exists():
        continue
    text = re.sub(r"\b%s_amd64\b" % re.escape(old), new + "_amd64", src.read_text())
    (OUT / (new + "_amd64.v")).write_text(text)
    src.unlink()
    index = [l.replace(old + "_amd64.v", new + "_amd64.v") for l in index]
(HERE / "lift_index.txt").write_text("\n".join(index) + "\n")
left = sorted(p.name for p in OUT.glob("*_0x*_amd64.v"))
print("files:", len(list(OUT.glob("*_amd64.v"))), "unrenamed:", left)
