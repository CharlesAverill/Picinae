"""Rewrite the SIMD CALLOTHER constructors (and the mis-specified legacy count-shift
constructors) of Ghidra 12.1's x86 SLEIGH with explicit lane-wise p-code.

  python gen.py <languages dir> <inv.txt>      (inv.txt from inv.py on the UNMODIFIED files)

Rules followed (picinae-sleigh skill + what the Picinae lifter can represent):
  * every operand is read once into a local before any destination is written;
  * a lane at offset 0 of a wider local is read as `v[0,w] & mask` (see lane());
  * no bit-range writes to locals (the lifter cannot merge a partial write of a unique);
    lanes are written to registers, whose sub-ranges the lifter merges;
  * no product of a 1-bit boolean: booleans are zero-extended to >= 2 bytes first;
  * no shift whose count is wider than the lane: counts are clamped to the lane width
    in a 64-bit local, then truncated;
  * VEX-encoded writes zero the destination up to bit 511 (the ZMM base register).
"""
import re
import sys
import pathlib

D = pathlib.Path(sys.argv[1])
INV = pathlib.Path(sys.argv[2]).read_text().splitlines()

# Left as stock Ghidra: these instructions occur in the glibc 2.35 lifts, whose lifter
# expanded their CALLOTHERs itself (vpcmpeqb_avx[2], vpminub_avx[2], vpor_avx[2],
# vpand_avx[2], vmovntdq_avx).  The lifter in lifter/pcode2coq reproduces that expansion,
# so these instructions lift to the same IL in 2.35 and 2.44 (needed to port the proofs).
# MOVBE (swap_bytes) is NOT kept stock: stock MOVBE r32 does not zero bits 63:32, and the
# only lifted function using it (memcmp_avx2) has no 2.35 proof to port.
KEEP_STOCK = {"VPAND", "VPOR", "VPCMPEQB", "VPMINUB", "VMOVNTDQ"}

TAG = "# Picinae: explicit p-code (was %s)."

def lanes(nbytes, lbytes):
    return [(i * lbytes * 8, lbytes * 8) for i in range(nbytes // lbytes)]

def rng(v, o, w, n):
    return v if (o == 0 and w == n * 8) else "%s[%d,%d]" % (v, o, w)

def lane(v, o, w, n):
    """Read lane [o,w] of local v for use as an operand.  SLEIGH folds a single-use
    `local x = v[0,w]` into the low bytes of v, and the lifter then reads such a lane-0
    sub-varnode of a temporary as the whole temporary; masking makes the low lane an
    explicit operation whose low w bits are right however the lifter sizes it."""
    if o == 0 and w < n * 8:
        assert w <= 64
        return "%s[0,%d] & 0x%x" % (v, w, (1 << w) - 1)
    return rng(v, o, w, n)

# ---------------------------------------------------------------- operand model
def vex_ops(ops):
    """dest (lane view), zero-target, srcA, srcB, N bytes for VEX NDS forms."""
    d, a, b = [x.strip() for x in ops]
    n = 32 if d.startswith("Ymm") else 16
    return d, "ZmmReg1", a, b, n

def body(lines):
    # Prefix every local with t_: short names such as m8 or b collide with global SLEIGH symbols.
    names = set(re.findall(r"^local (\w+):", "\n".join(lines), re.M))
    if names:
        pat = re.compile(r"\b(%s)\b" % "|".join(sorted(names, key=len, reverse=True)))
        lines = [l if l.startswith("#") else pat.sub(r"t_\1", l) for l in lines]
    return "{\n" + "".join("\t" + l + "\n" for l in lines) + "}"

# ---------------------------------------------------------------- families
def g_bitwise(mn, ops):
    d, z, a, b, n = vex_ops(ops)
    out = ["local a:%d = %s;" % (n, a), "local b:%d = %s;" % (n, b)]
    if mn == "VPAND":
        out.append("local r:%d = a & b;" % n)
    elif mn == "VPANDN":
        out += ["local na:%d = ~a;" % n, "local r:%d = na & b;" % n]
    elif mn == "VPOR":
        out.append("local r:%d = a | b;" % n)
    out.append("%s = zext(r);" % z)
    return out

def g_cmpeq(mn, ops):
    d, z, a, b, n = vex_ops(ops)
    L = {"B": 1, "W": 2, "D": 4}[mn[-1]]
    out = ["local a:%d = %s;" % (n, a), "local b:%d = %s;" % (n, b), "%s = 0;" % z]
    for i, (o, w) in enumerate(lanes(n, L)):
        out += ["local x%d:%d = %s;" % (i, L, lane("a", o, w, n)), "local y%d:%d = %s;" % (i, L, lane("b", o, w, n))]
        if L == 1:
            out += ["local e%d:2 = zext(x%d == y%d);" % (i, i, i),
                    "local p%d:2 = e%d * 0xff;" % (i, i),
                    "%s[%d,8] = p%d:1;" % (d, o, i)]
        else:
            out += ["local e%d:%d = zext(x%d == y%d);" % (i, L, i, i),
                    "%s[%d,%d] = 0 - e%d;" % (d, o, w, i)]
    return out

def g_minmax(mn, ops):
    d, z, a, b, n = vex_ops(ops)
    kind, sign, size = mn[2:5], mn[5], mn[6]          # VPMINUB -> MIN U B
    L = {"B": 1, "W": 2, "D": 4}[size]
    lt = "s<" if sign == "S" else "<"
    out = ["local a:%d = %s;" % (n, a), "local b:%d = %s;" % (n, b), "%s = 0;" % z]
    K = max(L, 2)
    for i, (o, w) in enumerate(lanes(n, L)):
        # take y (the second source) when it is the min/max, else x
        cond = ("y%d %s x%d" if kind == "MIN" else "x%d %s y%d") % (i, lt, i)
        out += ["local x%d:%d = %s;" % (i, L, lane("a", o, w, n)),
                "local y%d:%d = %s;" % (i, L, lane("b", o, w, n)),
                "local c%d:%d = zext(%s);" % (i, K, cond),
                "local m%d:%d = 0 - c%d;" % (i, K, i)]
        mk = "m%d" % i
        if L == 1:
            out.append("local k%d:1 = m%d:1;" % (i, i))
            mk = "k%d" % i
        out.append("%s[%d,%d] = x%d ^ ((x%d ^ y%d) & %s);" % (d, o, w, i, i, i, mk))
    return out

def shift_lanes(dest, src, n, L, arith, left):
    W = L * 8
    out = []
    if arith:
        out += ["local big:8 = zext(cnt > %d);" % (W - 1),
                "local bm:8 = 0 - big;",
                "local cl:8 = cnt ^ ((cnt ^ %d) & bm);" % (W - 1),
                ("local sh:%d = cl:%d;" % (L, L)) if L < 8 else "local sh:8 = cl;"]
    else:
        out += ["local inr:%d = zext(cnt < %d);" % (L, W),
                "local keep:%d = 0 - inr;" % L,
                ("local sh:%d = cnt:%d;" % (L, L)) if L < 8 else "local sh:8 = cnt;"]
    op = "s>>" if arith else ("<<" if left else ">>")
    for i, (o, w) in enumerate(lanes(n, L)):
        if (o, w) != (0, n * 8):
            out.append("local v%d:%d = %s;" % (i, L, lane(src, o, w, n)))
            ln = "v%d" % i
        else:
            ln = src
        val = "%s %s sh" % (ln, op)
        if not arith:
            val = "(%s) & keep" % val
        out.append("%s = %s;" % (rng(dest, o, w, n), val))
    return out

def g_shift(mn, ops, header):
    m = re.match(r"V?PS(LL|RL|RA)(W|D|Q)$", mn)
    left, arith = m.group(1) == "LL", m.group(1) == "RA"
    L = {"W": 2, "D": 4, "Q": 8}[m.group(2)]
    ops = [x.strip() for x in ops]
    out = []
    hdr = None
    if mn.startswith("V"):
        if ops[-1] == "imm8":                       # VPSxx vvvv, reg, imm8
            d, s = ops[0], ops[1]
            n = 32 if d.startswith("vexVVVV_Ymm") else 16
            out += ["local src:%d = %s;" % (n, s), "local cnt:8 = imm8;", "vexVVVV_ZmmReg = 0;"]
            hdr = header.replace("& %s;" % d, "& %s & vexVVVV_ZmmReg;" % d, 1)
            assert hdr != header, header
        else:                                       # VPSxx dest, vvvv, xmm/m128 count
            d, a, c = ops
            n = 32 if d.startswith("Ymm") else 16
            out += ["local src:%d = %s;" % (n, a), "local cs:16 = %s;" % c,
                    "local cnt:8 = %s;" % lane("cs", 0, 64, 16), "ZmmReg1 = 0;"]
    else:
        d = ops[0]
        n = 8 if d.startswith("mmx") else 16
        out.append("local src:%d = %s;" % (n, d))
        c = ops[1]
        if c == "imm8":
            out.append("local cnt:8 = imm8;")
        elif n == 8:
            out.append("local cnt:8 = %s;" % c)
        else:
            out += ["local cs:16 = %s;" % c, "local cnt:8 = %s;" % lane("cs", 0, 64, 16)]
    out += shift_lanes(d, "src", n, L, arith, left)
    return out, hdr

def g_bytesh(mn, ops, header):                      # VPSLLDQ / VPSRLDQ vvvv, reg, imm8
    d, s = ops[0].strip(), ops[1].strip()
    n = 32 if d.startswith("vexVVVV_Ymm") else 16
    hdr = header.replace("& %s;" % d, "& %s & vexVVVV_ZmmReg;" % d, 1)
    op = "<<" if mn == "VPSLLDQ" else ">>"
    # A count above 15 bytes shifts >= 128 bits, which gives 0 in p-code and in Picinae.
    out = ["local src:%d = %s;" % (n, s), "local cnt:8 = imm8;", "local sh:16 = zext(cnt) * 8;",
           "vexVVVV_ZmmReg = 0;"]
    for i, (o, w) in enumerate(lanes(n, 16)):
        if n == 16:
            out.append("%s = src %s sh;" % (d, op))
        elif o == 0:
            # low 128-bit lane: isolate it with shifts (no 128-bit mask constant), shift in 256 bits
            out += ["local lo:32 = (src << 128) >> 128;", "local sh32:32 = zext(cnt) * 8;",
                    "local r0:32 = lo %s sh32;" % op, "%s = r0:16;" % rng(d, o, w, n)]
        else:
            out.append("local v%d:16 = src[%d,128];" % (i, o))
            out.append("%s = v%d %s sh;" % (rng(d, o, w, n), i, op))
    return out, hdr

ORD = "imm8 & Order0 & Order1 & Order2 & Order3"

def g_shuf(mn, ops, header):
    ops = [x.strip() for x in ops]
    d, s = ops[0], ops[1]
    vex = mn.startswith("V")
    if d.startswith("mmx"):
        n = 8
    else:
        n = 32 if d.startswith("Ymm") else 16
    hdr = re.sub(r";\s*imm8\s*(\{.*)?$", lambda m: "; " + ORD + ((" " + m.group(1)) if m.group(1) else ""), header)
    assert hdr != header, header
    out = ["local s:%d = %s;" % (n, s)]
    if vex:
        out.append("ZmmReg1 = 0;")
    base = mn.lstrip("V")
    for j in range(max(1, n // 16)):
        b = 128 * j
        if base == "PSHUFD":
            cs = ["c%d_%d" % (j, k) for k in range(4)]
            out += ["local %s:4 = %s;" % (cs[k], lane("s", b + 32 * k, 32, n)) for k in range(4)]
            out += ["shuffle_4(%s[%d,32],Order%d,%s);" % (d, b + 32 * k, k, ",".join(cs)) for k in range(4)]
        else:
            if base == "PSHUFW":
                wb, keep = 0, None
            elif base == "PSHUFLW":
                wb, keep = b, b + 64
            else:  # PSHUFHW
                wb, keep = b + 64, b
            cs = ["c%d_%d" % (j, k) for k in range(4)]
            out += ["local %s:2 = %s;" % (cs[k], lane("s", wb + 16 * k, 16, n)) for k in range(4)]
            out += ["shuffle_4(%s[%d,16],Order%d,%s);" % (d, wb + 16 * k, k, ",".join(cs)) for k in range(4)]
            if keep is not None:
                out.append("%s[%d,64] = s[%d,64];" % (d, keep, keep))
    return out, hdr

def bswap(v, n):
    terms = []
    for i in range(n):
        src = "(%s >> %d)" % (v, 8 * i) if i else v
        t = "(%s & 0xff)" % src if i != n - 1 else src
        sh = 8 * (n - 1 - i)
        terms.append("(%s << %d)" % (t, sh) if sh else t)
    return " | ".join(terms)

def g_movbe(mn, ops, header):
    d, s = [x.strip() for x in ops]
    n = {"16": 2, "32": 4, "64": 8}[re.search(r"(16|32|64)", d).group(1)]
    out = ["local v:%d = %s;" % (n, s), "%s = %s;" % (d, bswap("v", n))]
    hdr = None
    if d == "Reg32":                                  # 32-bit GPR writes zero-extend in 64-bit mode
        out.append("build check_Reg32_dest;")
        hdr = header.replace("Reg32 ... & m32", "Reg32 ... & check_Reg32_dest ... & m32", 1)
        assert hdr != header
    return out, hdr

def g_nt(mn, ops, header):
    d, s = [x.strip() for x in ops]
    if mn == "VMOVNTDQA":
        n = 32 if d.startswith("Ymm") else 16
        return ["local tmp:%d = %s;" % (n, s), "ZmmReg1 = zext(tmp);"], None
    if mn == "MOVNTDQA":
        return ["%s = %s;" % (d, s)], None          # legacy SSE: bits above 127 unchanged
    return ["%s = %s;" % (d, s)], None              # non-temporal hint has no architectural effect

# ---------------------------------------------------------------- constructor spans
def spans(lines):
    i = 0
    while i < len(lines):
        if lines[i].startswith(":"):
            j = i
            while "{" not in lines[j].split("#")[0]:
                j += 1
            k = j
            depth = lines[j][lines[j].index("{"):].count("{") - lines[j][lines[j].index("{"):].count("}")
            while depth > 0:
                k += 1
                depth += lines[k].count("{") - lines[k].count("}")
            yield i, j, k
            i = k + 1
        else:
            i += 1

targets = {}
for l in INV:
    mn, kind, loc = l.split()[:3]
    f, ln = loc.split(":")
    legacy_shift = re.match(r"PS(LL|RL|RA)[WDQ]$", mn)
    if kind == "CALLOTHER" or legacy_shift:
        targets.setdefault(f, set()).add(int(ln))

count = 0
for f, lns in targets.items():
    p = D / f
    lines = p.read_bytes().decode().split("\n")
    edits = []
    for i, j, k in spans(lines):
        if i + 1 not in lns:
            continue
        head = "\n".join(lines[i:j + 1])
        head_txt = head[:head.index("{", head.index(" is ") if " is " in head else 0)]
        mn = head_txt[1:].split()[0]
        if mn in KEEP_STOCK:
            continue
        opstr = head_txt[1 + len(mn):head_txt.index(" is ")]
        ops = [o for o in opstr.split(",")]
        if re.match(r"PS(LL|RL|RA)[WDQ]$", mn) and "imm8" in opstr and f == "ia.sinc":
            # legacy immediate forms: only the CALLOTHER ones (PSLLW/PSRAW) are rewritten;
            # the other immediate forms already have correct p-code.
            if not re.search(r"\b(psllw|psraw)\(", "\n".join(lines[j:k + 1])):
                continue
        old_call = re.findall(r"\b(\w+)\s*\(", "\n".join(lines[j:k + 1]).split("{", 1)[1])
        what = ("CALLOTHER " + old_call[0]) if old_call and old_call[0] != "zext" else "p-code whose shift count was not bits 63:0 of the count operand clamped to the lane width"
        hdr = None
        if mn in ("VPAND", "VPANDN", "VPOR"):
            out = g_bitwise(mn, ops)
        elif re.match(r"VPCMPEQ[BWD]$", mn):
            out = g_cmpeq(mn, ops)
        elif re.match(r"VPM(IN|AX)[SU][BWD]$", mn):
            out = g_minmax(mn, ops)
        elif re.match(r"V?PS(LL|RL|RA)[WDQ]$", mn):
            out, hdr = g_shift(mn, ops, head_txt)
        elif mn in ("VPSLLDQ", "VPSRLDQ"):
            out, hdr = g_bytesh(mn, ops, head_txt)
        elif re.match(r"V?PSHUF(D|HW|LW|W)$", mn):
            out, hdr = g_shuf(mn, ops, head_txt)
        elif mn == "MOVBE":
            out, hdr = g_movbe(mn, ops, head_txt)
        elif "MOVNT" in mn:
            out, hdr = g_nt(mn, ops, head_txt)
        else:
            raise SystemExit("no generator for %s at %s:%d" % (mn, f, i + 1))
        newhead = (hdr if hdr is not None else head_txt).rstrip()
        text = newhead + "\n" + body([TAG % what] + out)
        edits.append((i, k, text))
    for i, k, text in sorted(edits, reverse=True):
        lines[i:k + 1] = text.split("\n")
    p.write_bytes("\n".join(lines).encode())        # keep Ghidra's LF line endings
    count += len(edits)
    print(f, len(edits), "constructors rewritten (of", len(lns), "listed)")
print("total", count)
