#!/usr/bin/env python3
"""Generate proofs for single-instruction tail-call wrappers (b callee),
reusing the callee partial-correctness theorem via GrokTail.tailcall_satisfies_all.
Grok Bot (agent coqettu).  usage: gen_tail.py <outdir> <wrapperlist file>"""
import sys, re, shutil
base = "/home/ixb/research/picinae-llm/coqettu/grok-bot/aarch64/"
PR = chr(39)
def parse(callee):
    t = open(base + f"proofs/{callee}_proof.v").read()
    i = t.index(f"Theorem {callee}_partial_correctness:")
    j = t.index("satisfies_all prog", i); k = t.index("\n", j)
    head = t[i:j]; concl = t[j:k].strip()
    binders = re.search(r"∀ (.*?)\n", head).group(1)
    hyps = []; s = head[head.index("\n", head.index("∀")):]
    d = 0; cur = ""
    for ch in s:
        if ch == "(":
            d += 1
            if d == 1: cur = ""; continue
        if ch == ")":
            d -= 1
            if d == 0: hyps.append(cur.strip()); continue
        if d >= 1: cur += ch
    lif = re.findall(r"From Grok.lifted Require (?:Import )?(.*)\.", t)[0]
    return binders, hyps, concl, lif.split()
def gen(outdir, w, waddr_elf, callee, alias_of=None):
    binders, hyps, concl, lif = parse(callee)
    g = waddr_elf + 0x100000
    isps = lambda h: re.match(r"\w+\s*:\s*prog_subset\b", h) is not None
    progh = [h for h in hyps if isps(h)]
    others = [h for h in hyps if not isps(h) and not h.startswith("ENTRY")]
    names = [h.split(":", 1)[0].strip() for h in others]
    types = [h.split(":", 1)[1].strip() for h in others]
    P = " /\\ ".join(f"({ty})" for ty in types)
    pats = " & ".join(f"H{i}" for i in range(len(types)))
    thm_hyps = f"    (PW: prog_subset {w}_armv8 prog) " + " ".join(f"({h})" for h in progh) + "\n" + \
               f"    (ENTRY: startof t xs{PR} = (Addr {hex(g)}, s))\n    " + " ".join(f"({h})" for h in others)
    lifted = " ".join(dict.fromkeys([f"{w}_armv8"] + lif))
    note = f" (same machine code as {alias_of})" if alias_of else ""
    hdr = f"""(* {w} -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64: a single tail branch to {callee}{note}

   SEMANTICS
   ---------
   {w} is compiled to one instruction, b {callee}: the locale argument (if
   any) is ignored and the arguments are passed through unchanged, as in
   musl (the _l variants ignore their locale_t; iswblank is isblank;
   strcoll and wcscoll are strcmp and wcscmp in musl C locale handling).

   SPECIFICATION
   -------------
   Exactly the specification of {callee} (see proofs/{callee}_proof.v): the
   theorem below has the same hypotheses and the same invariant set as
   {callee}_partial_correctness, started at the entry of {w}; it is proved
   from that theorem with GrokTail.tailcall_satisfies_all.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            {w} at {hex(waddr_elf)} (ELF vaddr); {hex(g)} in Ghidra (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck, project aarch64/ghidra2;
            see ../lifted/{w}_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input/Output: as for {callee}; the program must contain both {w} and
            {callee} (and whatever {callee} itself calls).
 *)
"""
    assert "(*" not in hdr[2:].split("\n *)\n")[0] and "*)" not in hdr.split("\n *)\n")[0]
    body = f"""
From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import {lifted}.
From Grok.lib Require Import GrokCommon GrokTail.
From Grok.proofs Require Import {callee}_proof.
Import ARM8Notations.
Open Scope N.

Theorem {w}_nwc: ∀ s2 s1, {w}_armv8 s1 = {w}_armv8 s2.
Proof. reflexivity. Qed.

Theorem {w}_welltyped: welltyped_prog arm8typctx {w}_armv8.
Proof. Picinae_typecheck. Qed.

Theorem {w}_partial_correctness:
  ∀ {binders}
{thm_hyps},
  {concl}
Proof.
  intros.
  apply (tailcall_satisfies_all prog _ _) with (a0 := {hex(g)}) (a1 := {hex(int(re.search(r"Addr (0x[0-9a-f]+)", [h for h in hyps if h.startswith("ENTRY")][0]).group(1),16))})
    (P := fun s => {P}) (s := s).
  - intros [[aa|ii] s1] t1 t2; reflexivity.
  - intros [[aa|ii] s1] t1 t2; reflexivity.
  - reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - intro s1. apply PW. reflexivity.
  - intros s1 s2 E HP. repeat match goal with H: _ /\\ _ |- _ => destruct H end.
    repeat match goal with |- _ /\\ _ => split end; try (rewrite <- !E; assumption); try assumption.
    all: try (intros vv ww CV; rewrite <- E; eauto).
  - intros s1 t1 xs1 START HP. repeat match goal with H: _ /\\ _ |- _ => destruct H end.
    eapply {callee}_partial_correctness; eassumption.
  - exact ENTRY.
  - repeat match goal with |- _ /\\ _ => split end; assumption.
Qed.
"""
    open(f"{outdir}/{w}_proof.v", "w").write(hdr + body.replace("xs" + PR, "xs" + PR))
outdir = sys.argv[1]
rows = [l.split() for l in open(sys.argv[2])]
first = {}
for w, a, c in rows:
    a = int(a, 16)
    if a in first:
        gen(outdir, w, a, c, alias_of=first[a])
    else:
        first[a] = w; gen(outdir, w, a, c)
    print(w)
