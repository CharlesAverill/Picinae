(* wctrans_l -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64: a single tail branch to wctrans

   SEMANTICS
   ---------
   musl's src/ctype/wctrans.c: wctrans_t __wctrans_l(const char *s, locale_t l) { return wctrans(s); }
   (weak alias wctrans_l), compiled as one instruction  b 0x11f4a4  (wctrans).

   SPECIFICATION (man 3 wctrans; POSIX.1-2008 wctrans_l)
   -----------------------------------------------------
     wctrans_l() is wctrans() with an explicit locale argument; musl ignores the
     locale.  See wctrans_proof.v for the wctrans man-page text.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (musl-1.2.6-r6, Alpine aarch64),
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            wctrans_l at 0x1f510 (ELF vaddr); 0x11f510 in Ghidra (image base 0x100000).
   Lifter:  Ghidra 12.0 PUBLIC + pcode2coq_headless.py (../lifter), --globalAddressing --typeCheck;
            see ../lifted/wctrans_l_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   as wctrans (X0 = name p, SP = sp >= 32, X30, X19, X29, memory mem); X1 = locale (ignored).
   Output:  the wctrans postcondition (wctrans_proof.v, invariant family invs1), reached at
            wctrans's RET.  Partial correctness only.
 *)
From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import strcmp_armv8.
From Grok.lifted Require Import wctrans_l_armv8 wctrans_armv8.
From Grok.lib Require Import GrokCommon GrokTail.
From Grok.proofs Require Import wctrans_defs wctrans_proof.
Import ARM8Notations.
Open Scope N.

Theorem wctrans_l_partial_correctness:
  ∀ prog s sp mem raddr p x19 x29 t xs'
    (PW: prog_subset wctrans_l_armv8 prog)
    (P1: prog_subset wctrans_armv8 prog) (P0: prog_subset strcmp_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x11f510, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr)
    (X0: s R_X0 = p) (X19: s R_X19 = x19) (X29: s R_X29 = x29) (SPL: 32 <= sp),
  satisfies_all prog (invs1 sp mem raddr p 0 x19 x29) (exits1 sp mem raddr p 0 x19 x29) (xs'::t).
Proof.
  intros.
  apply (tailcall_satisfies_all prog _ _) with (a0 := 0x11f510) (a1 := 0x11f4a4)
    (P := fun s => (models arm8typctx s) /\ (s R_SP = sp) /\ (s V_MEM64 = mem) /\ (s R_X30 = raddr) /\ (s R_X0 = p) /\ (s R_X19 = x19) /\ (s R_X29 = x29)) (s := s).
  - intros [[aa|ii] s1] t1 t2; reflexivity.
  - intros [[aa|ii] s1] t1 t2; reflexivity.
  - reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - intro s1. apply PW. reflexivity.
  - intros s1 s2 E HP. repeat match goal with H: _ /\ _ |- _ => destruct H end.
    repeat match goal with |- _ /\ _ => split end; try (rewrite <- !E; assumption); try assumption.
    all: try (intros vv ww CV; rewrite <- E; eauto).
  - intros s1 t1 xs1 START HP. repeat match goal with H: _ /\ _ |- _ => destruct H end.
    eapply wctrans_partial_correctness; eassumption.
  - exact ENTRY.
  - repeat match goal with |- _ /\ _ => split end; assumption.
Qed.
