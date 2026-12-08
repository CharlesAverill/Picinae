(* wctype_l -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64: a single tail branch to wctype

   SEMANTICS
   ---------
   musl's src/ctype/wctype.c: wctype_t __wctype_l(const char *s, locale_t l) { return wctype(s); }
   (weak alias wctype_l), compiled as one instruction  b 0x11f054  (wctype).

   SPECIFICATION (man 3 wctype; POSIX.1-2008 wctype_l)
   -----------------------------------------------------
     wctype_l() is wctype() with an explicit locale argument; musl ignores the
     locale.  See wctype_proof.v for the wctype man-page text.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (musl-1.2.6-r6, Alpine aarch64),
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            wctype_l at 0x1f0c4 (ELF vaddr); 0x11f0c4 in Ghidra (image base 0x100000).
   Lifter:  Ghidra 12.0 PUBLIC + pcode2coq_headless.py (../lifter), --globalAddressing --typeCheck;
            see ../lifted/wctype_l_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   as wctype (X0 = name p, SP = sp >= 48, X30, X19, X20, X21, X29, memory mem, table preconditions); X1 = locale (ignored).
   Output:  the wctype postcondition (wctype_proof.v, invariant family invs1), reached at
            wctype's RET.  Partial correctness only.
 *)
From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import strcmp_armv8.
From Grok.lifted Require Import wctype_l_armv8 wctype_armv8.
From Grok.lib Require Import GrokCommon GrokTail.
From Grok.proofs Require Import wctrans_defs wctype_defs wctype_proof.
Import ARM8Notations.
Open Scope N.

Theorem wctype_l_partial_correctness:
  ∀ prog s sp mem raddr p x19 x20 x21 x29 t xs'
    (PW: prog_subset wctype_l_armv8 prog)
    (P1: prog_subset wctype_armv8 prog) (P0: prog_subset strcmp_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x11f0c4, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr)
    (X0: s R_X0 = p) (X19: s R_X19 = x19) (X20: s R_X20 = x20) (X21: s R_X21 = x21) (X29: s R_X29 = x29)
    (SPL: 48 <= sp) (TBZ: mem Ⓑ[TB + 72] = 0) (SPD: TB + 73 <= sp - 48),
  satisfies_all prog (invs1 sp mem raddr p 0 x19 x20 x21 x29) (exits1 sp mem raddr p 0 x19 x20 x21 x29) (xs'::t).
Proof.
  intros.
  apply (tailcall_satisfies_all prog _ _) with (a0 := 0x11f0c4) (a1 := 0x11f054)
    (P := fun s => (models arm8typctx s) /\ (s R_SP = sp) /\ (s V_MEM64 = mem) /\ (s R_X30 = raddr) /\ (s R_X0 = p) /\ (s R_X19 = x19) /\ (s R_X20 = x20) /\ (s R_X21 = x21) /\ (s R_X29 = x29)) (s := s).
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
    eapply wctype_partial_correctness; eassumption.
  - exact ENTRY.
  - repeat match goal with |- _ /\ _ => split end; assumption.
Qed.
