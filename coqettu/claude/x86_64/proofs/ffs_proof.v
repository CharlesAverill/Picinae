(* ffs, ffsl, ffsll -- find first bit set (musl x86_64, C)

   SEMANTICS
   ---------
   musl src/misc/ffs.c, ffsl.c, ffsll.c:

       int ffs(int i)          { return i ? a_ctz_l(i)+1 : 0; }
       int ffsl(long i)        { return i ? a_ctz_l(i)+1 : 0; }
       int ffsll(long long i)  { return i ? a_ctz_64(i)+1 : 0; }

   with a_ctz_64 compiled to BSF.  ffs sign-extends its argument to 64 bits
   first, which does not change the lowest set bit of a nonzero int.  Ghidra
   expresses BSF as a p-code search loop; the private lifter overlay emits it
   as Rep 64, and lib/x64_bsf.v proves by induction that the loop leaves the
   index of the lowest set bit.

   SPECIFICATION (man 3 ffs, Linux man-pages 6.9.1)
   ------------------------------------------------
     The ffs() function returns the position of the first (least
     significant) bit set in the word i.  The least significant bit is
     position 1 and the most significant position is, for example, 32 or 64.
     The functions ffsll() and ffsl() do the same but take arguments of
     possibly different size.
     RETURN VALUE: These functions return the position of the first bit set,
     or 0 if no bits are set in i.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            ffs at 0x55c7c, ffsl at 0x55c8b, ffsll at 0x55c9a (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py (BSF loop as Rep 64; see the
            overlay's header for what it adds to the trusted base).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = x (ffs: the int is its low 32 bits).  No precondition.
   Output:  At the RET: RAX = ffs_val v, i.e. 0 if v = 0 and otherwise j+1
            where j is the index of v's lowest set bit (lowbit), with
            v = x mod 2^32 (ffs) or x (ffsl, ffsll); memory, RSP and RBX, RBP,
            R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.ffs_amd64 CoqEtTu.programs.ffsl_amd64 CoqEtTu.programs.ffsll_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_bsf.
Open Scope N.

Definition ffs_val (v r:N) := (v = 0 /\ r = 0) \/ (exists j, lowbit v j /\ r = j + 1).

Definition ffs_exit (r:N) (t:trace) := match t with (Addr a,_)::_ => a =? r | _ => false end.

(* e entry; b the BSF instruction, reached with source register R holding a nonzero value whose
   low w bits are v; r the RET *)
Definition ffs_invs (e b r:N) (R:var) (w:N) (s0:store) (m x:N) (t:trace) :=
  match t with (Addr a,s)::_ =>
    if a =? e then Some (s V_MEM64 = m /\ s R_RDI = x /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else if a =? b then Some (s V_MEM64 = m /\ s R <> 0 /\ (forall i, i < w -> N.testbit (s R) i = N.testbit x i) /\
                         x mod 2^w <> 0 /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s /\ s R_RAX < 2^64)
    else if a =? r then Some (ffs_val (x mod 2^w) (s R_RAX) /\ s V_MEM64 = m /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else None
  | _ => None end.

Lemma lowbit_low: forall v x w j, v <> 0 -> x mod 2^w <> 0 -> (forall i, i < w -> N.testbit v i = N.testbit x i) ->
  lowbit v j -> lowbit (x mod 2^w) j /\ j < w.
Proof.
  intros v x w j VN XN AG [T Z].
  assert (JW: j < w).
  { destruct (N.lt_ge_cases j w) as [H|H]. exact H. exfalso. apply XN. apply N.bits_inj. intro i. rewrite N.bits_0.
    destruct (N.lt_ge_cases i w) as [I|I].
    rewrite N.mod_pow2_bits_low, <- AG by exact I. apply Z. lia.
    apply N.mod_pow2_bits_high, I. }
  split; [|exact JW]. split.
  - rewrite N.mod_pow2_bits_low, <- AG by exact JW. exact T.
  - intros i I. rewrite N.mod_pow2_bits_low, <- AG by lia. apply Z, I.
Qed.

Ltac ffs_start wt :=
  intros prog s0 t s' x' m x P ENTRY MDL MEM X;
  eapply satisfies_all_pmono; [exact P| |];
  [ intros a s1 t1 EXIT NOCODE; unfold ffs_invs, ffs_exit in *;
    repeat match goal with |- context [a =? ?e] => destruct (N.eqb_spec a e) as [->|_] end;
    first [discriminate NOCODE | discriminate EXIT | reflexivity] | ];
  intros [x1 s1] t1 START; rewrite ENTRY in START;
  apply prove_invs;
  [ cbn [ostartof]; rewrite START; x64_step; conj_tac; apply callee_saved_eq_refl
  | intros tt1 aa1 ss1 tt2 UT SPL PRE;
    erewrite startof_prefix in START; try eassumption;
    eapply models_at_invariant; try eassumption; [exact wt|]; intro MDL1;
    assert (XB: x < 2^64) by (rewrite <- X; apply (MDL R_RDI 64); reflexivity);
    clear P ENTRY MEM X START UT SPL; destruct_inv 64 PRE ].

Theorem ffsl_correct:
  forall prog s t s' x' m x (P: prog_subset ffsl_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x155c8b, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x),
  satisfies_all prog (ffs_invs 0x155c8b 0x155c92 0x155c99 R_RDI 64 s m x) (ffs_exit 0x155c99) ((x',s')::t).
Proof.
  ffs_start ffsl_amd64.welltyped.
  - destruct PRE as (MEM & X & RSP & CS). repeat x64_step.
    + apply N.eqb_eq in BC. split. left. split. exact BC. reflexivity. conj_tac; assumption.
    + apply N.eqb_neq in BC. conj_tac; first [assumption | reflexivity].
  - destruct PRE as (MEM & NZ & AG & XN & RSP & CS & AB).
    eapply NIStep; [reflexivity|reflexivity|]. intros c s2 y XS.
    ISA_step_and_simplify XS.
    destruct (ss1 R_RDI =? 0) eqn:BC; [apply N.eqb_eq in BC; contradiction|].
    assert (RB: ss1 R_RDI < 2^64) by (apply (MDL1 R_RDI 64); reflexivity).
    apply (bsf_insn R_RDI) in XS; [|reflexivity | exact NZ | exact RB].
    destruct XS as (j & LB & -> & RT). rewrite RT, exitof_none. cbn [N.add Pos.add Pos.succ].
    destruct (lowbit_low _ x 64 j NZ XN AG LB) as [LX JW].
    try generalize_trace.
    repeat x64_step.
    rewrite N.mod_small in LX by exact XB.
    split. right. exists j. split. exact LX. apply N.add_comm. conj_tac; assumption.
Qed.

Theorem ffsll_correct:
  forall prog s t s' x' m x (P: prog_subset ffsll_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x155c9a, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x),
  satisfies_all prog (ffs_invs 0x155c9a 0x155ca1 0x155ca8 R_RDI 64 s m x) (ffs_exit 0x155ca8) ((x',s')::t).
Proof.
  ffs_start ffsll_amd64.welltyped.
  - destruct PRE as (MEM & X & RSP & CS). repeat x64_step.
    + apply N.eqb_eq in BC. split. left. split. exact BC. reflexivity. conj_tac; assumption.
    + apply N.eqb_neq in BC. conj_tac; first [assumption | reflexivity].
  - destruct PRE as (MEM & NZ & AG & XN & RSP & CS & AB).
    eapply NIStep; [reflexivity|reflexivity|]. intros c s2 y XS.
    ISA_step_and_simplify XS.
    destruct (ss1 R_RDI =? 0) eqn:BC; [apply N.eqb_eq in BC; contradiction|].
    assert (RB: ss1 R_RDI < 2^64) by (apply (MDL1 R_RDI 64); reflexivity).
    apply (bsf_insn R_RDI) in XS; [|reflexivity | exact NZ | exact RB].
    destruct XS as (j & LB & -> & RT). rewrite RT, exitof_none. cbn [N.add Pos.add Pos.succ].
    destruct (lowbit_low _ x 64 j NZ XN AG LB) as [LX JW].
    try generalize_trace.
    repeat x64_step.
    rewrite N.mod_small in LX by exact XB.
    split. right. exists j. split. exact LX. apply N.add_comm. conj_tac; assumption.
Qed.

Theorem ffs_correct:
  forall prog s t s' x' m x (P: prog_subset ffs_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x155c7c, s)) (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (X: s R_RDI = x),
  satisfies_all prog (ffs_invs 0x155c7c 0x155c83 0x155c8a R_RAX 32 s m x) (ffs_exit 0x155c8a) ((x',s')::t).
Proof.
  ffs_start ffs_amd64.welltyped.
  - destruct PRE as (MEM & X & RSP & CS). repeat x64_step.
    all: rewrite N.shiftr_0_r in *.
    all: assert (SL: scast 32 64 (x mod 2^32) mod 2^32 = x mod 2^32)
           by (rewrite (scast_low 32 64) by lia; apply N.mod_mod; discriminate).
    all: rewrite SL in BC.
    + apply N.eqb_eq in BC. split. left. split. exact BC. rewrite BC. reflexivity. conj_tac; assumption.
    + apply N.eqb_neq in BC. split. assumption.
      split. intro E. rewrite E in SL. apply BC. rewrite <- SL. reflexivity.
      split. intros i I. rewrite <- (N.mod_pow2_bits_low _ 32 i I), SL. apply N.mod_pow2_bits_low, I.
      split. exact BC. split. assumption. split. conj_tac. apply ofZ_bound.
  - destruct PRE as (MEM & NZ & AG & XN & RSP & CS & AB).
    eapply NIStep; [reflexivity|reflexivity|]. intros c s2 y XS.
    ISA_step_and_simplify XS.
    destruct (ss1 R_RAX =? 0) eqn:BC; [apply N.eqb_eq in BC; contradiction|].
    assert (RB: ss1 R_RAX < 2^64) by (apply (MDL1 R_RAX 64); reflexivity).
    apply (bsf_insn R_RAX) in XS; [|reflexivity | exact NZ | exact RB].
    destruct XS as (j & LB & -> & RT). rewrite RT, exitof_none. cbn [N.add Pos.add Pos.succ].
    destruct (lowbit_low _ x 32 j NZ XN AG LB) as [LX JW].
    try generalize_trace.
    repeat x64_step.
    split. right. exists j. split. exact LX. apply N.add_comm. conj_tac; assumption.
Qed.
