(* abs -- absolute value of an int (musl x86_64, C)

   SEMANTICS
   ---------
   musl's abs (src/stdlib/abs.c) is

       int abs(int a) { return a>0 ? a : -a; }

   compiled to MOV EAX,EDI; NEG EAX; CMOVS EAX,EDI; RET.  The shared lifter
   emits the 32-bit NEG as an ill-typed 64-bit assignment; the lift is
   repaired by tools/fix_lift.py (NEG32), which zero-extends the NEG result
   in place -- the instruction's last statement zero-extends it anyway and
   the flag statements in between read only its low 32 bits.

   SPECIFICATION (man 3 abs, Linux man-pages 6.9.1, paraphrased)
   ------------------------------------------------------------
     int abs(int j);
     The abs() function computes the absolute value of the integer argument
     j.  Trying to take the absolute value of the most negative integer is
     not defined (here: it is returned unchanged, two's complement wrap).

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            abs at 0x64e7d (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing, then tools/fix_lift.py (NEG32); see
            programs/abs_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = j (the low 32 bits are the int argument).  No precondition.
   Output:  At the RET (0x164e84): RAX = abs32 j = ofZ 32 |toZ 32 j|, i.e.
            the 32-bit two's complement encoding of |j| (INT_MIN maps to
            itself); RSP and RBX, RBP, R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.abs_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_ctype.
Open Scope N.

Definition abs32 (x:N) := ofZ 32 (Z.abs (toZ 32 x)).

Lemma toZ32_range': forall n, Z.le (-2^31) (toZ 32 n) /\ Z.lt (toZ 32 n) (2^31).
Proof. intro n. apply (canonicalZ_bounds 32). Qed.

Lemma abs32_math:
  forall n, let j := toZ 32 n in
  (slt 32 (msub 32 0 n) 0 = true -> n mod 2^32 = ofZ 32 (Z.abs j)) /\
  (slt 32 (msub 32 0 n) 0 = false -> msub 32 0 n = ofZ 32 (Z.abs j)).
Proof.
  intros n j.
  assert (V: msub 32 0 n = ofZ 32 (- j)) by (rewrite msub_sbop; reflexivity).
  assert (TV: toZ 32 (msub 32 0 n) = canonicalZ 32 (- j)) by (rewrite toZ_msub; reflexivity).
  assert (N: n mod 2^32 = ofZ 32 j) by (symmetry; apply ofZ_toZ_bitcast; reflexivity).
  unfold slt. rewrite TV. change (toZ 32 0) with 0%Z.
  pose proof (toZ32_range' n) as R. fold j in R.
  destruct (Z.lt_trichotomy j 0) as [NEG|[Z0|POS]].
    destruct (Z.eq_dec j (-2^31)) as [MIN|NMIN].
      rewrite MIN. split; intro BC. rewrite N, MIN. reflexivity. discriminate BC.
      rewrite (canonicalZ_id 32) by (unfold signed_range; simpl; lia).
      replace (- j <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia).
      split; intro BC. discriminate BC. rewrite V, Z.abs_neq by lia. reflexivity.
    rewrite Z0. split; intro BC. discriminate BC. rewrite V, Z0. reflexivity.
    rewrite (canonicalZ_id 32) by (unfold signed_range; simpl; lia).
    replace (- j <? 0)%Z with true by (symmetry; apply Z.ltb_lt; lia).
    split; intro BC. rewrite N, Z.abs_eq by lia. reflexivity. discriminate BC.
Qed.

Definition abs_exit (t:trace) :=
  match t with (Addr a,_)::_ => a =? 0x164e84 | _ => false end.

Definition abs_invs (s0:store) (x:N) (t:trace) :=
  match t with (Addr a,s)::_ =>
    if a =? 0x164e7d then Some (s R_RDI = x /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else if a =? 0x164e84 then Some (s R_RAX = abs32 x /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else None
  | _ => None end.

Theorem abs_correct:
  forall prog s t s' x' x
         (SUB: prog_subset abs_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x164e7d, s))
         (MDL: models x64typctx s) (X: s R_RDI = x),
  satisfies_all prog (abs_invs s x) abs_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' x SUB ENTRY MDL X.
  eapply satisfies_all_pmono; [exact SUB| |].
  { intros a s1 t1 EXIT NOCODE; unfold abs_invs, abs_exit in *.
    repeat match goal with |- context [a =? ?e] => destruct (N.eqb_spec a e) as [->|_] end;
    first [discriminate NOCODE | discriminate EXIT | reflexivity]. }
  intros [x1 s1] t1 START; rewrite ENTRY in START.
  apply prove_invs.
  simpl; rewrite START; x64_step; conj_tac; apply callee_saved_eq_refl.
  intros tt1 aa1 ss1 tt2 UT SPL PRE.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption; [exact abs_amd64.welltyped|]; intro MDL1.
  destruct_inv 64 PRE. destruct PRE as [RDI [RSP CS]].
  repeat x64_step.
  all: match goal with BC: slt 32 _ 0 = _ |- _ =>
         rewrite !N.shiftr_0_r, N.mod_mod, msub_mod_r, (N.mod_small (msub 32 0 x)) in BC
           by first [discriminate | apply msub_lt] end.
  all: split; [|conj_tac].
  all: try rewrite (land_high32 (msub 32 0 x)) by apply msub_lt.
  all: rewrite ?N.lor_0_r.
  all: first [ exact (proj1 (abs32_math x) ltac:(assumption)) | exact (proj2 (abs32_math x) ltac:(assumption)) ].
Qed.
