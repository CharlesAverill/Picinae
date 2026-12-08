(* ffsl -- find first bit set in a long

   SEMANTICS
   ---------
   ffsl returns the 1-based position of the least significant set bit of its
   64-bit argument, or 0 if no bit is set.  In this libc, ffsll is the same
   function (same address), so this proof covers it too.  glibc uses BSF, which finds the
   0-based index of the lowest set bit.  When the argument is 0 it substitutes
   0xffffffff (CMOVZ), and then it adds 1 to EAX.

   Ghidra models BSF as a p-code loop inside the instruction.  pcode2coq lifts
   that loop to a bounded Picinae Rep (see find_scan_loop in pcode2coq_lib.py),
   which this proof analyzes with rep_move_iter and bsf_iter from
   amd64_common.v.  For a zero source, Ghidra's BSF writes 0 to the
   destination, whereas the hardware leaves it undefined.  CMOVZ overwrites
   the destination in that case, so the result does not depend on this
   difference.

   SPECIFICATION (man 3 ffs, Linux man-pages, Ubuntu 22.04)
   -------------------------------------------------------------

     SYNOPSIS
            #include <strings.h>
            int ffsl(long i);
         int ffsll(long long i);

     DESCRIPTION
            The ffs() function returns the position of the  first  (least  signifi-
            cant)  bit  set in the word i.  The least significant bit is position 1
            and the most significant position is, for example, 32 or 64.  The func-
         tions  ffsll()  and  ffsl()  do the same but take arguments of possibly
         different size.

     RETURN VALUE
            These functions return the position of the first bit set, or  0  if  no
            bits are set in i.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_ffsl_proof.v (the glibc 2.35 proof of ffsl_amd64)
   by repair/port_proof.py.  Unchanged instructions: 2 of 6.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x1b8720, 20 -> 0x1b8736
   Not mapped automatically (changed code): 9
   Hand changes: 2.44 computes ffsl as BSF RDI,RDI; MOV RAX,-1; CMOVZ RDI,RAX;
   LEA EAX,[RDI+1] (2.35: MOV EDX,-1; BSF RAX,RDI; CMOVZ RAX,RDX; ADD EAX,1).
   The invariant at the BSF (2.35: offset 9) moved to 0x1b8724 and lost its
   conjunct s R_RDX = 4294967295 (the -1 is now loaded after the BSF and
   stepped); its proof case destructs [X RSP] instead of [X [RSP RDX]], and the
   two `simpl (9 + 4)` became `simpl (0x1b8724 + 4)`.  Everything else,
   including the BSF loop argument, is unchanged and goes through as is.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol ffsl at Ghidra address 0x1b8720 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see ffsl_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI holds i.  Let x = i as an unsigned 64-bit value.
   Output:  On return:
              if x = 0:  RAX = 0;
              if x <> 0: RAX = p with 1 <= p <= 64, bit p-1 of x is set, and
                         bits 0 .. p-2 of x are clear.
            RAX < 2^32, so EAX is the int result and the upper half is zero.
   Frame:   RSP is unchanged at the RET, so control returns to the caller's
            return address.  Memory is not modified.  No callee-saved register
            (RBX, RBP, R12-R15) is modified.
 *)

Require Import Picinae_amd64.
Require Import ffsl_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import amd64_common.
Open Scope N.

Theorem ffsl_nwc: forall s2 s1, ffsl_amd64 s1 = ffsl_amd64 s2.
Proof. reflexivity. Qed.

Theorem ffsl_welltyped: welltyped_prog x64typctx ffsl_amd64.
Proof. Picinae_typecheck. Qed.

Theorem ffsl_preserves_memory:
  forall_endstates ffsl_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem ffsl_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates ffsl_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* The RET is at 0x1b8736; BSF is at 0x1b8724. *)
Definition ffsl_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x1b8736 => true
  | _ => false
  end | _ => false end.

Definition ffsl_spec (x r:N) :=
  (x = 0 -> r = 0) /\
  (x <> 0 -> 1 <= r <= 64 /\ N.testbit x (r - 1) = true /\
             forall j, j < r - 1 -> N.testbit x j = false).

Definition postcondition (x rsp:N) (s:store) :=
  ffsl_spec x (s R_RAX) /\ s R_RSP = rsp.

Definition ffsl_invs (x rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x1b8720 => Some (s R_RDI = x /\ s R_RSP = rsp)
  | 0x1b8724 => Some (s R_RDI = x /\ s R_RSP = rsp)
  | 0x1b8736 => Some (postcondition x rsp s)
  | _ => None
  end | _ => None end.

(* One BSF loop iteration, as an eval_exp obligation for rep_move_iter. *)
Ltac bsf_ev X F :=
  let t' := fresh "t" in intro t'; eapply eval_exp_eq;
  [ eval_exp_build | idtac ];
  subst F; cbv beta;
  rewrite !update_updated, !update_frame by discriminate; simpl;
  change (N.pos (2^64)) with (2^64); change (N.pos (2^1)) with (2^1);
  try rewrite X; rewrite shiftr_land1;
  destruct (N.testbit _ t'); reflexivity.

Theorem ffsl_correct:
  forall s t s' x' x rsp
         (ENTRY: startof t (x',s') = (Addr 0x1b8720,s))
         (MDL: models x64typctx s)
         (X: s R_RDI = x) (RSP: s R_RSP = rsp),
  satisfies_all ffsl_amd64 (ffsl_invs x rsp) ffsl_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply ffsl_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.

  - destruct PRE as [X RSP]. repeat x64_step. repeat split; assumption.

  - destruct PRE as [X RSP].
    assert (XL: x < 2^64) by (rewrite <- X; apply (MDL1 R_RDI 64), eq_refl).
    set (F := fun t => if N.testbit x t then t else (t+1) mod 2^64).
    eapply NIStep; [reflexivity|reflexivity|].
    intros c s x0 XS.
    step_stmt XS. destruct XS as [XS _].
    try rewrite X in XS.
    destruct (N.eqb_spec x 0) as [X0|X0].
    + (* x = 0: no loop *)
      subst x. simpl in XS. step_stmt XS. destruct XS as [[RT ->] _].
      rewrite RT. simpl (0x1b8724 + 4). rewrite exitof_none.
      repeat x64_step.
        split; [|assumption]. split; intro H. reflexivity. contradiction.
        exfalso. simpl in BC. discriminate.
    + (* x <> 0: the scan loop *)
      try rewrite (proj2 (N.eqb_neq _ _) X0) in XS. simpl in XS.
      apply exec_seq_none in XS.
      2: { intros c1 s0 x1 XR. eapply (rep_move_iter _ _ _ _ _ _ _ F) in XR.
           exact (proj1 XR). reflexivity. simpl; tauto. bsf_ev X F. }
      destruct XS as [c2 [s2 [XR XS]]].
      eapply (rep_move_iter _ _ _ _ _ _ _ F) in XR; [| reflexivity | simpl; tauto | bsf_ev X F].
      destruct XR as [_ [-> ->]].
      rewrite !update_frame, update_updated in XS by discriminate.
      destruct (bsf_iter 64 x ltac:(reflexivity) XL X0) as [KL [KB KJ]].
      fold F in KL, KB, KJ.
      change (N.succ 64) with 65 in KL, KB, KJ.
      remember (N.iter 65 F 0) as k eqn:K. clear K.
      step_stmt XS. destruct XS as [[RT ->] _].
      rewrite RT. simpl (0x1b8724 + 4). rewrite exitof_none.
      repeat x64_step.
        exfalso. simpl in BC. discriminate.
        split; [|assumption]. split; intro H. contradiction.
        replace (1 + k - 1) with k by lia. split; [lia|]. split; assumption.
Qed.
