(* iter_div_u64_rem -- Divide a u64 by a u32 by repeated subtraction
   (Linux 6.18.67, lib/math/div64.c, x86_64)

   SEMANTICS
   ---------
   Divide a u64 by a u32 by repeated subtraction. iter_div_u64_rem(dividend, divisor,
   remainder) stores dividend % divisor at *remainder and returns the quotient as u32.

   SPECIFICATION (see ../POSTCONDITIONS.md, "iter_div_u64_rem")
   ------------------------------------------------------
   At the RET: memory = m with the 8-byte word at r set to a mod d, and RAX = (a / d) mod
   2^32 (the u32 return), where a = dividend and d = divisor mod 2^32. With d = 0 the loop
   never exits, so the partial-correctness spec holds vacuously; no precondition.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol iter_div_u64_rem at 0xffffffff81627470 (24 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_iter_div_u64_rem_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = a, RSI = d (low 32 bits), RDX = r, RSP = rsp, memory m. Output: as above and
   RSP = rsp at the RET 0xffffffff81627487. Callee-saved registers are unchanged.
   Proof:
     invariant at the loop 0xffffffff81627479: RDI = a - q d with d <= a - q d, RAX = q mod
     2^32.
   iter_div_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_iter_div_u64_rem_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem iter_div_nwc: forall s2 s1, lk_iter_div_u64_rem_amd64 s1 = lk_iter_div_u64_rem_amd64 s2.
Proof. reflexivity. Qed.

Theorem iter_div_welltyped: welltyped_prog x64typctx lk_iter_div_u64_rem_amd64.
Proof. exact welltyped. Qed.

Theorem iter_div_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_iter_div_u64_rem_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition iter_div_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81627487 => true
  | _ => false
  end | _ => false end.

Definition iter_div_invs (m a d r rsp:N) (t:trace) :=
  match t with (Addr x,s)::_ => match x with
  | 0xffffffff81627470 => Some (s V_MEM64 = m /\ s R_RDI = a /\ s R_RSI mod 2^32 = d /\ s R_RDX = r /\ s R_RSP = rsp)
  | 0xffffffff81627479 => Some (s V_MEM64 = m /\ s R_RSI = d /\ s R_RDX = r /\ s R_RSP = rsp /\ a < 2^64 /\
       exists q, q * d <= a /\ d <= a - q * d /\ s R_RDI = a - q * d /\ s R_RAX = q mod 2^32)
  | 0xffffffff81627487 => Some (s V_MEM64 = m [Ⓠ r := a mod d] /\ s R_RAX = (a / d) mod 2^32 /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem iter_div_correct_lift:
  forall s t s' x' m a d r rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627470,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (A: s R_RDI = a) (Dv: s R_RSI mod 2^32 = d) (R: s R_RDX = r) (RSP: s R_RSP = rsp),
  satisfies_all lk_iter_div_u64_rem_amd64 (iter_div_invs m a d r rsp) iter_div_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [A [Dv [R RSP]]]].
    assert (AB: a < 2^64) by (rewrite <- A; apply MDL1 with (v:=R_RDI); reflexivity).
    repeat x64_step; scan_subst; scan_bc; rewrite ?Dv in *.
      rewrite N.mod_small, N.div_small by assumption. split. reflexivity. split; reflexivity.
      scan_refl. exists 0. split. lia. split. lia. split. lia. reflexivity. }
  { destruct PRE as [MEM [Dv [R [RSP [AB [q [QA [QD [DI AX]]]]]]]]].
    repeat x64_step; scan_subst; scan_bc; rewrite msub_sub, N.mod_small in * by lia.
      assert (DV: a / d = q + 1) by (symmetry; apply (N.div_unique _ _ _ (a - q*d - d)); lia).
        assert (MD: a mod d = a - q*d - d) by (symmetry; apply (N.mod_unique _ _ (q+1)); lia).
        rewrite DV, MD, N.add_comm. split. reflexivity. split; reflexivity.
      scan_refl. exists (q+1). split. lia. split. lia. split. lia. rewrite N.add_comm. reflexivity. }
Qed.

Theorem iter_div_correct:
  forall prog (SUB: lk_iter_div_u64_rem_amd64 ⊆2 prog)
         s t s' x' m a d r rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627470,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (A: s R_RDI = a) (Dv: s R_RSI mod 2^32 = d) (R: s R_RDX = r) (RSP: s R_RSP = rsp),
  satisfies_all prog (iter_div_invs m a d r rsp) iter_div_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_iter_div_u64_rem_amd64 iter_div_invs iter_div_correct_lift. Qed.
