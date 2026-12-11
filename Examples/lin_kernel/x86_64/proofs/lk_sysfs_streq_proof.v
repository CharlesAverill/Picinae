(* sysfs_streq -- Compare two strings, treating a single trailing newline as the end
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Compare two strings, treating a single trailing newline as the end. sysfs_streq(s1, s2)
   returns true when the strings are equal, or equal except that one has a trailing newline
   the other lacks.

   SPECIFICATION (see ../POSTCONDITIONS.md, "sysfs_streq")
   -------------------------------------------------
   sysfs_streq_post: there is an i such that bytes 0..i-1 of s1 and s2 are equal and
   nonzero, s1[i] is NUL or differs from s2[i], and AL = streq_at m s1 s2 i: 1 if s1[i] =
   s2[i] (both NUL); 1 if s1[i] = 0, s2[i] = newline and s2[i+1] = 0; 1 if s1[i] = newline,
   s1[i+1] = 0 and s2[i] = 0; else 0. Only AL is specified (bool). Addresses mod 2^64;
   partial correctness.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol sysfs_streq at 0xffffffff816257a0 (64 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_sysfs_streq_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s1, RSI = s2, RSP = rsp, memory m. No preconditions. Output:
   sysfs_streq_post and RSP = rsp at the five RETs. Memory and callee-saved registers are
   unchanged.
   Proof:
     invariant at the loop 0xffffffff816257ae: RDI = s1 + k, RSI = s2 + k, same_upto m s1 s2
     k.
   sysfs_streq_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_sysfs_streq_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem sysfs_streq_nwc: forall s2 s1, lk_sysfs_streq_amd64 s1 = lk_sysfs_streq_amd64 s2.
Proof. reflexivity. Qed.

Theorem sysfs_streq_welltyped: welltyped_prog x64typctx lk_sysfs_streq_amd64.
Proof. exact welltyped. Qed.

Theorem sysfs_streq_preserves_memory:
  forall_endstates lk_sysfs_streq_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem sysfs_streq_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_sysfs_streq_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition same_upto (m:memory) s1 s2 k := forall j, j < k -> m Ⓑ[s1 + j] = m Ⓑ[s2 + j] /\ m Ⓑ[s1 + j] <> 0.

(* the verdict at the first index i where s1 ends or the strings differ *)
Definition streq_at (m:memory) s1 s2 i : N :=
  let a := m Ⓑ[s1 + i] in let b := m Ⓑ[s2 + i] in
  if a =? b then 1
  else if (a =? 0) && (b =? 10) && (m Ⓑ[s2 + (i+1)] =? 0) then 1
  else if (a =? 10) && (m Ⓑ[s1 + (i+1)] =? 0) && (b =? 0) then 1
  else 0.

Definition sysfs_streq_post (m:memory) s1 s2 rax :=
  exists i, same_upto m s1 s2 i /\ (m Ⓑ[s1 + i] = 0 \/ m Ⓑ[s1 + i] <> m Ⓑ[s2 + i]) /\
            rax mod 2^8 = streq_at m s1 s2 i.

Definition sysfs_streq_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816257c8 | 0xffffffff816257d3 | 0xffffffff816257db | 0xffffffff816257dc | 0xffffffff816257df => true
  | _ => false
  end | _ => false end.

Definition sysfs_streq_invs (m s1 s2 rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff816257a0 => Some (s V_MEM64 = m /\ s R_RDI = s1 /\ s R_RSI = s2 /\ s R_RSP = rsp)
  | 0xffffffff816257ae => Some (s V_MEM64 = m /\ s R_RSP = rsp /\
                            exists k, s R_RDI = s1 ⊕ k /\ s R_RSI = s2 ⊕ k /\ same_upto m s1 s2 k)
  | 0xffffffff816257c8 | 0xffffffff816257d3 | 0xffffffff816257db | 0xffffffff816257dc | 0xffffffff816257df =>
       Some (sysfs_streq_post m s1 s2 (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma su_ext: forall m s1 s2 k, same_upto m s1 s2 k -> m Ⓑ[s1 + k] = m Ⓑ[s2 + k] -> m Ⓑ[s1 + k] <> 0 ->
  same_upto m s1 s2 (k+1).
Proof.
  intros m s1 s2 k SU E NZ j J. destruct (N.lt_ge_cases j k). apply SU; assumption.
  replace j with k by lia. split; assumption.
Qed.

Ltac eqbs := repeat match goal with
  | H: ?x <> ?y |- context[?x =? ?y] => rewrite (proj2 (N.eqb_neq x y) H)
  | H: ?y <> ?x |- context[?x =? ?y] => rewrite (proj2 (N.eqb_neq x y) (not_eq_sym H))
  | H: ?x = ?y |- context[?x =? ?y] => rewrite (proj2 (N.eqb_eq x y) H)
  | H: ?y = ?x |- context[?x =? ?y] => rewrite (proj2 (N.eqb_eq x y) (eq_sym H))
  end.

Theorem sysfs_streq_correct_lift:
  forall s t s' x' m s1 s2 rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff816257a0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (S1: s R_RDI = s1) (S2: s R_RSI = s2) (RSP: s R_RSP = rsp),
  satisfies_all lk_sysfs_streq_amd64 (sysfs_streq_invs m s1 s2 rsp) sysfs_streq_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [S1 [S2 RSP]]].
    assert (B1: s1 < 2^64) by (rewrite <- S1; apply MDL1 with (v:=R_RDI); reflexivity).
    assert (B2: s2 < 2^64) by (rewrite <- S2; apply MDL1 with (v:=R_RSI); reflexivity).
    repeat x64_step; scan_subst; scan_bc.
    scan_refl. exists 0. split. rewrite N.add_0_r, N.mod_small; [reflexivity|assumption].
    split. rewrite N.add_0_r, N.mod_small; [reflexivity|assumption]. intros j J; lia. }
  { destruct PRE as [MEM [RSP [k [D1 [D2 SU]]]]].
    repeat x64_step; scan_subst; scan_bc; rewrite <- ?scan_byte_plus in *.
      split; [|reflexivity]. exists k. split. assumption. split. left; assumption.
        unfold streq_at. rewrite BC, BC0. reflexivity.
      split; [|reflexivity]. exists k. split. assumption. split. left; assumption.
        unfold streq_at. rewrite BC, BC1. destruct (m Ⓑ[s2 + (k+1)] =? 0); reflexivity.
      split; [|reflexivity]. exists k. split. assumption. split. left; assumption.
        unfold streq_at. rewrite BC. eqbs. reflexivity.
      scan_refl. exists (k+1). split. apply scan_addr1. split. apply scan_addr1. apply su_ext. assumption. symmetry; assumption. assumption.
      split; [|reflexivity]. exists k. split. assumption. split. right. intro E; apply BC0; symmetry; assumption.
        rewrite BC1 in *. unfold streq_at. rewrite BC1. eqbs.
        destruct (N.eqb_spec (m Ⓑ[s2 + k] .| m Ⓑ[s1 + (k+1)]) 0) as [E|E].
          apply N.lor_eq_0_iff in E. destruct E as [E1 E2]. rewrite E1, E2. reflexivity.
          destruct (N.eqb_spec (m Ⓑ[s1 + (k+1)]) 0) as [E1|], (N.eqb_spec (m Ⓑ[s2 + k]) 0) as [E2|]; try reflexivity.
          exfalso. apply E. rewrite E1, E2. reflexivity.
      split; [|reflexivity]. exists k. split. assumption. split. right. intro E; apply BC0; symmetry; assumption.
        unfold streq_at. eqbs. reflexivity. }
Qed.

Theorem sysfs_streq_correct:
  forall prog (SUB: lk_sysfs_streq_amd64 ⊆2 prog)
         s t s' x' m s1 s2 rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff816257a0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (S1: s R_RDI = s1) (S2: s R_RSI = s2) (RSP: s R_RSP = rsp),
  satisfies_all prog (sysfs_streq_invs m s1 s2 rsp) sysfs_streq_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_sysfs_streq_amd64 sysfs_streq_invs sysfs_streq_correct_lift. Qed.
