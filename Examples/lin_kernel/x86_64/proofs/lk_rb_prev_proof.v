(* rb_prev -- Find the in-order predecessor of an rbtree node: rb_next with left and right exchanged
   (Linux 6.18.67, lib/rbtree.c, x86_64)

   SEMANTICS
   ---------
   Find the in-order predecessor of an rbtree node: rb_next with left and right exchanged.

   SPECIFICATION (see ../POSTCONDITIONS.md, "rb_prev")
   ---------------------------------------------
   rb_prev_post: rb_pc node = node and RAX = 0; or rb_pc node <> node and either rb_left
   node <> 0 and rightmost m (rb_left node) RAX, or rb_left node = 0 and up_left m node RAX.
   Partial correctness.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol rb_prev at 0xffffffff81ec36f0 (66 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_rb_prev_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = node, RSP = rsp, memory m. No preconditions. Output: rb_prev_post and RSP =
   rsp at the RETs 0xffffffff81ec3710 and ...372c. Memory and callee-saved registers are
   unchanged.
   Proof:
     invariants at the descent loop 0xffffffff81ec3701 and the climb 0xffffffff81ec371d, as
     for rb_next.
   rb_prev_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_rb_prev_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_rbtree lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem rb_prev_nwc: forall s2 s1, lk_rb_prev_amd64 s1 = lk_rb_prev_amd64 s2.
Proof. reflexivity. Qed.

Theorem rb_prev_welltyped: welltyped_prog x64typctx lk_rb_prev_amd64.
Proof. exact welltyped. Qed.

Theorem rb_prev_preserves_memory:
  forall_endstates lk_rb_prev_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem rb_prev_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_rb_prev_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition rb_prev_post (m:memory) node rax :=
  rb_pc m node = node /\ rax = 0 \/
  rb_pc m node <> node /\ (rb_left m node <> 0 /\ rightmost m (rb_left m node) rax \/ rb_left m node = 0 /\ up_left m node rax).

Definition rb_prev_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec3710 | 0xffffffff81ec372c => true
  | _ => false
  end | _ => false end.

Definition rb_prev_invs (m node rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81ec36f0 => Some (s V_MEM64 = m /\ s R_RDI = node /\ s R_RSP = rsp)
  | 0xffffffff81ec3701 => Some (s V_MEM64 = m /\ s R_RSP = rsp /\ rb_pc m node <> node /\ rb_left m node <> 0 /\ s R_RAX <> 0 /\
       forall r, rightmost m (s R_RAX) r -> rightmost m (rb_left m node) r)
  | 0xffffffff81ec371d => Some (s V_MEM64 = m /\ s R_RSP = rsp /\ rb_pc m node <> node /\ rb_left m node = 0 /\
       s R_RDX = m Ⓠ[s R_RDI] /\ forall r, up_left m (s R_RDI) r -> up_left m node r)
  | 0xffffffff81ec3710 | 0xffffffff81ec372c => Some (rb_prev_post m node (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem rb_prev_correct_lift:
  forall s t s' x' m node rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec36f0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (Nd: s R_RDI = node) (RSP: s R_RSP = rsp),
  satisfies_all lk_rb_prev_amd64 (rb_prev_invs m node rsp) rb_prev_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [Nd RSP]].
    repeat x64_step; scan_subst; scan_bc; unfold rb_prev_post, rb_pc, rb_right, rb_left, rb_parent in *.
      split;[|reflexivity]. left. split. symmetry; assumption. reflexivity.
      scan_refl. split. intro E; apply BC; symmetry; assumption. split. assumption. auto.
      scan_refl. split. intro E; apply BC; symmetry; assumption. split. assumption. split. assumption. auto. }
  { destruct PRE as [MEM [RSP [E [DN [AXNZ UP]]]]].
    repeat x64_step; scan_subst; scan_bc; unfold rb_prev_post, rb_pc, rb_right, rb_left, rb_parent in *.
      split;[|reflexivity]. right. split. assumption. left. split. assumption. apply UP. apply rm_stop. assumption.
      scan_refl. repeat split; try assumption. intros r D. apply UP. apply rm_step; assumption. }
  { destruct PRE as [MEM [RSP [E [DN [DX UP]]]]].
    repeat x64_step; scan_subst; scan_bc; unfold rb_prev_post, rb_pc, rb_right, rb_left, rb_parent in *.
      split;[|reflexivity]. right. split. assumption. right. split. assumption. apply UP. apply ul_stop. left. assumption.
      scan_refl. repeat split; try assumption. intros r D. apply UP. apply ul_step. assumption. symmetry; assumption. assumption.
      split;[|reflexivity]. right. split. assumption. right. split. assumption. apply UP. apply ul_stop. right. intro X; apply BC0; symmetry; assumption. }
Qed.

Theorem rb_prev_correct:
  forall prog (SUB: lk_rb_prev_amd64 ⊆2 prog)
         s t s' x' m node rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec36f0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (Nd: s R_RDI = node) (RSP: s R_RSP = rsp),
  satisfies_all prog (rb_prev_invs m node rsp) rb_prev_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_rb_prev_amd64 rb_prev_invs rb_prev_correct_lift. Qed.
