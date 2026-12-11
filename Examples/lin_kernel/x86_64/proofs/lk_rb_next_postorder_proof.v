(* rb_next_postorder -- Find the next node in postorder
   (Linux 6.18.67, lib/rbtree.c, x86_64)

   SEMANTICS
   ---------
   Find the next node in postorder. rb_next_postorder(node) returns NULL for NULL;
   otherwise, with parent = rb_parent(node), if node is parent's left child and parent has a
   right child it returns rb_left_deepest_node(parent->rb_right), else parent.

   SPECIFICATION (see ../POSTCONDITIONS.md, "rb_next_postorder")
   -------------------------------------------------------
   rb_next_postorder_post: node = 0 and RAX = 0; or node <> 0 and, with p = rb_parent m node
   (the parent word with its low 2 bits cleared): p = 0 and RAX = 0; or p <> 0, rb_left p <>
   node, RAX = p; or rb_left p = node, rb_right p = 0, RAX = p; or rb_left p = node,
   rb_right p <> 0 and deepest m (rb_right p) RAX. Partial correctness.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol rb_next_postorder at 0xffffffff81ec3350 (53 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_rb_next_postorder_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = node, RSP = rsp, memory m. No preconditions. Output: rb_next_postorder_post
   and RSP = rsp at the RET 0xffffffff81ec336d. Memory and callee-saved registers are
   unchanged.
   Proof:
     invariant at the descent loop 0xffffffff81ec3377: RAX = n <> 0, and every r with
     deepest m n r has deepest m (rb_right p) r.
   rbnp_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_rb_next_postorder_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_rbtree lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem rbnp_nwc: forall s2 s1, lk_rb_next_postorder_amd64 s1 = lk_rb_next_postorder_amd64 s2.
Proof. reflexivity. Qed.

Theorem rbnp_welltyped: welltyped_prog x64typctx lk_rb_next_postorder_amd64.
Proof. exact welltyped. Qed.

Theorem rbnp_preserves_memory:
  forall_endstates lk_rb_next_postorder_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem rbnp_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_rb_next_postorder_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition rb_next_postorder_post (m:memory) node rax :=
  node = 0 /\ rax = 0 \/
  node <> 0 /\ (let p := rb_parent m node in
    p = 0 /\ rax = 0 \/
    p <> 0 /\ rb_left m p <> node /\ rax = p \/
    p <> 0 /\ rb_left m p = node /\ rb_right m p = 0 /\ rax = p \/
    p <> 0 /\ rb_left m p = node /\ rb_right m p <> 0 /\ deepest m (rb_right m p) rax).

Definition rbnp_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec336d => true
  | _ => false
  end | _ => false end.

Definition rbnp_invs (m node rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81ec3350 => Some (s V_MEM64 = m /\ s R_RDI = node /\ s R_RSP = rsp)
  | 0xffffffff81ec3377 => Some (s V_MEM64 = m /\ s R_RSP = rsp /\ node <> 0 /\ rb_parent m node <> 0 /\
       rb_left m (rb_parent m node) = node /\ rb_right m (rb_parent m node) <> 0 /\ s R_RAX <> 0 /\
       forall r, deepest m (s R_RAX) r -> deepest m (rb_right m (rb_parent m node)) r)
  | 0xffffffff81ec336d => Some (rb_next_postorder_post m node (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem rbnp_correct_lift:
  forall s t s' x' m node rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec3350,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (Nd: s R_RDI = node) (RSP: s R_RSP = rsp),
  satisfies_all lk_rb_next_postorder_amd64 (rbnp_invs m node rsp) rbnp_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [Nd RSP]].
    repeat x64_step; scan_subst; scan_bc; try (unfold rb_next_postorder_post; cbv zeta; unfold rb_parent, rb_left, rb_right in *).
      split;[|reflexivity]. left. split; [assumption|reflexivity].
      split;[|reflexivity]. right. split. assumption. left. split; [assumption|reflexivity].
      split;[|reflexivity]. right. split. assumption. right. right. left. repeat split; (assumption || reflexivity).
      scan_refl. repeat split; (assumption || auto).
      split;[|reflexivity]. right. split. assumption. right. left. repeat split; (assumption || reflexivity). }
  { destruct PRE as [MEM [RSP [NNZ [PNZ [PL [PR [AXNZ UP]]]]]]].
    repeat x64_step; scan_subst; scan_bc.
      split;[|reflexivity]. unfold rb_next_postorder_post; cbv zeta. right. split. assumption. right. right. right.
        repeat split; try assumption. apply UP. apply dp_leaf; unfold rb_left, rb_right; assumption.
      scan_refl. repeat split; try assumption. intros r D. apply UP. apply dp_right; unfold rb_left, rb_right; assumption.
      scan_refl. repeat split; try assumption. intros r D. apply UP. apply dp_left; unfold rb_left, rb_right; assumption. }
Qed.

Theorem rbnp_correct:
  forall prog (SUB: lk_rb_next_postorder_amd64 ⊆2 prog)
         s t s' x' m node rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec3350,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (Nd: s R_RDI = node) (RSP: s R_RSP = rsp),
  satisfies_all prog (rbnp_invs m node rsp) rbnp_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_rb_next_postorder_amd64 rbnp_invs rbnp_correct_lift. Qed.
