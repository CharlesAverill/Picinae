(* rb_first_postorder -- Find the first node of an rbtree in postorder
   (Linux 6.18.67, lib/rbtree.c, x86_64)

   SEMANTICS
   ---------
   Find the first node of an rbtree in postorder. rb_first_postorder(root) returns NULL for
   an empty tree, else rb_left_deepest_node(root->rb_node): descend to the left child when
   there is one, else the right child, until a leaf.

   SPECIFICATION (see ../POSTCONDITIONS.md, "rb_first_postorder")
   --------------------------------------------------------
   rb_first_postorder_post: root->rb_node = 0 and RAX = 0, or root->rb_node <> 0 and deepest
   m (root->rb_node) RAX, where deepest (lk_rbtree.v) is the inductive descent above over
   the rb_left (offset 16) and rb_right (offset 8) fields in memory. Partial correctness: no
   claim that the descent ends (a cyclic structure loops).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol rb_first_postorder at 0xffffffff81ec3390 (38 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_rb_first_postorder_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = root, RSP = rsp, memory m. No preconditions. Output: rb_first_postorder_post
   and RSP = rsp at the RET 0xffffffff81ec33b0. Memory and callee-saved registers are
   unchanged.
   Proof:
     invariant at the loop 0xffffffff81ec3398: RAX = n <> 0 and every r with deepest m n r
     has deepest m (root->rb_node) r.
   rbfp_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_rb_first_postorder_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_rbtree lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem rbfp_nwc: forall s2 s1, lk_rb_first_postorder_amd64 s1 = lk_rb_first_postorder_amd64 s2.
Proof. reflexivity. Qed.

Theorem rbfp_welltyped: welltyped_prog x64typctx lk_rb_first_postorder_amd64.
Proof. exact welltyped. Qed.

Theorem rbfp_preserves_memory:
  forall_endstates lk_rb_first_postorder_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem rbfp_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_rb_first_postorder_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition rb_first_postorder_post (m:memory) root rax :=
  m Ⓠ[root] = 0 /\ rax = 0 \/ m Ⓠ[root] <> 0 /\ deepest m (m Ⓠ[root]) rax.

Definition rbfp_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec33b0 => true
  | _ => false
  end | _ => false end.

Definition rbfp_invs (m root rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81ec3390 => Some (s V_MEM64 = m /\ s R_RDI = root /\ s R_RSP = rsp)
  | 0xffffffff81ec3398 => Some (s V_MEM64 = m /\ s R_RSP = rsp /\ m Ⓠ[root] <> 0 /\ s R_RAX <> 0 /\
       forall r, deepest m (s R_RAX) r -> deepest m (m Ⓠ[root]) r)
  | 0xffffffff81ec33b0 => Some (rb_first_postorder_post m root (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem rbfp_correct_lift:
  forall s t s' x' m root rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec3390,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (R: s R_RDI = root) (RSP: s R_RSP = rsp),
  satisfies_all lk_rb_first_postorder_amd64 (rbfp_invs m root rsp) rbfp_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [R RSP]].
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. left. split; [assumption|reflexivity].
      scan_refl. repeat (split; [assumption|]). auto. }
  { destruct PRE as [MEM [RSP [RNZ [AXNZ UP]]]].
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. right. split. assumption. apply UP. apply dp_leaf; assumption.
      scan_refl. repeat (split; [assumption|]). intros r D. apply UP. apply dp_right; assumption.
      scan_refl. repeat (split; [assumption|]). intros r D. apply UP. apply dp_left; assumption. }
Qed.

Theorem rbfp_correct:
  forall prog (SUB: lk_rb_first_postorder_amd64 ⊆2 prog)
         s t s' x' m root rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec3390,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (R: s R_RDI = root) (RSP: s R_RSP = rsp),
  satisfies_all prog (rbfp_invs m root rsp) rbfp_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_rb_first_postorder_amd64 rbfp_invs rbfp_correct_lift. Qed.
