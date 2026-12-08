(* Actual linked getenv, strchrnul and strncmp programs and PIC thunk. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls strchrnul_i386 strchrnul_support strchrnul_proof strlen_i386 pc_thunk_bx_i386 strncmp_i386 strncmp_support strncmp_proof.
From Picinae.coqettu.codex.x86 Require Import getenv_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition getenv_linked:=updateall2 getenv_i386 (updateall2 strchrnul_linked strncmp_i386).
Lemma getenv_linked_caller:prog_subset getenv_i386 getenv_linked.
Proof.
 intros s a insn H;unfold getenv_linked,strchrnul_linked,updateall2,updateall,getenv_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386,strncmp_i386 in *.
 destruct a as [|a];[discriminate|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma getenv_linked_strncmp:prog_subset strncmp_i386 getenv_linked.
Proof. intros s a insn H;unfold getenv_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma getenv_linked_strchrnul:prog_subset strchrnul_linked getenv_linked.
Proof.
 intros s a insn H;unfold getenv_linked,strchrnul_linked,updateall2,updateall,strchrnul_i386,strlen_i386,pc_thunk_bx_i386,strncmp_i386 in *.
 destruct a as [|a];[discriminate|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma getenv_linked_thunk:prog_subset pc_thunk_bx_i386 getenv_linked.
Proof. intros s a insn H;apply getenv_linked_strchrnul;apply strchrnul_linked_thunk;exact H. Qed.
Theorem getenv_linked_welltyped:welltyped_prog x86typctx getenv_linked.
Proof.
 intros s a;unfold getenv_linked,updateall2,updateall.
 destruct (strncmp_i386 s a) as [[sz q]|] eqn:C.
 - pose proof (strncmp_i386.welltyped s a) as WT;rewrite C in WT;exact WT.
 - destruct (strchrnul_linked s a) as [[sz q]|] eqn:S.
   + pose proof (strchrnul_linked_welltyped s a) as WT;rewrite S in WT;exact WT.
   + apply getenv_i386.welltyped.
Qed.
Lemma getenv_strchrnul_supported:forall s0,code_supported strchrnul_linked (strchrnul_invs s0) strchrnul_exit.
Proof.
 intros s0 [|[[a|i] s] t] NO;try (split;reflexivity).
 unfold strchrnul_linked,updateall2,updateall,strchrnul_i386,pc_thunk_bx_i386,strlen_i386 in NO.
 unfold strchrnul_invs,strchrnul_exit,at_address;destruct a as [|a];[split;reflexivity|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma getenv_strncmp_supported:forall s0,code_supported strncmp_i386 (strncmp_invs s0) strncmp_exit.
Proof.
 intros s0 [|[[a|i] s] t] NO;try (split;reflexivity).
 unfold strncmp_i386 in NO;unfold strncmp_invs,strncmp_exit,at_address.
 destruct a as [|a];[split;reflexivity|]. repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
