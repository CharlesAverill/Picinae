(* Actual bounded-copy caller/PIC/strlen code; direction flag remains unconstrained. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import strlcpy_i386.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition strlcpy_linked:=updateall2 strlcpy_i386 (updateall2 pc_thunk_bx_i386 strlen_i386).
Lemma strlcpy_linked_caller:prog_subset strlcpy_i386 strlcpy_linked.
Proof.
 intros s a insn H;unfold strlcpy_linked,updateall2,updateall,strlcpy_i386,pc_thunk_bx_i386,strlen_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strlcpy_linked_strlen:prog_subset strlen_i386 strlcpy_linked.
Proof. intros s a insn H;unfold strlcpy_linked,updateall2,updateall;rewrite H;reflexivity. Qed.
Lemma strlcpy_linked_thunk:prog_subset pc_thunk_bx_i386 strlcpy_linked.
Proof.
 intros s a insn H;unfold strlcpy_linked,updateall2,updateall,pc_thunk_bx_i386,strlen_i386 in *.
 destruct a as [|a];[discriminate|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma strlcpy_linked_welltyped:welltyped_prog x86typctx strlcpy_linked.
Proof.
 intros s a;unfold strlcpy_linked,updateall2,updateall.
 destruct (strlen_i386 s a) as [[sz q]|] eqn:S.
 - pose proof (strlen_i386.welltyped s a) as WT;rewrite S in WT;exact WT.
 - destruct (pc_thunk_bx_i386 s a) as [[sz q]|] eqn:T.
   + pose proof (pc_thunk_bx_i386.welltyped s a) as WT;rewrite T in WT;exact WT.
   + apply strlcpy_i386.welltyped.
Qed.
Theorem strlcpy_preserves_df:forall_endstates strlcpy_linked (fun _ s _ s'=>s R_DF=s' R_DF).
Proof. apply noassign_prog_same;prove_noassign. Qed.
Lemma strlcpy_ret_preserves_df:forall s c2 s2 x,exec_stmt x86typctx s i386_ret c2 s2 x ->(reset_temps s s2) R_DF=s R_DF.
Proof.
 intros s c2 s2 x XS;unfold i386_ret in XS;ISA_step_and_simplify XS;destruct XS as [STORE JUMP];rewrite STORE;psimpl;reflexivity.
Qed.
