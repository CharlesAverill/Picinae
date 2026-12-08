(* Implementation-level extension of the existing memcpy proof; not a new exported function. Original memcpy contract/source retained unchanged. *)
(* Complete actual memcpy contract supporting its forward-safe overlap domain. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_binary_call i386_zero_call i386_memory_copy i386_memory_copy_arith memcpy_i386 memcpy_support memcpy_paths_frame memcpy_paths_words memcpy_paths_tail memcpy_paths_prefix.
From Picinae.coqettu.codex.x86 Require Import i386_forward_copy memcpy_forward_paths.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem memcpy_forward_correct_local:forall s0 (PRE0:forward_copy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x75dad,s0)),satisfies_all memcpy_i386 (memcpy_invs s0) memcpy_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE;clear - PRE PRE0;destruct_inv 32 PRE.
   all: try solve [subst s;apply memcpy_forward_entry_segment;exact PRE0].
   all: eauto using memcpy_setup_segment,memcpy_branch_segment,memcpy_forward_prefix_segment,memcpy_word_setup_segment,
    memcpy_forward_rep_segment,memcpy_tail_setup_segment,memcpy_forward_tail_segment,memcpy_forward_restore_segment.
Qed.
Theorem memcpy_forward_correct:forall prog (EXT:prog_subset memcpy_i386 prog) s0 (PRE0:forward_copy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x75dad,s0)),satisfies_all prog (memcpy_invs s0) memcpy_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold memcpy_invs,memcpy_i386 in *;destruct a as [|a];[reflexivity|].
   repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply memcpy_forward_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem memcpy_forward_returns:forall prog (EXT:prog_subset memcpy_i386 prog) s0 (PRE0:forward_copy_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x75de6,s)=(Addr 0x75dad,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x75de6,s)::t)) (UT:unterminated memcpy_exit t),
 cdecl_returned (memory_copy_reference s0) (cdecl_arg s0) x s' /\
 memory_copy_contents s0 (s' V_MEM32) /\s' R_DF=0 /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (memcpy_forward_correct prog EXT s0 PRE0 t (Addr 0x75de6,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (memcpy_post s0 s) in INV;destruct INV as [POST DF].
 assert (LOOK:prog s 0x75de6=Some (1,i386_ret)) by (apply EXT;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x75de6 _ _ s x s' LOOK POST STEP) as RETURN.
 split;[exact RETURN|]. split.
 - pose proof (proj1 (proj2 (proj2 (proj2 RETURN)))) as MM;unfold memory_copy_reference in MM;simpl_stores in MM.
   rewrite MM;apply memory_copy_contents_result.
 - split;[exact (zero_ret_step_df prog 0x75de6 s x s' LOOK DF STEP)|].
   pose proof (proj1 RETURN) as PC;unfold memory_copy_reference in PC;simpl_stores in PC.
   rewrite (forward_copy_return_address s0 PRE0) in PC;exact PC.
Qed.
