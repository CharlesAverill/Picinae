(* getenv -- musl i386, first original environment match

 SPECIFICATION
 char *getenv(const char *name);
 Return the value pointer for the first matching NAME= entry in the environment
 vector, or NULL if absent. Empty names and names containing '=' return NULL
 in this binary. Source: local Linux man-pages6.9.1, getenv(3),2024-05-02,
 paraphrased; binary-specific invalid-name behavior checked in the ELF.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x401d7/global0x501d7, RET0x50218, global image base0x10000.
 Ghidra12.0 PUBLIC, pinned strict Codex global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Name pointer at original ESP+4; register widths. The original environment
 pointer is read through the GOT cell0xb4fd8 and the referenced global word.
 Original name word reads, reached vector cells and nonzero entry-string
 prefixes avoid the96-byte enclosing call frame below entry ESP. No caller
 name length, vector length, stopping index or matching witness is assumed.
 The linked program includes the actual PIC thunk, strchrnul(name,'=') and
 repeated strncmp(name,entry,name_length) calls with their real return sites.
 Execution supplies the original first stop and first matching vector index.
 The environment and other memory outside the frame remain unchanged. All
 callee-saved registers, permissions, original return address and stack pop
 are proved. Partial correctness in arbitrary containing programs; termination
 and concrete memory-access success are not asserted.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack4 i386_strings i386_calls strchrnul_i386 strchrnul_support strlen_i386 pc_thunk_bx_i386 strncmp_i386.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack
 getenv_i386 getenv_initial getenv_linked getenv_invariants getenv_compare_setup
 getenv_search_call getenv_compare_call getenv_paths_initial getenv_paths_return
 getenv_paths_dispatch getenv_paths_loop getenv_paths_compare.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem getenv_correct_local:forall s0 (PRE0:getenv_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x501d7,s0)),satisfies_all getenv_linked (getenv_invs s0) getenv_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x501d7,s0)).
   { rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY. }
   eapply models_at_invariant;[exact (proj1 PRE0)|apply getenv_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   all: try solve [subst s;apply getenv_entry_segment].
   all: try solve [eauto using getenv_pic_segment,getenv_setup_segment,getenv_dispatch_segment,
     getenv_null_segment,getenv_restore_segment,getenv_advance_segment,getenv_loop_segment,getenv_comparison_segment].
   + ISA_invseek;eapply models_after_steps with (t1:=nil);[exact MDL|apply getenv_linked_welltyped|].
     intro CMDL;apply getenv_strchrnul_call;[exact PRE0|exact CMDL|].
     destruct PRE as [(MEM & SP & RD & WR) (DI & BX & SI & BP)].
     unfold getenv_search_frame,getenv_exact_frame,getenv_search_entry;psimpl.
     try rewrite MEM;try rewrite SP;psimpl;repeat split;first[assumption|reflexivity].
   + destruct PRE as (m & n & j & MF & SAVED & DATA & NZ & (MEM & SP & RD & WR) & DI & BX & BP & SI).
     ISA_invseek;eapply models_after_steps with (t1:=nil);[exact MDL|apply getenv_linked_welltyped|].
     intro CMDL;apply (getenv_strncmp_call s0 m n j);[exact PRE0|exact MF|exact SAVED|exact DATA|exact NZ|exact CMDL|].
     unfold getenv_comparison_frame,getenv_exact_frame,getenv_compare_entry;psimpl.
     try rewrite MEM;try rewrite SP;psimpl;repeat split;first[assumption|reflexivity].
Qed.
Theorem getenv_correct:forall prog (EXT:prog_subset getenv_linked prog) s0 (PRE0:getenv_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x501d7,s0)),satisfies_all prog (getenv_invs s0) getenv_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold getenv_invs,getenv_linked,strchrnul_linked,updateall2,updateall,
   getenv_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386,strncmp_i386 in *.
   destruct a as [|a];[reflexivity|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply getenv_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem getenv_returns:forall prog (EXT:prog_subset getenv_linked prog) s0 (PRE0:getenv_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x50218,s)=(Addr 0x501d7,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x50218,s)::t)) (UT:unterminated getenv_exit t),
 environment_result (s0 V_MEM32) (cdecl_arg s0) (environment_vector s0) (s' R_EAX) /\
 environment_memory_frame s0 (s' V_MEM32) /\
 cdecl_returned (s0[V_MEM32:=s' V_MEM32]) (s' R_EAX) x s' /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (getenv_correct prog EXT s0 PRE0 t (Addr 0x50218,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (getenv_post s0 s) in INV;destruct INV as (MF & POST & RESULT).
 assert (LOOK:prog s 0x50218=Some (1,i386_ret)) by (apply EXT;apply getenv_linked_caller;reflexivity).
 pose proof (cdecl_ret_step prog 0x50218 _ _ s x s' LOOK POST (exec_prog_final _ _ _ _ XP)) as RETURN.
 pose proof (proj1 (proj2 RETURN)) as AX.
 pose proof (proj1 (proj2 (proj2 (proj2 RETURN)))) as MM;simpl_stores in MM.
 rewrite AX,MM;split;[exact RESULT|]. split;[exact MF|]. split;[exact RETURN|].
 pose proof (proj1 RETURN) as PC;simpl_stores in PC.
 pose proof (environment_above_read s0 (s V_MEM32) 0 MF ltac:(clear;lia)) as RA.
 rewrite N.add_0_l in RA;rewrite RA in PC;exact PC.
Qed.
