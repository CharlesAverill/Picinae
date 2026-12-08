(* strlcpy -- musl i386, bounded original-source copy and executed suffix length

 SPECIFICATION
 size_t strlcpy(char *restrict dst,const char *restrict src,size_t size);
 Copy at most size-1 bytes and write NUL when size is positive. Return the full
 original source length, including when copying truncates or size is0. Source:
 OpenBSD strlcpy(3),2024-08-03, https://man.openbsd.org/strlcpy.3 (paraphrased;
 consulted2026-12-04). Overlapping input/output is outside this contract.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x214c0/global0x314c0,RET0x3159b,image base0x10000,81 reachable instructions.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original dest/src/count words at ESP+4/+8/+12. Output's count-byte region avoids
 the80-byte stack/argument window at ESP-64. Original source word reads through
 each nonzero prefix avoid the64-byte nested write frame and output region.
 No caller length, stopping witness, alignment or artificial count restriction.
 Count0 permits NULL dest and writes no output; it still executes strlen(src).
 All typed DF values are covered and preserved. Byte prefix, word-mask copying,
 generic byte tail and final NUL are verified. Actual PIC/strlen CALLs and RETs
 derive the full original first NUL from the copied prefix and executed suffix.
 EAX is that full length; copied count is min(length,count-1), saturating at0.
 Exact memory includes4 register saves, optional word-loop endpoint/remaining,
 copied original bytes/optional NUL, PIC return and strlen argument/return words.
 Saved registers, original RA, ESP pop, permissions and DF are proved in arbitrary
 containing linked programs. Partial correctness; no termination/access claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_strings i386_binary_call i386_memory_copy i386_calls strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_copy i386_truncating_memory i386_truncating_call i386_truncating_words
 strlcpy_i386 strlcpy_linked strlcpy_support strlcpy_length strlcpy_length_call
 strlcpy_paths_initial strlcpy_paths_branch strlcpy_paths_bytes strlcpy_paths_prefix strlcpy_paths_setup strlcpy_paths_words strlcpy_paths_finish.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem strlcpy_correct_local:forall s0 (PRE0:truncating_copy_pre s0) t xs (ENTRY:startof t xs=(Addr 0x314c0,s0)),
 satisfies_all strlcpy_linked (strlcpy_invs s0) strlcpy_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x314c0,s0)) by (rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact (proj1 PRE0)|apply strlcpy_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   all: try solve [subst s;apply strlcpy_entry_segment].
   all: eauto using strlcpy_initial_setup_segment,strlcpy_initial_branch_segment,strlcpy_byte_setup_segment,strlcpy_byte_loop_segment,
    strlcpy_aligned_segment,strlcpy_check_segment,strlcpy_prefix_segment,strlcpy_word_setup_segment,strlcpy_word_head_segment,
    strlcpy_word_read_segment,strlcpy_word_store_segment,strlcpy_terminate_segment,strlcpy_pic_segment,
    strlcpy_length_setup_segment,strlcpy_actual_length_segment,strlcpy_restore_segment.
Qed.
Theorem strlcpy_correct:forall prog (EXT:prog_subset strlcpy_linked prog) s0 (PRE0:truncating_copy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x314c0,s0)),satisfies_all prog (strlcpy_invs s0) strlcpy_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold strlcpy_invs,strlcpy_linked,updateall2,updateall,strlcpy_i386,strlen_i386,pc_thunk_bx_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply strlcpy_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem strlcpy_returns:forall prog (EXT:prog_subset strlcpy_linked prog) s0 (PRE0:truncating_copy_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x3159b,s)=(Addr 0x314c0,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x3159b,s)::t)) (UT:unterminated strlcpy_exit t),
 exists h k len,first_nul (s0 V_MEM32) (binary_arg2 s0) len /\k=N.min len (strlcpy_limit s0) /\
 cdecl_returned (s0[V_MEM32:=truncating_copy_endmem s0 h k]) len x s' /\
 (forall i,i<k ->getmem 32 LittleE 1 (s' V_MEM32) (cdecl_arg s0+i)=getmem 32 LittleE 1 (s0 V_MEM32) (binary_arg2 s0+i)) /\
 (0<memory_copy_count s0 ->getmem 32 LittleE 1 (s' V_MEM32) (cdecl_arg s0+k)=0) /\
 s' R_DF=s0 R_DF /\x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (strlcpy_correct prog EXT s0 PRE0 t (Addr 0x3159b,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (strlcpy_post s0 s) in INV;destruct INV as (h & k & len & STOP & H & FIRST & POST & DF).
 assert (LOOK:prog s 0x3159b=Some (1,i386_ret)) by (apply EXT;apply strlcpy_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x3159b _ _ s x s' LOOK POST STEP) as RETURN.
 pose proof (proj1 (proj2 (proj2 (proj2 RETURN)))) as MM;simpl_stores in MM.
 exists h,k,len;split;[exact FIRST|]. split;[exact (strlcpy_result_min s0 k len STOP FIRST)|]. split;[exact RETURN|].
 rewrite MM;split;[exact (strlcpy_output_prefix s0 h k (proj1 STOP))|]. split;[exact (strlcpy_output_nul s0 h k)|]. split.
 - inversion STEP;subst;rewrite LOOK in LU;injection LU as SZ CODE;subst sz q.
   rewrite (strlcpy_ret_preserves_df s c' s'0 x0 XS);exact DF.
 - pose proof (proj1 RETURN) as PC;simpl_stores in PC.
   pose proof (truncating_call_outer_word s0 h k 0 PRE0 (strlcpy_final_written_fits s0 k (proj1 STOP)) ltac:(clear;lia)) as RA.
   rewrite N.add_0_l in RA;rewrite RA in PC;exact PC.
Qed.
