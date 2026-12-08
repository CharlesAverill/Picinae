(* stpncpy -- musl i386, bounded frozen-source copy and composed zero padding

 SPECIFICATION
 char *stpncpy(char *restrict dst,const char *restrict src,size_t n);
 Copy at most n original source bytes; after its first NUL, pad the remaining
 destination bytes with zero. Return dst plus the copied nonzero prefix length,
 or dst+n when the count is exhausted. Source: local Linux man-pages6.9.1,
 stpncpy/strncpy(3),2024-06-15, paraphrased.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x21300/global0x31300, RET0x313ef, image base0x10000.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Destination/source/count at entry ESP+4/+8/+12; declared register widths and
 ABI DF=0. Destination n bytes avoid the68-byte nested stack/return window
 beginningESP-64. Reached source word reads avoid the64-byte write frame and
 preceding destination writes. Cover every count word and alignment; n=0
 permits NULL. No caller length, stopping witness or artificial size limit.
 Execution supplies k<=n and its nonzero original-source prefix, ending in NUL
 or count exhaustion. Exact copied prefix, zero suffix, outside-region frame,
 return pointer, callee-saved registers, original return address, ESP and
 permissions are proved, including the real PIC call and both memset returns.
 The memory seed includes four saved registers, GOTlocal, optional last loop
 remaining-count word, nested arguments/return address and optional saved work
 EDI in memset's long path. History values are derived from execution.
 Partial correctness for arbitrary containing programs; no termination or
 concrete access-success claim. Lifted semantics remain trusted inputs.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_stack4 i386_deep_stack i386_memory
 i386_binary_call i386_strings i386_byte_copy i386_byte_copy_word i386_search_arith
 i386_calls i386_call_pair i386_zero_call pc_thunk_ax_i386 memset_i386 memset_support.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_copy i386_bounded_copy_call stpncpy_i386 stpncpy_support stpncpy_call_support
 stpncpy_paths_setup stpncpy_paths_bytes stpncpy_paths_words stpncpy_paths_tail stpncpy_paths_return.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Theorem stpncpy_correct_local:forall s0 (PRE0:bounded_copy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x31300,s0)),satisfies_all stpncpy_linked (stpncpy_invs s0) stpncpy_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY. apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x31300,s0)).
   { rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY. }
   eapply models_at_invariant;[exact (proj1 PRE0)|apply stpncpy_linked_welltyped|exact START|].
   intro MDL. clear - PRE PRE0 MDL. destruct_inv 32 PRE.
   all: try solve [subst s;apply stpncpy_entry_segment;exact PRE0].
   all: try solve [eauto using stpncpy_pushes_segment,stpncpy_setup_segment,stpncpy_choose_segment,
     stpncpy_align_segment,stpncpy_aligned_count_segment,stpncpy_align_byte_segment,
     stpncpy_tail_enter_segment,stpncpy_exhausted_segment,stpncpy_check_segment,stpncpy_tail_segment,
     stpncpy_word_setup_segment,stpncpy_word_head_segment,stpncpy_word_store_segment,
     stpncpy_word_scan_segment,stpncpy_pad_setup_segment,stpncpy_restore_segment].
   destruct PRE as (h & k & z & (MEM & SP & RD & WR & DF) & STOP & HIST & FIT & SI & BX).
   ISA_invseek. eapply models_after_steps with (t1:=nil);[exact MDL|apply stpncpy_linked_welltyped|].
   intro CMDL. eapply stpncpy_memset_call with (h:=h) (k:=k) (z:=z);
     [exact PRE0|exact CMDL| |exact STOP|exact HIST|exact FIT].
   unfold bounded_copy_callee_frame;psimpl. try rewrite MEM. try rewrite SP. psimpl.
   pose proof (bounded_copy_pad_entry s0 h k z PRE0 FIT) as PMEM.
   rewrite setmem_mod_r in PMEM. rewrite PMEM. repeat split;first[reflexivity|assumption].
Qed.
Theorem stpncpy_correct:forall prog (EXT:prog_subset stpncpy_linked prog) s0 (PRE0:bounded_copy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x31300,s0)),satisfies_all prog (stpncpy_invs s0) stpncpy_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY. eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO. unfold stpncpy_invs,stpncpy_linked,updateall2,updateall,
     stpncpy_i386,pc_thunk_ax_i386,memset_i386 in *.
   destruct a as [|a];[reflexivity|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START. apply stpncpy_correct_local;[exact PRE0|]. rewrite START;exact ENTRY.
Qed.
Theorem stpncpy_returns:forall prog (EXT:prog_subset stpncpy_linked prog) s0 (PRE0:bounded_copy_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x313ef,s)=(Addr 0x31300,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x313ef,s)::t)) (UT:unterminated stpncpy_exit t),
 exists h k di,bounded_copy_stop s0 k /\bounded_copy_history k h /\bounded_copy_result s0 h k di (s' V_MEM32) /\
 cdecl_returned (s0[V_MEM32:=s' V_MEM32]) ((cdecl_arg s0+k) mod 2^32) x s' /\s' R_DF=0 /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (stpncpy_correct prog EXT s0 PRE0 t (Addr 0x313ef,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (stpncpy_post s0 s) in INV. destruct INV as (h & k & di & STOP & HIST & RESULT & POST & DF).
 assert (LOOK:prog s 0x313ef=Some (1,i386_ret)) by (apply EXT;apply stpncpy_linked_caller;reflexivity).
 assert (RETURN:cdecl_returned (s0[V_MEM32:=s V_MEM32]) ((cdecl_arg s0+k) mod 2^32) x s').
 { eapply cdecl_ret_step with (p:=prog) (ret:=0x313ef) (s:=s);
   [exact LOOK|exact POST|exact (exec_prog_final _ _ _ _ XP)]. }
 pose proof (proj1 (proj2 (proj2 (proj2 RETURN)))) as MEMORY;simpl_stores in MEMORY.
 exists h,k,di. rewrite MEMORY. split;[exact STOP|]. split;[exact HIST|]. split;[exact RESULT|].
 split;[exact RETURN|]. split.
 - exact (zero_ret_step_df prog 0x313ef s x s' LOOK DF (exec_prog_final _ _ _ _ XP)).
 - pose proof (proj1 RETURN) as ADDRESS;simpl_stores in ADDRESS.
   pose proof (bounded_copy_result_stack s0 h k di (s V_MEM32) 0 PRE0 ltac:(lia) RESULT) as RA.
   rewrite msub_0_r,!getmem_mod_l in RA.
   pose proof (bounded_copy_pad_outer s0 h k di 0 ltac:(lia)) as ORIGINAL. rewrite N.add_0_l in ORIGINAL.
   rewrite RA,ORIGINAL in ADDRESS;exact ADDRESS.
Qed.
