(* strncpy -- musl i386, direct composition with verified stpncpy

 SPECIFICATION
 char *strncpy(char *restrict dst,const char *restrict src,size_t n);
 Fill n destination bytes with the original source's nonzero prefix, truncated
 to n and followed by zero padding as needed. Return dst. Source: local Linux
 man-pages6.9.1, strncpy/stpncpy(3),2024-06-15, paraphrased.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x662e4/global0x762e4, RET0x762ff, image base0x10000.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Destination/source/count at entry ESP+4/+8/+12; declared register widths and
 ABI DF=0. Destination n bytes avoid the112-byte nested stack/argument window
 beginningESP-96. Reached source words avoid the96-byte write frame and preceding
 destination writes. All count words and alignments are covered; n=0 permits
 NULL. No caller length, stopping witness or arbitrary size limit is assumed.
 Execution supplies k<=n and its original nonzero source prefix, ending in NUL
 or count exhaustion. Prove original copied bytes, exact zero suffix, EAXdst,
 full callee-saved/permission/ESP/DF frame and original return address.
 The memory frame uses the exact caller/callee nested seed, including loop
 history and memset's optional work-EDI save. Compose the actual direct CALL
 and the callee's PIC/memset calls. Partial correctness in arbitrary containing
 programs; no termination or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_stack4 i386_deep_stack i386_memory
 i386_binary_call i386_strings i386_byte_copy i386_copy_call i386_calls i386_zero_call
 pc_thunk_ax_i386 memset_i386.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_copy stpncpy_i386 stpncpy_support
 stpncpy_proof i386_bounded_copy_wrapper strncpy_i386 strncpy_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Theorem strncpy_correct_local:forall s0 (PRE0:strncpy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x762e4,s0)),satisfies_all strncpy_linked (strncpy_invs s0) strncpy_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY. apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x762e4,s0)).
   { rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY. }
   eapply models_at_invariant;[exact (proj1 PRE0)|apply strncpy_linked_welltyped|exact START|].
   intro MDL. clear - PRE PRE0 MDL. destruct_inv 32 PRE.
   + subst s. repeat x86_step. unfold copy_call_frame,strncpy_m3,strncpy_m2,strncpy_m1;psimpl.
     unfold cdecl_arg,binary_arg2,bounded_copy_count. repeat split;try reflexivity;exact (proj1 (proj2 PRE0)).
   + destruct PRE as [F DF]. ISA_invseek. eapply models_after_steps with (t1:=nil);
       [exact MDL|apply strncpy_linked_welltyped|].
     intro CMDL. apply strncpy_stpncpy_call;[exact PRE0|exact CMDL| |].
     * unfold copy_call_frame in *. destruct F as (MEM & SP & BX & SI & DI & BP & RD & WR).
       unfold strncpy_entry;psimpl. try rewrite MEM. try rewrite SP. psimpl.
       repeat split;first[reflexivity|assumption].
     * psimpl;exact DF.
   + destruct PRE as (h & k & di & F & STOP & HIST & RESULT & DF).
     unfold copy_call_frame in F. destruct F as (MEM & SP & BX & SI & DI & BP & RD & WR).
     pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
     pose proof (strncpy_result_outer s0 h k di (s V_MEM32) 4 PRE0 ltac:(lia) RESULT) as ARG.
     repeat x86_step. unfold strncpy_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
     exists h,k,di. split;[exact STOP|]. split;[exact HIST|]. split;[exact RESULT|].
     rewrite ARG. try rewrite (N.mod_small (s0 R_ESP) (2^32) SPB).
     unfold cdecl_arg. repeat split;first[reflexivity|assumption].
Qed.
Theorem strncpy_correct:forall prog (EXT:prog_subset strncpy_linked prog) s0 (PRE0:strncpy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x762e4,s0)),satisfies_all prog (strncpy_invs s0) strncpy_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY. eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO. unfold strncpy_invs,strncpy_linked,stpncpy_linked,updateall2,updateall,
     strncpy_i386,stpncpy_i386,pc_thunk_ax_i386,memset_i386 in *.
   destruct a as [|a];[reflexivity|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START. apply strncpy_correct_local;[exact PRE0|]. rewrite START;exact ENTRY.
Qed.
Theorem strncpy_returns:forall prog (EXT:prog_subset strncpy_linked prog) s0 (PRE0:strncpy_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x762ff,s)=(Addr 0x762e4,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x762ff,s)::t)) (UT:unterminated strncpy_exit t),
 exists h k di,bounded_copy_stop s0 k /\bounded_copy_history k h /\strncpy_result s0 h k di (s' V_MEM32) /\
 cdecl_returned (s0[V_MEM32:=s' V_MEM32]) (cdecl_arg s0) x s' /\s' R_DF=0 /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (strncpy_correct prog EXT s0 PRE0 t (Addr 0x762ff,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (strncpy_post s0 s) in INV. destruct INV as (h & k & di & STOP & HIST & RESULT & POST & DF).
 assert (LOOK:prog s 0x762ff=Some (1,i386_ret)) by (apply EXT;apply strncpy_linked_caller;reflexivity).
 assert (RETURN:cdecl_returned (s0[V_MEM32:=s V_MEM32]) (cdecl_arg s0) x s').
 { eapply cdecl_ret_step with (p:=prog) (ret:=0x762ff) (s:=s);
   [exact LOOK|exact POST|exact (exec_prog_final _ _ _ _ XP)]. }
 pose proof (proj1 (proj2 (proj2 (proj2 RETURN)))) as MEMORY;simpl_stores in MEMORY.
 exists h,k,di. rewrite MEMORY. split;[exact STOP|]. split;[exact HIST|]. split;[exact RESULT|].
 split;[exact RETURN|]. split.
 - exact (zero_ret_step_df prog 0x762ff s x s' LOOK DF (exec_prog_final _ _ _ _ XP)).
 - pose proof (proj1 RETURN) as ADDRESS;simpl_stores in ADDRESS.
   pose proof (strncpy_result_outer s0 h k di (s V_MEM32) 0 PRE0 ltac:(lia) RESULT) as RA.
   rewrite N.add_0_l in RA. rewrite RA in ADDRESS;exact ADDRESS.
Qed.
