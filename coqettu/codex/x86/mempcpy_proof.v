(* mempcpy -- musl i386, actual PIC and verified memcpy composition

 SPECIFICATION
 void *mempcpy(void *restrict dest,const void *restrict src,size_t n);
 Copy n bytes between nonoverlapping regions and return dest+n. Source:
 local mempcpy(3), Linux man-pages6.9.1,2024-05-02 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x65ef6/global0x75ef6,RET0x75f1e,image base0x10000,12 reachable instructions.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original dest/src/count at ESP+4/+8/+12; all count words and alignments,DF0.
 Destination n bytes avoid the56-byte stack/argument region at entryESP-40;
 source n bytes avoid40 written stack bytes; source/output are nonoverlapping.
 The protected original count is reread by the real wrapper after CALLmemcpy.
 Count0 permits NULL; no caller length/stop witness or artificial size bound.
 Exact memory includes the saved BX, PIC return, three copied arguments, actual
 memcpy return, ESI/EDI saves and original-source copying. EAX=(dest+n)mod2^32,
 complete ABI restoration, DF0, original return address and stack pop.
 Partial correctness in arbitrary containing programs; no termination/access claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_binary_call i386_unary_call i386_calls i386_memory_copy memcpy_i386 memcpy_support memcpy_proof pc_thunk_bx_i386 i386_zero_call.
From Picinae.coqettu.codex.x86 Require Import i386_memory_copy_call mempcpy_i386 mempcpy_support mempcpy_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem mempcpy_correct_local:forall s0 (PRE0:mempcpy_pre s0) t xs (ENTRY:startof t xs=(Addr 0x75ef6,s0)),
 satisfies_all mempcpy_linked (mempcpy_invs s0) mempcpy_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x75ef6,s0)) by (rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact (proj1 PRE0)|apply mempcpy_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   + subst s;repeat x86_step;unfold mempcpy_frame,unary_frame,unary_m1,save_ebx_memory;psimpl.
     repeat split;try reflexivity;exact (proj1 (proj2 PRE0)).
   + destruct PRE as [(MEM & SP & SI & DI & BP & RD & WR) DF].
     repeat x86_step;unfold mempcpy_frame,unary_frame,mempcpy_m2,unary_m2,unary_m1,save_ebx_memory;psimpl.
     repeat split;first[assumption|reflexivity].
   + destruct PRE as [[(MEM & SP & SI & DI & BP & RD & WR) DF] BX].
     repeat x86_step;unfold mempcpy_frame,unary_frame,mempcpy_m5,mempcpy_m4,mempcpy_m3;psimpl.
     rewrite !mempcpy_m2_outer by (clear;lia);fold (cdecl_arg s0) (binary_arg2 s0) (memory_copy_count s0).
     repeat split;first[assumption|reflexivity].
   + destruct PRE as [F BX];ISA_invseek.
     eapply models_after_steps with (t1:=nil);[exact MDL|apply mempcpy_linked_welltyped|].
     intro CMDL;apply mempcpy_memcpy_call;[exact PRE0|exact CMDL| |].
     * destruct F as [(MEM & SP & SI & DI & BP & RD & WR) DF].
       unfold mempcpy_frame,unary_frame,mempcpy_entry;psimpl;rewrite MEM,SP;psimpl.
       repeat split;first[assumption|reflexivity].
     * psimpl;exact BX.
   + destruct PRE as [[(MEM & SP & SI & DI & BP & RD & WR) DF] [BX AX]].
     pose proof (mempcpy_endmem_outer s0 12 PRE0 ltac:(clear;lia)) as COUNT.
     pose proof (mempcpy_endmem_bx s0 PRE0) as SAVED.
     pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
     repeat x86_step;unfold mempcpy_post,cdecl_leaf_post,cdecl_leaf_frame,mempcpy_reference;psimpl.
     rewrite COUNT,SAVED;try rewrite (N.mod_small _ _ SPB);fold (memory_copy_count s0).
     rewrite N.add_comm;repeat split;first[assumption|reflexivity].
Qed.
Theorem mempcpy_correct:forall prog (EXT:prog_subset mempcpy_linked prog) s0 (PRE0:mempcpy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x75ef6,s0)),satisfies_all prog (mempcpy_invs s0) mempcpy_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold mempcpy_invs,mempcpy_linked,updateall2,updateall,mempcpy_i386,pc_thunk_bx_i386,memcpy_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply mempcpy_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem mempcpy_returns:forall prog (EXT:prog_subset mempcpy_linked prog) s0 (PRE0:mempcpy_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x75f1e,s)=(Addr 0x75ef6,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x75f1e,s)::t)) (UT:unterminated mempcpy_exit t),
 cdecl_returned (mempcpy_reference s0) ((cdecl_arg s0+memory_copy_count s0) mod 2^32) x s' /\
 memory_copy_contents s0 (s' V_MEM32) /\s' R_DF=0 /\x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (mempcpy_correct prog EXT s0 PRE0 t (Addr 0x75f1e,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (mempcpy_post s0 s) in INV;destruct INV as [POST DF].
 assert (LOOK:prog s 0x75f1e=Some (1,i386_ret)) by (apply EXT;apply mempcpy_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x75f1e _ _ s x s' LOOK POST STEP) as RETURN;split;[exact RETURN|]. split.
 - pose proof (proj1 (proj2 (proj2 (proj2 RETURN)))) as MM;unfold mempcpy_reference in MM;simpl_stores in MM.
   rewrite MM;apply mempcpy_contents.
 - split;[exact (zero_ret_step_df prog 0x75f1e s x s' LOOK DF STEP)|].
   pose proof (proj1 RETURN) as PC;unfold mempcpy_reference in PC;simpl_stores in PC.
   pose proof (mempcpy_endmem_outer s0 0 PRE0 ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;rewrite RA in PC;exact PC.
Qed.
