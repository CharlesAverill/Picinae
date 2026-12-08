(* bcopy -- musl i386, argument-swapped composition with actual memmove

 SPECIFICATION
 void bcopy(const void *src,void *dest,size_t n);
 Copy n original source bytes to dest, permitting overlap. The C API returns
 void. Source: local Linux man-pages6.9.1,bcopy(3),2024-05-02 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x65d42/global0x75d42,size37 bytes/11 instructions,RET0x75d66.
 Ghidra12.0 PUBLIC,pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original source/dest/count occupy entryESP+4/+8/+12. Declared register widths
 and incoming ABI DF0. Destination avoids the44-byte saved-register/return window
 at entryESP-40; source avoids40 written stack bytes. On the actual backward
 memmove branch only, both copied objects have nonwrapping bounds. No alignment,
 artificial size bound, loop witness or buffer-nonoverlap requirement is imposed.
 Zero count permits NULL source and destination, and self-copy is covered.

 The actual PIC CALL/RET and three pushed arguments are verified, including the
 swapped source/destination order. The actual memmove CALL composes both real
 return sites and its conditional tail transfer to the checked memcpy body.
 Callee frontiers are closed against missing/foreign instructions. Every copied
 byte equals the original source. Exact final memory records saved BX, PIC return,
 copied count/source/dest, memmove return and SI/DI saves, followed by original-
 source copying in the selected direction. Reads outside the destination equal
 this exact stack snapshot. The original return address, full ABI/permission
 frame, DF0 and ESP pop are preserved. This binary also leaves dest in EAX;
 that machine-level fact does not impose a return value on the void C API.
 Partial correctness for arbitrary containing programs; no termination or
 concrete memory-access safety claim. Lifter/instruction semantics are trusted.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_deep_stack i386_binary_call i386_unary_call i386_calls i386_memory_copy memcpy_i386 memmove_i386 memmove_support memmove_proof i386_memory_move pc_thunk_bx_i386 i386_zero_call.
From Picinae.coqettu.codex.x86 Require Import i386_memory_move_call bcopy_i386 bcopy_support bcopy_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem bcopy_correct_local:forall s0 (PRE0:bcopy_pre s0) t xs (ENTRY:startof t xs=(Addr 0x75d42,s0)),
 satisfies_all bcopy_linked (bcopy_invs s0) bcopy_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x75d42,s0)) by (rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact (proj1 PRE0)|apply bcopy_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   + subst s;repeat x86_step;unfold bcopy_frame,unary_frame,unary_m1,save_ebx_memory;psimpl.
     repeat split;try reflexivity;exact (proj1 (proj2 PRE0)).
   + destruct PRE as [(MEM & SP & SI & DI & BP & RD & WR) DF].
     repeat x86_step;unfold bcopy_frame,unary_frame,bcopy_m2,unary_m2,unary_m1,save_ebx_memory;psimpl.
     repeat split;first[assumption|reflexivity].
   + destruct PRE as [[(MEM & SP & SI & DI & BP & RD & WR) DF] BX].
     repeat x86_step;unfold bcopy_frame,unary_frame,bcopy_m5,bcopy_m4,bcopy_m3;psimpl.
     rewrite !bcopy_m2_outer by (clear;lia);fold (cdecl_arg s0) (binary_arg2 s0) (memory_copy_count s0).
     repeat split;first[assumption|reflexivity].
   + destruct PRE as [F BX];ISA_invseek.
     eapply models_after_steps with (t1:=nil);[exact MDL|apply bcopy_linked_welltyped|].
     intro CMDL;apply bcopy_memmove_call;[exact PRE0|exact CMDL| |].
     * destruct F as [(MEM & SP & SI & DI & BP & RD & WR) DF].
       unfold bcopy_frame,unary_frame,bcopy_entry;psimpl;rewrite MEM,SP;psimpl.
       repeat split;first[assumption|reflexivity].
     * psimpl;exact BX.
   + destruct PRE as [[(MEM & SP & SI & DI & BP & RD & WR) DF] [BX AX]].
     pose proof (bcopy_endmem_bx s0 PRE0) as SAVED.
     pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
     repeat x86_step;unfold bcopy_post,cdecl_leaf_post,cdecl_leaf_frame,bcopy_reference;psimpl.
     rewrite SAVED;try rewrite (N.mod_small _ _ SPB);fold (memory_copy_count s0).
     repeat split;first[assumption|reflexivity].
Qed.
Theorem bcopy_correct:forall prog (EXT:prog_subset bcopy_linked prog) s0 (PRE0:bcopy_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x75d42,s0)),satisfies_all prog (bcopy_invs s0) bcopy_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold bcopy_invs,bcopy_linked,updateall2,updateall,bcopy_i386,pc_thunk_bx_i386,memmove_linked,memmove_i386,memcpy_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply bcopy_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem bcopy_returns:forall prog (EXT:prog_subset bcopy_linked prog) s0 (PRE0:bcopy_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x75d66,s)=(Addr 0x75d42,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x75d66,s)::t)) (UT:unterminated bcopy_exit t),
 cdecl_returned (bcopy_reference s0) (binary_arg2 s0) x s' /\
 bcopy_contents s0 (s' V_MEM32) /\s' R_DF=0 /\x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (bcopy_correct prog EXT s0 PRE0 t (Addr 0x75d66,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (bcopy_post s0 s) in INV;destruct INV as [POST DF].
 assert (LOOK:prog s 0x75d66=Some (1,i386_ret)) by (apply EXT;apply bcopy_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x75d66 _ _ s x s' LOOK POST STEP) as RETURN;split;[exact RETURN|]. split.
 - pose proof (proj1 (proj2 (proj2 (proj2 RETURN)))) as MM;unfold bcopy_reference in MM;simpl_stores in MM.
   rewrite MM;apply bcopy_contents_result.
 - split;[exact (zero_ret_step_df prog 0x75d66 s x s' LOOK DF STEP)|].
   pose proof (proj1 RETURN) as PC;unfold bcopy_reference in PC;simpl_stores in PC.
   rewrite(bcopy_endmem_ra s0 PRE0)in PC;exact PC.
Qed.
