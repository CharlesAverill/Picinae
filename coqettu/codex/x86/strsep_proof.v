(* strsep -- musl i386, original first token and updated pointer cell

 SPECIFICATION
 char *strsep(char **restrict stringp,const char *restrict delim);
 Return original *stringp. If NULL, leave the pointer cell and input unchanged.
 Otherwise scan to the first delimiter member or original NUL. A delimiter is
 overwritten with NUL and *stringp advances past it; at original NUL set *stringp
 toNULL. Empty tokens are included. Source: local strsep(3), Linux man-pages6.9.1,
 2024-06-15 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x663e7/global0x763e7,RET0x7642d,image base0x10000,27 instructions.
 Ghidra12.0 PUBLIC, pinned strict Codex global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Pointer-cell/delimiter arguments at ESP+4/+8; declared register widths. Pointer
 cell avoids160 bytes starting atESP-144. On nonNULL original *stringp, DF0 and
 each original input4-byte read through its nonzero prefix avoids that160-byte
 window; original delimiter bytes through their nonzero prefix avoid144 writes.
 No caller length, delimiter size, stop witness or alignment restriction. NULL
 original *stringp needs no delimiter read or DF0. Actual PIC/strcspn CALL/RET,
 including the bitset/memset and strchrnul/strlen paths, derives the original
 first stop. Exact final memory is the144-byte enclosing scanner frame followed
 by conditional NUL and next-pointer stores, in their actual order. Return the
 original *stringp; preserve every ABI register/permission, originalDF and RA.
 All pointer arithmetic is32-bit modular. Partial correctness in any containing
 program; no termination or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_zero_call i386_termios_speed i386_string_span i386_span_stack strcspn_i386 strcspn_support memset_i386 strchrnul_i386 strchrnul_support strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_span_transport strsep_i386 strsep_memory strsep_result strsep_support strsep_call strsep_initial strsep_finish.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem strsep_correct_local:forall s0 (PRE0:strsep_pre s0) t xs (ENTRY:startof t xs=(Addr 0x763e7,s0)),
 satisfies_all strsep_linked (strsep_invs s0) strsep_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x763e7,s0)) by (rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact (proj1 PRE0)|apply strsep_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   all: try solve [subst s;apply strsep_entry_segment].
   all: try solve [eauto using strsep_pic_segment,strsep_output_segment,strsep_restore_segment].
   all: destruct PRE as [F H];eauto using strsep_setup_segment,strsep_args_segment,strsep_call_segment.
Qed.
Theorem strsep_correct:forall prog (EXT:prog_subset strsep_linked prog) s0 (PRE0:strsep_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x763e7,s0)),satisfies_all prog (strsep_invs s0) strsep_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold strsep_invs,strsep_linked,strcspn_linked,strchrnul_linked,updateall2,updateall,strsep_i386,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply strsep_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem strsep_returns:forall prog (EXT:prog_subset strsep_linked prog) s0 (PRE0:strsep_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x7642d,s)=(Addr 0x763e7,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x7642d,s)::t)) (UT:unterminated strsep_exit t),
 exists m,strsep_result s0 m /\cdecl_returned (s0[V_MEM32:=m]) (strsep_input s0) x s' /\s' R_DF=s0 R_DF /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (strsep_correct prog EXT s0 PRE0 t (Addr 0x7642d,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (strsep_post s0 s) in INV;destruct INV as (FRAME & DF & RESULT).
 assert (LOOK:prog s 0x7642d=Some (1,i386_ret)) by (apply EXT;apply strsep_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x7642d _ _ s x s' LOOK FRAME STEP) as RETURN.
 exists (s V_MEM32);split;[exact RESULT|];split;[exact RETURN|];split.
 - rewrite (termios_return_df prog 0x7642d s x s' LOOK STEP);exact DF.
 - pose proof (proj1 RETURN) as PC;simpl_stores in PC;rewrite (strsep_result_original_ra s0 (s V_MEM32) PRE0 RESULT) in PC;exact PC.
Qed.
