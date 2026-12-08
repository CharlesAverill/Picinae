(* strcat -- musl i386, original string append through checked strlen/strcpy

 SPECIFICATION
 char *strcat(char *restrict dst,const char *restrict src);
 Append the original source after the original destination prefix, replacing
 its NUL, and return the original destination. Source: local strcpy/stpcpy/
 strcat(3), Linux man-pages6.9.1,2024-06-15 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x6602e/global0x7602e,RET0x7605d,image base0x10000,19 instructions.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original destination/source arguments at ESP+4/+8; declared register widths.
 Original destination word reads through each nonzero prefix avoid72 stack
 write bytes. For each original destination firstNUL and source nonzero prefix,
 the complete appended destination avoids the88-byte stack/argument window;
 source4-byte reads avoid72 stack bytes and preceding append writes. These are
 conditional memory separation predicates, never caller-supplied lengths or
 stop witnesses. No alignment, DF0 or artificial size restriction. Actual PIC,
 strlen and strcpy/stpcpy CALL/RET composition derives both original firstNUL
 indices. Final memory is the exact nested call/register-save stack snapshot
 and frozen-source append with its terminating NUL. Original destination prefix
 is preserved; appended bytes equal original source; EAX is original dst. Full
 ABI/register/access permissions, typedDF and originalRA survive.32-bit modular
 addresses. Partial correctness in any containing linked program; no termination
 or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_termios_speed i386_binary_call i386_strings strlen_i386 pc_thunk_bx_i386 strcpy_i386 stpcpy_i386 strcpy_support.
From Picinae.coqettu.codex.x86 Require Import strcat_i386 i386_append_memory strcat_memory strcat_copy_transport strcat_support strcat_length_call strcat_copy_call strcat_paths.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem strcat_correct_local:forall s0 (PRE0:append_pre s0) t xs (ENTRY:startof t xs=(Addr 0x7602e,s0)),
 satisfies_all strcat_linked (strcat_invs s0) strcat_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x7602e,s0)) by (rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact (proj1 PRE0)|apply strcat_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   all: try solve [subst s;apply strcat_entry_segment].
   all: try solve [eauto using strcat_pic_segment,strcat_length_segment,strcat_copy_setup_segment,strcat_copy_segment,strcat_restore_segment].
   all: destruct PRE as [F H];apply strcat_setup_segment;assumption.
Qed.
Theorem strcat_correct:forall prog (EXT:prog_subset strcat_linked prog) s0 (PRE0:append_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x7602e,s0)),satisfies_all prog (strcat_invs s0) strcat_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold strcat_invs,strcat_linked,strcat_children,strcpy_linked,updateall2,updateall,strcat_i386,pc_thunk_bx_i386,strlen_i386,strcpy_i386,stpcpy_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply strcat_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem strcat_returns:forall prog (EXT:prog_subset strcat_linked prog) s0 (PRE0:append_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x7605d,s)=(Addr 0x7602e,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x7605d,s)::t)) (UT:unterminated strcat_exit t),
 exists d k,first_nul (s0 V_MEM32) (cdecl_arg s0) d /\first_nul (s0 V_MEM32) (binary_arg2 s0) k /\
 append_contents s0 d k (s' V_MEM32) /\cdecl_returned (s0[V_MEM32:=strcat_endmem s0 d k]) (cdecl_arg s0) x s' /\
 s' R_DF=s0 R_DF /\x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (strcat_correct prog EXT s0 PRE0 t (Addr 0x7605d,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (strcat_post s0 s) in INV;destruct INV as (d & k & FIRST & SOURCE & POST & DF).
 assert (LOOK:prog s 0x7605d=Some (1,i386_ret)) by (apply EXT;apply strcat_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x7605d _ _ s x s' LOOK POST STEP) as RETURN.
 exists d,k;split;[exact FIRST|];split;[exact SOURCE|];split.
 - rewrite (proj1 (proj2 (proj2 (proj2 RETURN))));simpl_stores;apply strcat_contents;[exact PRE0|exact FIRST|exact (proj1 (proj2 SOURCE))].
 - split;[exact RETURN|];split.
   + rewrite (termios_return_df prog 0x7605d s x s' LOOK STEP);exact DF.
   + pose proof (proj1 RETURN) as PC;simpl_stores in PC;pose proof (strcat_endmem_above s0 d k 0 PRE0 FIRST (proj1 (proj2 SOURCE)) ltac:(clear;lia)) as RA.
     rewrite N.add_0_l in RA;rewrite RA in PC;exact PC.
Qed.
