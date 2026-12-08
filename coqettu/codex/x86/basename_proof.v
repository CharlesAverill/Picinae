(* basename -- musl i386, original final path component and trailing-slash trim

 SPECIFICATION
 char *basename(char *path);
 Ignore trailing slashes, retain a single slash for an all-slash path, and
 return the component after the last remaining separator. NULL/empty returns
 the static dot string. Source: local basename/dirname(3), Linux
 man-pages6.9.1,2024-06-15 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x36780/global0x46780,RET0x467a6,image base0x10000,35 instructions.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original path atESP+4; declared register widths. For nonNULL input, original
 word reads through each nonzero prefix avoid the48-byte stack/argument window
 atESP-32. No caller length, stop witness, alignment orDF0 condition. Actual
 PIC/strlen CALL/RET and idempotent original-argument re-store derive the first
 originalNUL. Backwards loops remove precisely the trailing slash interval,
 preserve all preceding bytes and return the last original component; an
 all-slash input retains its first slash. Nonempty returned components have a
 proved current firstNUL. NULL/empty returns exact pointer0xb311a (ELF.rodata
 VA0xa311a bytes2e00); the general machine-state contract specifies the pointer
 rather than imposing immutable static data. Memory outside32 stack bytes and
 the cleared suffix survives; full ABI/permissions/typedDF and originalRA.
 All addresses are32-bit modular. Partial correctness in any containing linked
 program; no termination or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_termios_speed i386_binary_call i386_strings strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import basename_i386 i386_pathname i386_path_stack basename_memory basename_contents basename_support basename_length_call basename_initial basename_trim_paths basename_scan_paths.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem basename_correct_local:forall s0 (PRE0:path_pre s0) t xs (ENTRY:startof t xs=(Addr 0x46780,s0)),
 satisfies_all basename_linked (basename_invs s0) basename_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x46780,s0)) by (rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact (proj1 PRE0)|apply basename_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   all: try solve [subst s;apply basename_entry_segment].
   all: try solve [eauto using basename_pic_segment,basename_length_segment,basename_trim_segment,basename_scan_segment,basename_restore_segment].
   all: destruct PRE as [F H].
   all: try solve [eauto using basename_setup_segment,basename_nonnull_segment].
   all: destruct H as [NZ BYTE];eauto using basename_args_segment,basename_call_segment.
Qed.
Theorem basename_correct:forall prog (EXT:prog_subset basename_linked prog) s0 (PRE0:path_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x46780,s0)),satisfies_all prog (basename_invs s0) basename_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold basename_invs,basename_linked,updateall2,updateall,basename_i386,pc_thunk_bx_i386,strlen_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply basename_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem basename_returns:forall prog (EXT:prog_subset basename_linked prog) s0 (PRE0:path_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x467a6,s)=(Addr 0x46780,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x467a6,s)::t)) (UT:unterminated basename_exit t),
 exists m ret,basename_result s0 ret m /\cdecl_returned (s0[V_MEM32:=m]) ret x s' /\s' R_DF=s0 R_DF /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (basename_correct prog EXT s0 PRE0 t (Addr 0x467a6,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (basename_post s0 s) in INV;destruct INV as (ret & POST & DF & RESULT).
 assert (LOOK:prog s 0x467a6=Some (1,i386_ret)) by (apply EXT;apply basename_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x467a6 _ _ s x s' LOOK POST STEP) as RETURN.
 exists (s V_MEM32),ret;split;[exact RESULT|];split;[exact RETURN|];split.
 - rewrite (termios_return_df prog 0x467a6 s x s' LOOK STEP);exact DF.
 - pose proof (proj1 RETURN) as PC;simpl_stores in PC;rewrite (basename_result_ra s0 ret (s V_MEM32) PRE0 RESULT) in PC;exact PC.
Qed.
