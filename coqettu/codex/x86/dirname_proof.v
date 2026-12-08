(* dirname -- musl i386, original directory prefix and exact separator store

 SPECIFICATION
 char *dirname(char *path);
 Ignore trailing slashes and return the directory preceding the last component,
 excluding its adjacent separator run. NULL/empty or no directory returns the
 static dot string; a root/all-slash directory returns the static slash string.
 Source: local basename/dirname(3), Linux man-pages6.9.1,2024-06-15 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x36800/global0x46800,RET0x46826,image base0x10000,42 instructions.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Path at originalESP+4; declared register widths. NonNULL original path word
 reads through each nonzero prefix avoid48 stack/argument bytes fromESP-32.
 No caller length, stop witness, alignment orDF0 premise. Actual PIC/strlen
 CALL/RET derives original firstNUL; original argument re-store is idempotent.
 All three backwards scans use original slash/component/run predicates. Static
 returns preserve the exact nested stack seed and all path bytes. The input
 return has exactly one NUL at the start of the final adjacent separator run,
 preserving its original directory prefix. Retain full ABI/permissions/typedDF
 and originalRA. Static return addresses are0xb311a(DOT) and0xb36a2(SLASH), whose
 exact ELF bytes are2e00/2f00; arbitrary machine states are specified by pointer
 rather than assuming immutable static contents.32-bit modular addresses.
 Partial correctness in any containing linked program; no termination or
 concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_termios_speed i386_binary_call i386_strings strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import dirname_i386 i386_pathname i386_path_stack i386_directory_span dirname_memory dirname_result dirname_support dirname_length_call dirname_initial dirname_trailing_paths dirname_component_paths dirname_run_paths.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem dirname_correct_local:forall s0 (PRE0:path_pre s0) t xs (ENTRY:startof t xs=(Addr 0x46800,s0)),
 satisfies_all dirname_linked (dirname_invs s0) dirname_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x46800,s0)) by (rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact (proj1 PRE0)|apply dirname_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   all: try solve [subst s;apply dirname_entry_segment].
   all: try solve [eauto using dirname_pic_segment,dirname_length_segment,dirname_trailing_segment,dirname_trailing_slash_segment,dirname_component_segment,dirname_run_segment,dirname_run_slash_segment,dirname_cut_segment,dirname_restore_segment].
   all: destruct PRE as [F H].
   all: try solve [eauto using dirname_setup_segment,dirname_nonnull_segment].
   all: destruct H as [NZ BYTE];eauto using dirname_args_segment,dirname_call_segment.
Qed.
Theorem dirname_correct:forall prog (EXT:prog_subset dirname_linked prog) s0 (PRE0:path_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x46800,s0)),satisfies_all prog (dirname_invs s0) dirname_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold dirname_invs,dirname_linked,updateall2,updateall,dirname_i386,pc_thunk_bx_i386,strlen_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply dirname_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem dirname_returns:forall prog (EXT:prog_subset dirname_linked prog) s0 (PRE0:path_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x46826,s)=(Addr 0x46800,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x46826,s)::t)) (UT:unterminated dirname_exit t),
 exists m ret,dirname_result s0 ret m /\cdecl_returned (s0[V_MEM32:=m]) ret x s' /\s' R_DF=s0 R_DF /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (dirname_correct prog EXT s0 PRE0 t (Addr 0x46826,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (dirname_post s0 s) in INV;destruct INV as (ret & POST & DF & RESULT).
 assert (LOOK:prog s 0x46826=Some (1,i386_ret)) by (apply EXT;apply dirname_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x46826 _ _ s x s' LOOK POST STEP) as RETURN.
 exists (s V_MEM32),ret;split;[exact RESULT|];split;[exact RETURN|];split.
 - rewrite (termios_return_df prog 0x46826 s x s' LOOK STEP);exact DF.
 - pose proof (proj1 RETURN) as PC;simpl_stores in PC;rewrite (dirname_result_ra s0 ret (s V_MEM32) PRE0 RESULT) in PC;exact PC.
Qed.
