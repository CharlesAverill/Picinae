(* strtok -- musl i386, original nonempty tokens and static continuation

 SPECIFICATION
 char *strtok(char *str,const char *delim);
 A non-NULL input restarts tokenization; NULL resumes the saved pointer.
 Skip leading delimiter bytes, return the next nonempty token, replace its
 following delimiter by NUL and save the following pointer, or clear saved
 state when no further token remains. Delimiters may change between calls.
 Source: local strtok(3), Linux man-pages6.9.1,2024-06-16 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x6642e/global0x7642e,RET0x76487,image base0x10000,41 instructions.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Arguments at original ESP+4/+8; declared register widths. The static saved
 pointer word0xb6f98 avoids the144-byte local write frame and16 bytes above it.
 If the selected original input (argument or original saved word) is nonzero,
 DF0, its original4-byte prefix reads avoid that160-byte window, and original
 delimiter bytes avoid the144-byte write frame. No caller length, delimiter
 size, stop witness, alignment or artificial bound. Inactive NULL continuation
 permits a NULL delimiter and arbitrary typedDF. Actual PIC/strspn/strcspn CALLs
 and RETs compose checked callee proofs. Execution derives the skipped original
 delimiter prefix, nonempty original token and first delimiter/NUL stop. Exact
 conditional NUL then saved-word stores describe aliases in the machine model.
 Memory outside the local frame and those output stores is unchanged; saved
 SI/BX, full ABI/permissions/DF and originalRA survive. Pointer arithmetic is
 modular, including saved next pointers. Partial correctness in any containing
 linked program; no termination or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_termios_speed i386_binary_call i386_accept_span i386_span_outer strspn_i386 strcspn_support strcspn_i386 memset_i386 strchrnul_i386 strchrnul_support strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import strtok_i386 i386_token_span strtok_memory strtok_second_memory strtok_result strtok_support strtok_second_return strtok_accept_call strtok_reject_call strtok_initial strtok_scan_paths strtok_finish.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem strtok_correct_local:forall s0 (PRE0:strtok_pre s0) t xs (ENTRY:startof t xs=(Addr 0x7642e,s0)),
 satisfies_all strtok_linked (strtok_invs s0) strtok_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x7642e,s0)) by (rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact (proj1 PRE0)|apply strtok_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   all: try solve [subst s;apply strtok_entry_segment].
   all: try solve [eauto using strtok_pic_segment,strtok_resume_segment,
    strtok_skip_segment,strtok_second_args_segment,strtok_reject_segment,strtok_output_segment,strtok_restore_segment].
   all: destruct PRE as [F H];eauto using strtok_setup_segment,strtok_args_segment,strtok_accept_segment.
Qed.
Theorem strtok_correct:forall prog (EXT:prog_subset strtok_linked prog) s0 (PRE0:strtok_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x7642e,s0)),satisfies_all prog (strtok_invs s0) strtok_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold strtok_invs,strtok_linked,strtok_scanners,strcspn_linked,strchrnul_linked,updateall2,updateall,strtok_i386,strspn_i386,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply strtok_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem strtok_returns:forall prog (EXT:prog_subset strtok_linked prog) s0 (PRE0:strtok_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x76487,s)=(Addr 0x7642e,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x76487,s)::t)) (UT:unterminated strtok_exit t),
 exists m ret,strtok_result s0 ret m /\cdecl_returned (s0[V_MEM32:=m]) ret x s' /\s' R_DF=s0 R_DF /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (strtok_correct prog EXT s0 PRE0 t (Addr 0x76487,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (strtok_post s0 s) in INV;destruct INV as (ret & POST & DF & RESULT).
 assert (LOOK:prog s 0x76487=Some (1,i386_ret)) by (apply EXT;apply strtok_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x76487 _ _ s x s' LOOK POST STEP) as RETURN.
 exists (s V_MEM32),ret;split;[exact RESULT|];split;[exact RETURN|];split.
 - rewrite (termios_return_df prog 0x76487 s x s' LOOK STEP);exact DF.
 - pose proof (proj1 RETURN) as PC;simpl_stores in PC;rewrite (strtok_result_original_ra s0 ret (s V_MEM32) PRE0 RESULT) in PC;exact PC.
Qed.
