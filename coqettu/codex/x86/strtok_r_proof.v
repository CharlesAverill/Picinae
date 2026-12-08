(* strtok_r -- musl i386, original tokens and caller-owned continuation word

 SPECIFICATION
 char *strtok_r(char *str,const char *delim,char **saveptr);
 Non-NULL str starts a stream, NULL resumes the original *saveptr. Skip leading
 delimiters and return the next nonempty token; replace its following delimiter
 with NUL and save the next byte, or clear *saveptr at exhaustion. Delimiters may
 change between calls and separate save words support interleaved streams.
 Source: local strtok(3),Linux man-pages6.9.1,2024-06-16 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6,coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x664ae/global0x764ae,size128 bytes/45 instructions,RET0x76507.
 Ghidra12.0 PUBLIC,pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original str/delim/saveptr at ESP+4/+8/+12; modeled register widths. The original
 saveptr cell avoids the144-byte local write frame and16 bytes above it. If the
 selected original input (str or original *saveptr) is nonzero: incoming DF0,
 original input4-byte prefix reads avoid that160-byte window and original
 delimiter bytes avoid the144-byte frame. No caller length, delimiter size,
 token/stop witness, alignment or artificial count bound. Inactive NULL
 continuation permits NULL delim and arbitrary typed DF, and does not update
 *saveptr. Incoming non-NULL str ignores the old saved word.

 The actual PIC, strspn and strcspn CALL/RET paths compose checked implementations,
 closing callee frontiers against missing/foreign instructions. Execution derives
 skipped delimiters and the first original token stop. Extra actual loads of the
 original third argument are justified through the caller/scanner memory frames.
 Exact conditional NUL then saved-word stores retain aliases in the machine
 model. Reads outside the local frame and these stores are unchanged. Saved
 SI/BX, full ABI/permission frame, DF, original return address and ESP pop are
 proved. Pointer arithmetic is modular. Partial correctness for arbitrary
 containing linked programs; no termination or concrete access-safety claim.
 Lifter and instruction semantics remain trusted inputs.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_termios_speed i386_binary_call i386_accept_span i386_span_outer strspn_i386 strcspn_support strcspn_i386 memset_i386 strchrnul_i386 strchrnul_support strlen_i386 pc_thunk_bx_i386.

From Picinae.coqettu.codex.x86 Require Import i386_token_span.
From Picinae.coqettu.codex.x86 Require Import strtok_r_i386 strtok_r_memory strtok_r_second_memory strtok_r_result strtok_r_support strtok_r_second_return strtok_r_accept_call strtok_r_reject_call strtok_r_initial strtok_r_scan_paths strtok_r_finish.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem strtok_r_correct_local:forall s0 (PRE0:strtok_r_pre s0) t xs (ENTRY:startof t xs=(Addr 0x764ae,s0)),
 satisfies_all strtok_r_linked (strtok_r_invs s0) strtok_r_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x764ae,s0)) by (rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact (proj1 PRE0)|apply strtok_r_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   all: try solve [subst s;apply strtok_r_entry_segment].
   all: try solve [eauto using strtok_r_pic_segment,strtok_r_resume_segment,
    strtok_r_skip_segment,strtok_r_second_args_segment,strtok_r_reject_segment,strtok_r_output_segment,strtok_r_restore_segment].
   all: destruct PRE as [F H];eauto using strtok_r_setup_segment,strtok_r_args_segment,strtok_r_accept_segment.
Qed.
Theorem strtok_r_correct:forall prog (EXT:prog_subset strtok_r_linked prog) s0 (PRE0:strtok_r_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x764ae,s0)),satisfies_all prog (strtok_r_invs s0) strtok_r_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold strtok_r_invs,strtok_r_linked,strtok_r_scanners,strcspn_linked,strchrnul_linked,updateall2,updateall,strtok_r_i386,strspn_i386,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply strtok_r_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem strtok_r_returns:forall prog (EXT:prog_subset strtok_r_linked prog) s0 (PRE0:strtok_r_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x76507,s)=(Addr 0x764ae,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x76507,s)::t)) (UT:unterminated strtok_r_exit t),
 exists m ret,strtok_r_result s0 ret m /\cdecl_returned (s0[V_MEM32:=m]) ret x s' /\s' R_DF=s0 R_DF /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (strtok_r_correct prog EXT s0 PRE0 t (Addr 0x76507,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (strtok_r_post s0 s) in INV;destruct INV as (ret & POST & DF & RESULT).
 assert (LOOK:prog s 0x76507=Some (1,i386_ret)) by (apply EXT;apply strtok_r_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x76507 _ _ s x s' LOOK POST STEP) as RETURN.
 exists (s V_MEM32),ret;split;[exact RESULT|];split;[exact RETURN|];split.
 - rewrite (termios_return_df prog 0x76507 s x s' LOOK STEP);exact DF.
 - pose proof (proj1 RETURN) as PC;simpl_stores in PC;rewrite (strtok_r_result_original_ra s0 ret (s V_MEM32) PRE0 RESULT) in PC;exact PC.
Qed.
