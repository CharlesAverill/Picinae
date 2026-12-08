(* strpbrk -- musl i386, original first accept-member pointer

 SPECIFICATION
 char *strpbrk(const char *s,const char *accept);
 Locate the first input byte belonging to accept; return its pointer, or NULL
 if the original input NUL is reached first. Source: local strpbrk(3), Linux
 man-pages6.9.1,2024-05-02 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x66385/global0x76385,RET0x763b1,image base0x10000,16 reachable instructions.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original input/accept pointers at ESP+4/+8, declared register widths and DF0.
 Original input4-byte reads through every nonzero prefix and accept byte reads
 through every nonzero prefix avoid the144-byte nested write frame belowESP.
 No caller length, accept size, stopping witness or alignment restriction.
 Actual PIC and strcspn CALL/RET, including memset and strchrnul/strlen paths,
 determine the first original accept-or-NUL stop. Return original stop pointer
 modulo2^32 when its byte is nonzero, otherwise0. Stop index is execution-derived.
 Outside-frame memory, original reached input/accept bytes, every callee-saved
 register, access permissions and DF0 survive. RET uses the original return
 address and pops4 bytes. Partial correctness in any containing linked program;
 no termination or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_zero_call i386_string_span i386_span_stack strcspn_i386 strcspn_support memset_i386 strchrnul_i386 strchrnul_support strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_span_outer strpbrk_i386 strpbrk_support strpbrk_call strpbrk_paths.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem strpbrk_correct_local:forall s0 (PRE0:strpbrk_pre s0) t xs (ENTRY:startof t xs=(Addr 0x76385,s0)),
 satisfies_all strpbrk_linked (strpbrk_invs s0) strpbrk_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x76385,s0)) by (rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY).
   eapply models_at_invariant;[exact (proj1 PRE0)|apply strpbrk_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   all: try solve [subst s;apply strpbrk_entry_segment;exact PRE0].
   all: try solve [eauto using strpbrk_pic_segment,strpbrk_setup_segment,strpbrk_call_segment,strpbrk_count_segment,strpbrk_restore_segment].
   all: destruct PRE as [F BX];eauto using strpbrk_setup_segment,strpbrk_call_segment.
Qed.
Theorem strpbrk_correct:forall prog (EXT:prog_subset strpbrk_linked prog) s0 (PRE0:strpbrk_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x76385,s0)),satisfies_all prog (strpbrk_invs s0) strpbrk_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold strpbrk_invs,strpbrk_linked,strcspn_linked,strchrnul_linked,updateall2,updateall,strpbrk_i386,strcspn_i386,memset_i386,strchrnul_i386,strlen_i386,pc_thunk_bx_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply strpbrk_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem strpbrk_returns:forall prog (EXT:prog_subset strpbrk_linked prog) s0 (PRE0:strpbrk_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x763b1,s)=(Addr 0x76385,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x763b1,s)::t)) (UT:unterminated strpbrk_exit t),
 exists m value,strpbrk_result s0 value /\span_outer_memory_frame s0 m /\cdecl_returned (s0[V_MEM32:=m]) value x s' /\s' R_DF=0 /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (strpbrk_correct prog EXT s0 PRE0 t (Addr 0x763b1,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (strpbrk_post s0 s) in INV;destruct INV as (MF & FRAME & DF & RESULT).
 assert (LOOK:prog s 0x763b1=Some (1,i386_ret)) by (apply EXT;apply strpbrk_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x763b1 _ _ s x s' LOOK (conj eq_refl FRAME) STEP) as RETURN.
 exists (s V_MEM32),(s R_EAX);split;[exact RESULT|];split;[exact MF|];split;[exact RETURN|];split.
 - exact (zero_ret_step_df prog 0x763b1 s x s' LOOK DF STEP).
 - pose proof (proj1 RETURN) as PC;simpl_stores in PC.
   pose proof (span_outer_above_read s0 (s V_MEM32) 0 MF ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;rewrite RA in PC;exact PC.
Qed.
