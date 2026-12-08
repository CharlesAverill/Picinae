(* strspn -- musl i386, original first nonmember prefix length

 SPECIFICATION
 size_t strspn(const char *s,const char *accept);
 Return the initial input length consisting entirely of nonzero accept members.
 Source: local strspn(3), Linux man-pages6.9.1,2024-05-02 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x2f5c0/global0x3f5c0,RET0x3f630,image base0x10000,54 instructions.
 Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Input/accept at original ESP+4/+8; declared register widths. Original accept
 bytes through each nonzero prefix avoid40 local write bytes. Only when accept
 is nonempty, original input bytes through each nonzero prefix avoid that frame.
 No caller length, accept-set size, stop witness, alignment or DF0 assumption.
 Actual inline two-word clear loop builds the32-byte table; empty and singleton
 paths and the general insertion/lookup loop are covered. Execution derives the
 first original nonmember/NUL and its32-bit bound. Empty accept permits NULL
 input. EAX returns the exact count, memory outside40 stack bytes survives, saved
 SI/BX, all ABI registers/permissions and every typed DF value survive, and RET
 pops the original return word. Partial correctness in any containing program;
 no termination or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_termios_speed i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import strspn_i386 i386_accept_span i386_accept_stack strspn_support
 strspn_paths_initial strspn_paths_clear strspn_paths_branch strspn_paths_table strspn_paths_scan strspn_paths_single strspn_paths_return.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem strspn_correct_local:forall s0 (PRE0:accept_span_pre s0) t xs (ENTRY:startof t xs=(Addr 0x3f5c0,s0)),
 satisfies_all strspn_i386 (strspn_invs s0) strspn_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - simpl;rewrite ENTRY;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE;clear - PRE PRE0;destruct_inv 32 PRE.
   all: try solve [subst s;apply strspn_entry_segment].
   all: try solve [apply strspn_clear_setup_segment;[exact (proj1 PRE0)|exact PRE]].
   all: eauto using strspn_clear_loop_segment,strspn_empty_branch_segment,strspn_nonempty_branch_segment,
    strspn_build_load_segment,strspn_insert_segment,strspn_scan_setup_segment,strspn_scan_load_segment,strspn_scan_bit_segment,
    strspn_single_setup_segment,strspn_single_load_segment,strspn_single_advance_segment,strspn_count_segment,strspn_restore_segment.
Qed.
Theorem strspn_correct:forall prog (EXT:prog_subset strspn_i386 prog) s0 (PRE0:accept_span_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x3f5c0,s0)),satisfies_all prog (strspn_invs s0) strspn_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold strspn_invs,strspn_i386 in *;destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply strspn_correct_local;[exact PRE0|rewrite START;exact ENTRY].
Qed.
Theorem strspn_returns:forall prog (EXT:prog_subset strspn_i386 prog) s0 (PRE0:accept_span_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x3f630,s)=(Addr 0x3f5c0,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x3f630,s)::t)) (UT:unterminated strspn_exit t),
 exists m k,accept_span_stop (s0 V_MEM32) (cdecl_arg s0) (binary_arg2 s0) k /\k<2^32 /\accept_span_memory_frame s0 m /\
 cdecl_returned (s0[V_MEM32:=m]) k x s' /\s' R_DF=s0 R_DF /\x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (strspn_correct prog EXT s0 PRE0 t (Addr 0x3f630,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (strspn_post s0 s) in INV;destruct INV as (k & MF & POST & DF & STOP).
 assert (LOOK:prog s 0x3f630=Some (1,i386_ret)) by (apply EXT;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x3f630 _ _ s x s' LOOK POST STEP) as RETURN.
 exists (s V_MEM32),k;split;[exact STOP|];split;[exact (accept_span_stop_bound _ _ _ _ STOP)|];split;[exact MF|];split;[exact RETURN|];split.
 - rewrite (termios_return_df prog 0x3f630 s x s' LOOK STEP);exact DF.
 - pose proof (proj1 RETURN) as PC;simpl_stores in PC;pose proof (accept_span_above_read s0 (s V_MEM32) 0 MF ltac:(clear;lia)) as RA;rewrite N.add_0_l in RA;rewrite RA in PC;exact PC.
Qed.
