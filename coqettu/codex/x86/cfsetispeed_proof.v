(* cfsetispeed -- musl i386 encoded terminal input speed setter

 SPECIFICATION
 int cfsetispeed(struct termios *termios_p,speed_t speed);
 Set the encoded input speed. Return0 on success, or-1 with errno=EINVAL
 for an unsupported encoding. Source: local termios(3), Linux man-pages6.9.1,
 2024-05-02 (paraphrased). Encoding0 for input denotes using the output rate;
 this binary clears the input speed field, rather than copying output bits.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x66cce/global0x76cce,RET0x76cf6,image base0x10000,17 reachable instructions.
 Ghidra12.0 PUBLIC, pinned strict Codex lifter and reviewed GS-base alias adapter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 true / OUTPUT
 Pointer/speed at original ESP+4/+8; all32-bit speed patterns and flag values.
 Accept exactly speed & 0xffffeff0=0. On success update only c_cflag at pointer+8
 with (old & 0xeff0ffff) | (speed <<16), return0 and preserve all other memory. Invalid speed executes
 the actual CALL/RET to __errno_location, resolves original GS:0+28 modulo2^32,
 stores errno22 and returns0xffffffff. Exact error memory includes the nested
 return-address word at ESP-16. Declared register widths; successful flag store
 and error errno store avoid the original return word. On error GS:0 avoids the
 nested return-address store. No assumed speed validity or errno pointer; invalid
 speed permits NULL termios. Full ABI, DF for every typed value and original RET.
 Partial correctness in every containing linked program, no termination claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls.
From Picinae.coqettu.codex.x86 Require Import i386_termios_speed __errno_location_i386 cfsetispeed_i386 cfsetispeed_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem cfsetispeed_correct_local:forall s0 (PRE0:termios_set_pre s0) t xs (ENTRY0:startof t xs=(Addr 0x76cce,s0)),
 satisfies_all cfsetispeed_linked (cfsetispeed_invs s0) cfsetispeed_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY0;apply prove_invs.
 - simpl;rewrite ENTRY0;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE;clear - PRE PRE0;destruct_inv 32 PRE.
   all: try solve [subst s;apply cfsetispeed_initial_segment;exact PRE0].
   all: eauto using cfsetispeed_valid_segment,cfsetispeed_error_segment,cfsetispeed_cleanup_segment.
Qed.
Theorem cfsetispeed_correct:forall prog (EXT:prog_subset cfsetispeed_linked prog) s0 (PRE0:termios_set_pre s0) t xs
 (ENTRY0:startof t xs=(Addr 0x76cce,s0)),satisfies_all prog (cfsetispeed_invs s0) cfsetispeed_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY0;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold cfsetispeed_invs,cfsetispeed_linked,updateall2,updateall,cfsetispeed_i386,__errno_location_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply cfsetispeed_correct_local;[exact PRE0|rewrite START;exact ENTRY0].
Qed.
Theorem cfsetispeed_returns:forall prog (EXT:prog_subset cfsetispeed_linked prog) s0 (PRE0:termios_set_pre s0) t s x s'
 (ENTRY0:startof t (Addr 0x76cf6,s)=(Addr 0x76cce,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x76cf6,s)::t)) (UT:unterminated cfsetispeed_exit t),
 cdecl_returned (s0[V_MEM32:=termios_endmem true s0 0x76cfc]) (termios_result s0) x s' /\s' R_DF=s0 R_DF /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY0 XP UT.
 pose proof (cfsetispeed_correct prog EXT s0 PRE0 t (Addr 0x76cf6,s) ENTRY0) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (termios_post true s0 0x76cfc s) in INV;destruct INV as [POST DF].
 assert (LOOK:prog s 0x76cf6=Some (1,i386_ret)) by (apply EXT;apply cfsetispeed_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x76cf6 _ _ s x s' LOOK POST STEP) as RETURN.
 split;[exact RETURN|];split.
 - rewrite (termios_return_df prog 0x76cf6 s x s' LOOK STEP);exact DF.
 - pose proof (proj1 RETURN) as PC;simpl_stores in PC;rewrite (termios_endmem_return_address true s0 0x76cfc PRE0) in PC;exact PC.
Qed.
