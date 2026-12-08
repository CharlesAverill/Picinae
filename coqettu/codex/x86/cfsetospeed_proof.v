(* cfsetospeed -- musl i386 encoded terminal output speed setter

 SPECIFICATION
 int cfsetospeed(struct termios *termios_p,speed_t speed);
 Set the encoded output speed. Return0 on success, or-1 with errno=EINVAL
 for an unsupported encoding. Source: local termios(3), Linux man-pages6.9.1,
 2024-05-02 (paraphrased). Encoding0 for input denotes using the output rate;
 this binary clears the input speed field, rather than copying output bits.

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x66c96/global0x76c96,RET0x76cbb,image base0x10000,16 reachable instructions.
 Ghidra12.0 PUBLIC, pinned strict Codex lifter and reviewed GS-base alias adapter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 false / OUTPUT
 Pointer/speed at original ESP+4/+8; all32-bit speed patterns and flag values.
 Accept exactly speed & 0xffffeff0=0. On success update only c_cflag at pointer+8
 with (old & 0xffffeff0) | speed, return0 and preserve all other memory. Invalid speed executes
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
From Picinae.coqettu.codex.x86 Require Import i386_termios_speed __errno_location_i386 cfsetospeed_i386 cfsetospeed_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem cfsetospeed_correct_local:forall s0 (PRE0:termios_set_pre s0) t xs (ENTRY0:startof t xs=(Addr 0x76c96,s0)),
 satisfies_all cfsetospeed_linked (cfsetospeed_invs s0) cfsetospeed_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY0;apply prove_invs.
 - simpl;rewrite ENTRY0;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE;clear - PRE PRE0;destruct_inv 32 PRE.
   all: try solve [subst s;apply cfsetospeed_initial_segment;exact PRE0].
   all: eauto using cfsetospeed_valid_segment,cfsetospeed_error_segment,cfsetospeed_cleanup_segment.
Qed.
Theorem cfsetospeed_correct:forall prog (EXT:prog_subset cfsetospeed_linked prog) s0 (PRE0:termios_set_pre s0) t xs
 (ENTRY0:startof t xs=(Addr 0x76c96,s0)),satisfies_all prog (cfsetospeed_invs s0) cfsetospeed_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY0;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold cfsetospeed_invs,cfsetospeed_linked,updateall2,updateall,cfsetospeed_i386,__errno_location_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply cfsetospeed_correct_local;[exact PRE0|rewrite START;exact ENTRY0].
Qed.
Theorem cfsetospeed_returns:forall prog (EXT:prog_subset cfsetospeed_linked prog) s0 (PRE0:termios_set_pre s0) t s x s'
 (ENTRY0:startof t (Addr 0x76cbb,s)=(Addr 0x76c96,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x76cbb,s)::t)) (UT:unterminated cfsetospeed_exit t),
 cdecl_returned (s0[V_MEM32:=termios_endmem false s0 0x76cc1]) (termios_result s0) x s' /\s' R_DF=s0 R_DF /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY0 XP UT.
 pose proof (cfsetospeed_correct prog EXT s0 PRE0 t (Addr 0x76cbb,s) ENTRY0) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (termios_post false s0 0x76cc1 s) in INV;destruct INV as [POST DF].
 assert (LOOK:prog s 0x76cbb=Some (1,i386_ret)) by (apply EXT;apply cfsetospeed_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x76cbb _ _ s x s' LOOK POST STEP) as RETURN.
 split;[exact RETURN|];split.
 - rewrite (termios_return_df prog 0x76cbb s x s' LOOK STEP);exact DF.
 - pose proof (proj1 RETURN) as PC;simpl_stores in PC;rewrite (termios_endmem_return_address false s0 0x76cc1 PRE0) in PC;exact PC.
Qed.
