(* cfsetspeed -- musl i386, both encoded terminal speeds

 SPECIFICATION
 int cfsetspeed(struct termios *termios_p,speed_t speed);
 Set output speed to the encoded speed and input speed to0 (use output rate).
 Return0 on success, or-1 and errno=EINVAL for unsupported encodings. Source:
 local termios(3), Linux man-pages6.9.1,2024-05-02 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x66d09/global0x76d09,RET0x76d34,image base0x10000,23 instructions.
 Ghidra12.0 PUBLIC, pinned Codex strict lifter and reviewed GS-base alias adapter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Pointer/speed at original ESP+4/+8; every32-bit speed and flag pattern. Valid
 encoding iff speed & 0xffffeff0=0. Actual PIC/cfsetospeed CALL/RET, then only on
 success actual cfsetispeed(...,0) CALL/RET. Exact memory includes5 first-call
 stack stores, conditional nested errno CALL/22 store, or local0/copy/second-call
 stack stores and both flag updates. Return0 or0xffffffff. Valid flag cell avoids
80 bytes at ESP-64, protecting args/locals/saved BX/original RA. Invalid GS:0
 avoids64 nested write bytes; errno cell avoids80 stack/argument bytes. No speed
 validity or errno-pointer witness. Invalid speed permits NULL termios. Preserve
 all ABI registers/permissions, DF for every typed value, original RA/RET pop.
 Partial correctness in any containing linked program; no termination claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_termios_speed cfsetspeed_i386 cfsetspeed_memory cfsetspeed_support cfsetspeed_initial cfsetspeed_finish.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem cfsetspeed_correct_local:forall s0 (PRE0:cfsetspeed_pre s0) t xs (ENTRY0:startof t xs=(Addr 0x76d09,s0)),
 satisfies_all cfsetspeed_linked (cfsetspeed_invs s0) cfsetspeed_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY0;apply prove_invs.
 - simpl;rewrite ENTRY0;x86_step;reflexivity.
 - intros t1 a s t2 UT SPL PRE.
   assert (START:startof t1 (Addr a,s)=(Addr 0x76d09,s0)) by (rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY0).
   eapply models_at_invariant;[exact (proj1 PRE0)|apply cfsetspeed_linked_welltyped|exact START|].
   intro MDL;clear - PRE PRE0 MDL;destruct_inv 32 PRE.
   all: try solve [subst s;apply cfsetspeed_entry_segment].
   all: try solve [eauto using cfsetspeed_first_branch_segment,cfsetspeed_second_setup_segment,cfsetspeed_second_return_segment,cfsetspeed_restore_segment].
   all: try solve [destruct PRE as (F & GS & DF & BX);eauto using cfsetspeed_setup_segment,cfsetspeed_first_call_segment].
   all: try solve [destruct PRE as (F & DF & BX & VALID);eauto using cfsetspeed_second_call_segment].
   all: destruct PRE as (F & GS & DF);eauto using cfsetspeed_pic_segment.
Qed.
Theorem cfsetspeed_correct:forall prog (EXT:prog_subset cfsetspeed_linked prog) s0 (PRE0:cfsetspeed_pre s0) t xs
 (ENTRY0:startof t xs=(Addr 0x76d09,s0)),satisfies_all prog (cfsetspeed_invs s0) cfsetspeed_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY0;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold cfsetspeed_invs,cfsetspeed_linked,updateall2,updateall,cfsetspeed_i386,cfsetispeed_i386.cfsetispeed_i386,cfsetospeed_i386.cfsetospeed_i386,__errno_location_i386.__errno_location_i386,cfsetispeed_support.cfsetispeed_linked,cfsetospeed_support.cfsetospeed_linked,pc_thunk_bx_i386 in *.
   destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply cfsetspeed_correct_local;[exact PRE0|rewrite START;exact ENTRY0].
Qed.
Theorem cfsetspeed_returns:forall prog (EXT:prog_subset cfsetspeed_linked prog) s0 (PRE0:cfsetspeed_pre s0) t s x s'
 (ENTRY0:startof t (Addr 0x76d34,s)=(Addr 0x76d09,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x76d34,s)::t)) (UT:unterminated cfsetspeed_exit t),
 cdecl_returned (s0[V_MEM32:=cfsetspeed_memory s0]) (termios_result s0) x s' /\s' R_DF=s0 R_DF /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY0 XP UT.
 pose proof (cfsetspeed_correct prog EXT s0 PRE0 t (Addr 0x76d34,s) ENTRY0) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
 change (cfsetspeed_post s0 s) in INV;destruct INV as [POST DF].
 assert (LOOK:prog s 0x76d34=Some (1,i386_ret)) by (apply EXT;apply cfsetspeed_linked_caller;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x76d34 _ _ s x s' LOOK POST STEP) as RETURN.
 split;[exact RETURN|];split.
 - rewrite (termios_return_df prog 0x76d34 s x s' LOOK STEP);exact DF.
 - pose proof (proj1 RETURN) as PC;simpl_stores in PC;rewrite (cfsetspeed_return_address s0 PRE0) in PC;exact PC.
Qed.
