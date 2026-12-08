(* longjmp -- musl i386, exact original-environment nonlocal transfer

 SPECIFICATION
 void longjmp(jmp_buf env,int value);
 Restore the saved environment and transfer to its saved instruction pointer,
 using value as the apparent setjmp result, with zero replaced by one.
 Source: local setjmp(3), Linux man-pages6.9.1,2024-06-16 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x5e814/global0x6e814,indirectJMP0x6e82f,image base0x10000,10 instructions.
 ELF longjmp/_longjmp aliases have size0; exact30 instruction bytes pinned.
 Ghidra12.0 PUBLIC, frozen strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original env/value atESP+4/+8. Original six-word environment supplies restored
 BX/SI/DI/BP/SP and targetIP; no caller target or precomputed value witness.
 All value representations and buffer alignments; actual CMP/ADCAL normalizes
 zero. Memory, ECX, DF and permissions survive, DX holds original env pointer.
 The final indirectJMP transfers to original env[5], with SP exactly env[4];
 no additional stack pop. The historical public suffix _returns names this
 post-transfer theorem for the audit inventory, not an ordinary ABI return.
 Partial correctness in every containing program; no assertion of a concrete
 buffer's accessibility or a later continuation's behavior.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import longjmp_i386 i386_nonlocal longjmp_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition longjmp_jump:stmt:=
 Move (V_TEMP 0x3300) (BinOp OP_PLUS (Var R_EDX) (Word 0x14 32)) $;
 Move (V_TEMP 0xb900) (Load (Var V_MEM32) (Var (V_TEMP 0x3300)) LittleE 4) $;
 Jmp (Var (V_TEMP 0xb900)).
Lemma longjmp_jump_step:forall prog s0 s x s',
 prog s 0x6e82f=Some (3,longjmp_jump) ->longjmp_state s0 s ->
 can_step prog ((x,s'),(Addr 0x6e82f,s)) ->longjmp_transferred s0 x s'.
Proof.
 intros prog s0 s x s' LOOK POST STEP;inversion STEP;subst.
 rewrite LOOK in LU;injection LU as SZ CODE;subst sz q.
 unfold longjmp_jump in XS;step_stmt XS;psimpl in XS.
 destruct XS as [[STORE JUMP] ACC];rewrite STORE,JUMP.
 unfold longjmp_transferred;psimpl;elimstore;psimpl;split;[exact POST|].
 unfold longjmp_state in POST;destruct POST as (MEM & AX & DX & REST).
 unfold jumpbuf_word;rewrite MEM,DX;cbn [exitof];rewrite N.add_comm;reflexivity.
Qed.
Theorem longjmp_correct_local:forall s0 t xs (ENTRY:startof t xs=(Addr 0x6e814,s0)),
 satisfies_all longjmp_i386 (longjmp_invs s0) longjmp_exit (xs::t).
Proof.
 intros s0 t xs ENTRY;apply prove_invs.
 - rewrite ostartof_cons.
   assert (AT:nextinv longjmp_i386 (longjmp_invs s0) longjmp_exit true ((Addr 0x6e814,s0)::nil)) by (x86_step;reflexivity).
   exact (eq_rect_r (fun initial=>nextinv longjmp_i386 (longjmp_invs s0) longjmp_exit true (initial::nil)) AT ENTRY).

 - intros t1 a s t2 UT SPL PRE;clear - PRE;destruct_inv 32 PRE.
   all: try solve [subst s;apply longjmp_entry_segment].
   all: eauto using longjmp_value_segment,longjmp_restore_segment.
Qed.
Theorem longjmp_correct:forall prog (EXT:prog_subset longjmp_i386 prog) s0 t xs
 (ENTRY:startof t xs=(Addr 0x6e814,s0)),satisfies_all prog (longjmp_invs s0) longjmp_exit (xs::t).
Proof.
 intros prog EXT s0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold longjmp_invs,longjmp_i386 in *;destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply longjmp_correct_local;exact (eq_trans START ENTRY).
Qed.
Theorem longjmp_returns:forall prog (EXT:prog_subset longjmp_i386 prog) s0 t s x s'
 (ENTRY:startof t (Addr 0x6e82f,s)=(Addr 0x6e814,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x6e82f,s)::t)) (UT:unterminated longjmp_exit t),
 longjmp_transferred s0 x s'.
Proof.
 intros prog EXT s0 t s x s' ENTRY XP UT.
 pose proof (longjmp_correct prog EXT s0 t (Addr 0x6e82f,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as POST.
 change (longjmp_state s0 s) in POST.
 eapply longjmp_jump_step;[apply EXT;reflexivity|exact POST|exact (exec_prog_final _ _ _ _ XP)].
Qed.
Corollary longjmp_transfers:forall prog (EXT:prog_subset longjmp_i386 prog) s0 t s x s'
 (ENTRY:startof t (Addr 0x6e82f,s)=(Addr 0x6e814,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x6e82f,s)::t)) (UT:unterminated longjmp_exit t),
 longjmp_transferred s0 x s'.
Proof. exact longjmp_returns. Qed.
