(* setjmp -- musl i386, exact saved environment and direct zero return

 SPECIFICATION
 int setjmp(jmp_buf env);
 Save the calling environment for a later nonlocal transfer and return zero.
 Source: local setjmp(3), Linux man-pages6.9.1,2024-06-16 (paraphrased).

 PROVENANCE
 musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
 SHA256:8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
 ELF0x5e832/global0x6e832,RET0x6e850,image base0x10000,11 instructions.
 setjmp/_setjmp/__setjmp ELF aliases have size0; exact31 bytes pinned.
 Ghidra12.0 PUBLIC, frozen strict global-address typed lifter.
 Model: Written by Codex (OpenAI); checked by Rocq.

 INPUT / OUTPUT
 Original env atESP+4 and declared register widths. The24-byte buffer avoids
 only the original four-byte return word. No alignment, buffer-length witness,
 nonwrapping-address or DF0 restriction. The six consecutive original words
 are BX,SI,DI,BP,(ESP+4) mod2^32,and originalRA. Exact six-store memory and every
 disjoint read are preserved. EAX0, full ABI/permissions/arbitrarytypedDF,
 originalRA retained and RET pops4. Partial correctness in every containing
 program; no concrete access-success or later longjmp execution claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_termios_speed.
From Picinae.coqettu.codex.x86 Require Import setjmp_i386 i386_nonlocal setjmp_memory setjmp_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Theorem setjmp_correct_local:forall s0 (PRE0:setjmp_pre s0) t xs (ENTRY:startof t xs=(Addr 0x6e832,s0)),
 satisfies_all setjmp_i386 (setjmp_invs s0) setjmp_exit (xs::t).
Proof.
 intros s0 PRE0 t xs ENTRY;apply prove_invs.
 - rewrite ostartof_cons.
   assert (AT:nextinv setjmp_i386 (setjmp_invs s0) setjmp_exit true ((Addr 0x6e832,s0)::nil)) by (x86_step;reflexivity).
   exact (eq_rect_r (fun initial=>nextinv setjmp_i386 (setjmp_invs s0) setjmp_exit true (initial::nil)) AT ENTRY).
 - intros t1 a s t2 UT SPL PRE;clear - PRE PRE0;destruct_inv 32 PRE.
   all: try solve [subst s;apply setjmp_entry_segment].
   all: try solve [eauto using setjmp_first_segment,setjmp_middle_segment,setjmp_stack_segment,setjmp_return_load_segment].
   destruct PRE as [F CX];apply setjmp_final_segment;assumption.
Qed.
Theorem setjmp_correct:forall prog (EXT:prog_subset setjmp_i386 prog) s0 (PRE0:setjmp_pre s0) t xs
 (ENTRY:startof t xs=(Addr 0x6e832,s0)),satisfies_all prog (setjmp_invs s0) setjmp_exit (xs::t).
Proof.
 intros prog EXT s0 PRE0 t xs ENTRY;eapply satisfies_all_pmono;[exact EXT| |].
 - intros a s tl EX NO;unfold setjmp_invs,setjmp_i386 in *;destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
 - intros xs' t' START;apply setjmp_correct_local;[exact PRE0|exact (eq_trans START ENTRY)].
Qed.
Theorem setjmp_returns:forall prog (EXT:prog_subset setjmp_i386 prog) s0 (PRE0:setjmp_pre s0) t s x s'
 (ENTRY:startof t (Addr 0x6e850,s)=(Addr 0x6e832,s0))
 (XP:exec_prog prog ((x,s')::(Addr 0x6e850,s)::t)) (UT:unterminated setjmp_exit t),
 setjmp_contents s0 (s' V_MEM32) /\setjmp_frame s0 (s' V_MEM32) /\
 cdecl_returned (setjmp_reference s0) 0 x s' /\s' R_DF=s0 R_DF /\
 x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
 intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
 pose proof (setjmp_correct prog EXT s0 PRE0 t (Addr 0x6e850,s) ENTRY) as SA.
 pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as POST.
 change (setjmp_post s0 s) in POST;destruct POST as [LEAF DF].
 assert (LOOK:prog s 0x6e850=Some (1,i386_ret)) by (apply EXT;reflexivity).
 pose proof (exec_prog_final _ _ _ _ XP) as STEP.
 pose proof (cdecl_ret_step prog 0x6e850 _ _ s x s' LOOK LEAF STEP) as RETURN.
 pose proof (proj1 (proj2 (proj2 (proj2 RETURN)))) as MEM;unfold setjmp_reference in MEM;simpl_stores in MEM.
 split;[rewrite MEM;apply setjmp_memory_contents;exact (proj1 PRE0)|].
 split;[rewrite MEM;apply setjmp_memory_frame|];split;[exact RETURN|];split.
 - rewrite (termios_return_df prog 0x6e850 s x s' LOOK STEP);exact DF.
 - pose proof (proj1 RETURN) as PC;unfold setjmp_reference in PC;simpl_stores in PC;rewrite (setjmp_memory_ra s0 PRE0) in PC;exact PC.
Qed.
