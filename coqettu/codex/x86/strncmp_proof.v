(* strncmp -- musl i386, bounded unsigned-byte string comparison

   SPECIFICATION
   Compare at most n bytes, stopping at the first unequal pair or common NUL.
   Return an integer whose sign orders the strings as unsigned-byte sequences.
   This binary returns exactly the signed difference of the stopping bytes.
   Source: local Linux man-pages6.9.1, strcmp/strncmp(3), 2024-06-15,
   paraphrased (/usr/share/man/man3/strncmp.3.gz).

   PROVENANCE
   musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
   SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
   ELF0x66285/global0x76285, RET0x762df, image base0x10000.
   Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
   Model: Written by Codex (OpenAI); checked by Rocq.

   INPUT / OUTPUT
   Pointers/count at entry ESP+4/+8/+12; declared architectural register widths.
   Each input's reached prefix through NUL or the bound avoids the36-byte live
   stack/argument window from original ESP-20 through original ESP+16. No input
   length, stopping witness, alignment condition or artificial count cap is
   assumed. Count0 permits NULL inputs and reads neither buffer.
   Execution supplies the bounded equal nonzero prefix and first stopping pair.
   The exact memory snapshot includes four register saves, an optional local
   first cursor and updates to the original second-argument slot at ESP+8.
   EAX is zero for count0 or the modular unsigned-byte difference at the stop.
   All saved registers, entry ESP and permissions are restored; RET pops the
   original address. Theorems support every containing program.
   Partial correctness; no termination or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_bits i386_strings i386_compare i386_stringcmp
  i386_memory i386_deep_stack i386_stack4 i386_call_pair i386_byte_fill.
From Stdlib Require Import NArith ZArith Lia.
Import X86Notations.
Open Scope N.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_stringcmp strncmp_i386 strncmp_support strncmp_paths.

Theorem strncmp_correct_local:forall s0 (PRE0:strncmp_pre s0) t xs
  (ENTRY:startof t xs=(Addr 0x76285,s0)),
  satisfies_all strncmp_i386 (strncmp_invs s0) strncmp_exit (xs::t).
Proof.
  intros s0 PRE0 t xs ENTRY. apply prove_invs.
  - simpl. rewrite ENTRY. x86_step. reflexivity.
  - intros t1 a s t2 UT SPL PRE. clear - PRE PRE0.
    destruct_inv 32 PRE.
    + subst s. exact (strncmp_entry_segment s0 PRE0 t1).
    + exact (strncmp_setup_segment s0 s PRE0 t1 PRE).
    + exact (strncmp_advance_segment s0 s PRE0 t1 PRE).
    + exact (strncmp_load_segment s0 s PRE0 t1 PRE).
    + exact (strncmp_branch_segment s0 s PRE0 t1 PRE).
    + exact (strncmp_last_segment s0 s PRE0 t1 PRE).
    + exact (strncmp_join_segment s0 s PRE0 t1 PRE).
    + exact (strncmp_restore_segment s0 s PRE0 t1 PRE).
Qed.
Theorem strncmp_correct:forall prog (EXT:prog_subset strncmp_i386 prog)
  s0 (PRE0:strncmp_pre s0) t xs
  (ENTRY:startof t xs=(Addr 0x76285,s0)),
  satisfies_all prog (strncmp_invs s0) strncmp_exit (xs::t).
Proof.
  intros prog EXT s0 PRE0 t xs ENTRY. eapply satisfies_all_pmono;[exact EXT| |].
  - intros a s tl EX NO. unfold strncmp_invs,strncmp_i386 in *.
    destruct a as [|a];[reflexivity|].
    repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
  - intros xs' t' START. apply strncmp_correct_local;[exact PRE0|]. rewrite START;exact ENTRY.
Qed.
Theorem strncmp_returns:forall prog (EXT:prog_subset strncmp_i386 prog)
  s0 (PRE0:strncmp_pre s0) t s x s'
  (ENTRY:startof t (Addr 0x762df,s)=(Addr 0x76285,s0))
  (XP:exec_prog prog ((x,s')::(Addr 0x762df,s)::t))
  (UT:unterminated strncmp_exit t),
  exists stop result,strncmp_outcome s0 stop result /\
    cdecl_returned (s0[V_MEM32:=strncmp_memory s0 stop]) result x s' /\
    bounded_byte_string_result (s0 V_MEM32) (cdecl_arg s0) (strncmp_arg2 s0) (strncmp_count s0) result /\
    x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
  intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
  pose proof (strncmp_correct prog EXT s0 PRE0 t (Addr 0x762df,s) ENTRY) as SA.
  pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
  change (strncmp_post s0 s) in INV. destruct INV as (stop & FRAME & OUT).
  assert (RETURN:cdecl_returned (s0[V_MEM32:=strncmp_memory s0 stop]) (s R_EAX) x s').
  { eapply cdecl_ret_step with (p:=prog) (ret:=0x762df) (s:=s).
    - apply EXT;reflexivity.
    - split;[reflexivity|exact FRAME].
    - exact (exec_prog_final _ _ _ _ XP). }
  exists stop,(s R_EAX). split;[exact OUT|]. split;[exact RETURN|].
  split;[exact (strncmp_outcome_result _ _ _ OUT)|].
  pose proof (proj1 RETURN) as ADDRESS. simpl_stores in ADDRESS.
  pose proof (strncmp_outer_word s0 stop 0 ltac:(apply N.leb_le;reflexivity)
    ltac:(left;apply N.leb_le;reflexivity)) as RA.
  rewrite N.add_0_l in RA. rewrite RA in ADDRESS. exact ADDRESS.
Qed.
