(* memset -- musl i386, optimized byte fill and REP STOSD

   SPECIFICATION
   Fill n bytes with the unsigned low byte of c and return the original
   destination pointer. Source: local Linux man-pages6.9.1, memset(3),
   2024-05-02, paraphrased (/usr/share/man/man3/memset.3.gz).

   PROVENANCE
   musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
   SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
   ELF0x65e19/global0x75e19, RET0x75e8f/0x75ebc, image base0x10000.
   Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
   Model: Written by Codex (OpenAI); checked by Rocq.

   INPUT / OUTPUT
   Destination, int c and size_t n at entry ESP+4/+8/+12. Declared register
   widths and DF=0 (System V i386 C ABI); destination avoids the live16-byte
   return-address/argument region. All count words and alignments are covered;
   count0 permits NULL. No artificial count limit or caller stop witness.
   Every requested byte equals the original low byte of c. Reads disjoint from
   the destination equal those in the exact seed: original memory for n<=62,
   or original memory with original EDI stored at original ESP+12 for n>62.
   This extra stack write is performed by the binary's long path. Both paths
   restore saved registers and permissions; RET pops the original address and
   EAX returns the original destination. All containing programs are supported.
   Partial correctness; no termination or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Stdlib Require Import NArith Lia.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_bits i386_memory i386_byte_search i386_strings.
Import X86Notations.
Open Scope N.
From Picinae.coqettu.codex.x86 Require Import
  memset_i386 memset_support memset_paths_short memset_paths_long.

Theorem memset_correct_local:forall s0 (PRE0:memset_pre s0) t xs
  (ENTRY:startof t xs=(Addr 0x75e19,s0)),
  satisfies_all memset_i386 (memset_invs s0) memset_exit (xs::t).
Proof.
  intros s0 PRE0 t xs ENTRY. apply prove_invs.
  - simpl. rewrite ENTRY. x86_step. reflexivity.
  - intros t1 a s t2 UT SPL PRE. clear - PRE PRE0.
    destruct_inv 32 PRE.
    + subst s. exact (memset_dispatch_segment s0 PRE0 t1).
    + exact (memset_short_load_segment s0 s PRE0 t1 PRE).
    + exact (memset_short0_segment s0 s PRE0 t1 PRE).
    + exact (memset_short1_segment s0 s PRE0 t1 PRE).
    + exact (memset_builder_segment s0 s PRE0 t1 PRE).
    + exact (memset_short3_segment s0 s PRE0 t1 PRE).
    + exact (memset_short7_segment s0 s PRE0 t1 PRE).
    + exact (memset_short15_segment s0 s PRE0 t1 PRE).
    + exact (memset_long_entry_segment s0 s PRE0 t1 PRE).
    + exact (memset_align_segment s0 s PRE0 t1 PRE).
    + exact (memset_repeat_segment s0 s PRE0 t1 PRE).
    + exact (memset_restore_segment s0 s PRE0 t1 PRE).
    + exact (memset_unaligned_segment s0 s PRE0 t1 PRE).
Qed.
Theorem memset_correct:forall prog (EXT:prog_subset memset_i386 prog)
  s0 (PRE0:memset_pre s0) t xs
  (ENTRY:startof t xs=(Addr 0x75e19,s0)),
  satisfies_all prog (memset_invs s0) memset_exit (xs::t).
Proof.
  intros prog EXT s0 PRE0 t xs ENTRY.
  eapply satisfies_all_pmono;[exact EXT| |].
  - intros a s tl EX NO. unfold memset_invs,memset_i386 in *.
    destruct a as [|a];[reflexivity|].
    repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
  - intros xs' t' START. apply memset_correct_local;[exact PRE0|]. rewrite START. exact ENTRY.
Qed.
Theorem memset_returns:forall prog (EXT:prog_subset memset_i386 prog)
  s0 (PRE0:memset_pre s0) t ret s x s'
  (SITE:ret=0x75e8f \/ret=0x75ebc)
  (ENTRY:startof t (Addr ret,s)=(Addr 0x75e19,s0))
  (XP:exec_prog prog ((x,s')::(Addr ret,s)::t))
  (UT:unterminated memset_exit t),
  exists m,memset_result s0 m /\
    cdecl_returned (s0[V_MEM32:=m]) (cdecl_arg s0) x s' /\
    x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
  intros prog EXT s0 PRE0 t ret s x s' SITE ENTRY XP UT.
  pose proof (memset_correct prog EXT s0 PRE0 t (Addr ret,s) ENTRY) as SA.
  pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
  assert (POST:memset_post s0 s).
  { destruct SITE as [SITE|SITE];subst ret;exact INV. }
  destruct POST as [POST RESULT].
  assert (RETURN:cdecl_returned (s0[V_MEM32:=s V_MEM32]) (cdecl_arg s0) x s').
  { eapply cdecl_ret_step with (p:=prog) (ret:=ret) (s:=s).
    - apply EXT. destruct SITE as [SITE|SITE];subst ret;reflexivity.
    - exact POST.
    - exact (exec_prog_final _ _ _ _ XP). }
  exists (s V_MEM32). split;[exact RESULT|]. split;[exact RETURN|].
  pose proof (proj1 RETURN) as ADDRESS. simpl_stores in ADDRESS.
  rewrite (memset_return_address s0 (s V_MEM32) PRE0 RESULT) in ADDRESS. exact ADDRESS.
Qed.
