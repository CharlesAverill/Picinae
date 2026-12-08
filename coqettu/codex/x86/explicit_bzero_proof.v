(* explicit_bzero -- musl i386, PIC composition with verified memset

   SPECIFICATION
   Overwrite n bytes at the destination with zero. Both C APIs return void;
   this binary also leaves the original destination in machine EAX.
   Source: local Linux man-pages6.9.1, bzero/explicit_bzero(3), 2024-06-15,
   paraphrased (/usr/share/man/man3/bzero.3.gz).

   PROVENANCE
   musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
   SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
   ELF0x65d8a/global0x75d8a, RET0x75dac, image base0x10000.
   Ghidra12.0 PUBLIC, pinned Codex strict global-address typed lifter.
   Model: Written by Codex (OpenAI); checked by Rocq.

   INPUT / OUTPUT
   Destination/count at entry ESP+4/+8; declared register widths and ABI DF=0.
   Destination avoids the36-byte nested stack/return-address window beginning
   at entry ESP-32. Every count word and alignment is covered; count0 permits
   NULL. No artificial size bound or caller stop witness is assumed.
   Both real CALLs are composed: the PIC thunk and memset, including both of
   memset's RET sites. All destination bytes are zero. Reads disjoint from
   the destination equal the exact six-word caller/call snapshot, with the
   copied count at ESP-20 additionally replaced by saved EDI when n>62.
   Saved registers, original return address, ESP adjustment, permissions and
   DF=0 are proved. All containing programs must include the linked lifts.
   Partial correctness; no termination or concrete access-success claim.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_stack i386_deep_stack i386_unary_call i386_calls i386_memory
  memset_i386 memset_support memset_proof pc_thunk_bx_i386.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
From Picinae.coqettu.codex.x86 Require Import i386_zero_call explicit_bzero_i386 explicit_bzero_support.

Theorem explicit_bzero_correct_local:forall s0 (PRE0:explicit_bzero_pre s0) t xs
  (ENTRY:startof t xs=(Addr 0x75d8a,s0)),
  satisfies_all explicit_bzero_linked (explicit_bzero_invs s0) explicit_bzero_exit (xs::t).
Proof.
  intros s0 PRE0 t xs ENTRY. apply prove_invs.
  - simpl. rewrite ENTRY. x86_step;reflexivity.
  - intros t1 a s t2 UT SPL PRE.
    assert (START:startof t1 (Addr a,s)=(Addr 0x75d8a,s0)).
    { rewrite <-(startof_prefix _ _ _ _ _ SPL);exact ENTRY. }
    eapply models_at_invariant;[exact (proj1 PRE0)|apply explicit_bzero_linked_welltyped|exact START|].
    intro MDL. clear - PRE PRE0 MDL. destruct_inv 32 PRE.
    + subst s. repeat x86_step.
      unfold zero_frame,unary_frame,zero_m1,save_ebx_memory;psimpl.
      repeat split;try reflexivity;exact (proj1 (proj2 PRE0)).
    + unfold zero_frame,unary_frame in PRE.
      destruct PRE as [(MEM & SP & SI & DI & BP & RD & WR) DF].
      repeat x86_step.
      unfold zero_frame,unary_frame,zero_m2,unary_m2,unary_m1,zero_m1,explicit_bzero_tr;psimpl.
      repeat split;first [reflexivity|assumption].
    + destruct PRE as [PRE BX]. unfold zero_frame,unary_frame in PRE.
      destruct PRE as [(MEM & SP & SI & DI & BP & RD & WR) DF].
      repeat x86_step.
      unfold zero_frame,unary_frame,zero_m5,zero_m4,zero_m3,zero_got,explicit_bzero_tr;psimpl.
      rewrite !zero_m2_stack by (apply N.leb_le;reflexivity).
      unfold zero_count,cdecl_arg. repeat split;first [reflexivity|assumption].
    + destruct PRE as [F BX]. ISA_invseek.
      eapply models_after_steps with (t1:=nil);[exact MDL|apply explicit_bzero_linked_welltyped|].
      intro CMDL. apply explicit_bzero_memset_call;[exact PRE0|exact CMDL| |].
      * unfold zero_frame,unary_frame in *.
        destruct F as [(MEM & SP & SI & DI & BP & RD & WR) DF].
        unfold zero_entry,zero_window,explicit_bzero_cr;psimpl.
        rewrite MEM,SP;psimpl. repeat split;first [reflexivity|assumption].
      * psimpl;exact BX.
    + destruct PRE as (m & [(MEM & SP & SI & DI & BP & RD & WR) DF] & BX & AX & RESULT).
      assert (SAVED:getmem 32 LittleE 4 m (msub 32 (s0 R_ESP) 4)=s0 R_EBX).
      { rewrite (zero_result_word s0 explicit_bzero_tr explicit_bzero_cr m 4 PRE0
          ltac:(apply N.leb_le;reflexivity) RESULT).
        apply zero_seed_bx;exact (proj1 PRE0 R_EBX 32 eq_refl). }
      pose proof (proj1 PRE0 R_ESP 32 eq_refl) as SPB.
      repeat x86_step.
      unfold explicit_bzero_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl.
      exists m. simpl_stores. split.
      * split;[exact AX|]. rewrite SAVED. try rewrite (N.mod_small (s0 R_ESP) (2^32) SPB).
        repeat split;first [reflexivity|assumption].
      * split;[exact RESULT|exact DF].
Qed.
Theorem explicit_bzero_correct:forall prog (EXT:prog_subset explicit_bzero_linked prog)
  s0 (PRE0:explicit_bzero_pre s0) t xs
  (ENTRY:startof t xs=(Addr 0x75d8a,s0)),
  satisfies_all prog (explicit_bzero_invs s0) explicit_bzero_exit (xs::t).
Proof.
  intros prog EXT s0 PRE0 t xs ENTRY. eapply satisfies_all_pmono;[exact EXT| |].
  - intros a s tl EX NO. unfold explicit_bzero_invs,explicit_bzero_linked,updateall2,updateall,
      explicit_bzero_i386,pc_thunk_bx_i386,memset_i386 in *.
    destruct a as [|a];[reflexivity|].
    repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
  - intros xs' t' START. apply explicit_bzero_correct_local;[exact PRE0|]. rewrite START;exact ENTRY.
Qed.
Theorem explicit_bzero_returns:forall prog (EXT:prog_subset explicit_bzero_linked prog)
  s0 (PRE0:explicit_bzero_pre s0) t s x s'
  (ENTRY:startof t (Addr 0x75dac,s)=(Addr 0x75d8a,s0))
  (XP:exec_prog prog ((x,s')::(Addr 0x75dac,s)::t))
  (UT:unterminated explicit_bzero_exit t),
  exists m,explicit_bzero_result s0 m /\cdecl_returned (s0[V_MEM32:=m]) (cdecl_arg s0) x s' /\
    s' R_DF=0 /\x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
  intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
  pose proof (explicit_bzero_correct prog EXT s0 PRE0 t (Addr 0x75dac,s) ENTRY) as SA.
  pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
  change (explicit_bzero_post s0 s) in INV. destruct INV as (m & POST & RESULT & DF).
  assert (LOOK:prog s 0x75dac=Some (1,i386_ret)) by (apply EXT;reflexivity).
  assert (RETURN:cdecl_returned (s0[V_MEM32:=m]) (cdecl_arg s0) x s').
  { eapply cdecl_ret_step with (p:=prog) (ret:=0x75dac) (s:=s);[exact LOOK|exact POST|].
    exact (exec_prog_final _ _ _ _ XP). }
  exists m. split;[exact RESULT|]. split;[exact RETURN|]. split.
  - exact (zero_ret_step_df prog 0x75dac s x s' LOOK DF (exec_prog_final _ _ _ _ XP)).
  - pose proof (proj1 RETURN) as ADDRESS. simpl_stores in ADDRESS.
    pose proof (zero_result_word s0 explicit_bzero_tr explicit_bzero_cr m 0 PRE0
      ltac:(apply N.leb_le;reflexivity) RESULT) as RA.
    rewrite msub_0_r,!getmem_mod_l,zero_seed_ra in RA. rewrite RA in ADDRESS;exact ADDRESS.
Qed.
