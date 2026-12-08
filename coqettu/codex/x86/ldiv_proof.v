(* ldiv -- musl i386, signed long quotient/remainder and hidden aggregate return

   SEMANTICS / SPECIFICATION
   Compute signed quotient truncated toward zero and the matching signed
   remainder, storing the two long words in ldiv_t. Source: local ldiv(3),
   Linux man-pages6.9.1. The defining identity is numerator=quot*denominator+rem.

   PROVENANCE
   musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
   SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
   ELF0x6527a/global0x7527a, RET4 at0x7528e, image base0x10000.
   Frozen Ghidra12.0 strict typed lifter; written by Codex (OpenAI).

   INPUT / OUTPUT
   Hidden result pointer at ESP+4, numerator at ESP+8, denominator at ESP+12.
   All32-bit long representations are accepted except C's undefined division
   by zero and LONG_MIN/-1 overflow. Architectural registers have their widths.
   The eight output bytes avoid the saved return word; wrapping addresses are
   otherwise modeled. EAX returns the hidden pointer, quotient at out+0 and
   remainder at out+4 are the mathematical Z.quot/Z.rem encoded as32-bit words.
   Exact memory frame, saved registers and permissions; RET4 pops the original
   RA plus hidden argument, adding eight to ESP. Partial correctness in every
   containing program; no termination/access-success assertion.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_signed_div i386_sret ldiv_i386.
From Stdlib Require Import NArith ZArith Lia.
Import X86Notations.
Open Scope N.
Definition ldiv_num (s0:store):=getmem 32 LittleE 4 (s0 V_MEM32) (8+s0 R_ESP).
Definition ldiv_den (s0:store):=getmem 32 LittleE 4 (s0 V_MEM32) (12+s0 R_ESP).
Definition ldiv_qz (s0:store):=Z.quot (toZ 32 (ldiv_num s0)) (toZ 32 (ldiv_den s0)).
Definition ldiv_rz (s0:store):=Z.rem (toZ 32 (ldiv_num s0)) (toZ 32 (ldiv_den s0)).
Definition ldiv_quot (s0:store):=ofZ 32 (ldiv_qz s0).
Definition ldiv_rem (s0:store):=ofZ 32 (ldiv_rz s0).
Definition ldiv_memory (s0:store):=setmem 32 LittleE 4
  (setmem 32 LittleE 4 (s0 V_MEM32) (cdecl_arg s0) (ldiv_quot s0)) (cdecl_arg s0+4) (ldiv_rem s0).
Definition ldiv_reference (s0:store):=s0[V_MEM32:=ldiv_memory s0].
Definition ldiv_pre (s0:store):=models x86typctx s0 /\ ldiv_den s0<>0 /\
  ~(ldiv_num s0=2147483648 /\ ldiv_den s0=4294967295) /\
  ~overlap 32 (cdecl_arg s0) 8 (s0 R_ESP) 4.
Definition ldiv_contents (s0:store) (m:memory):=
  getmem 32 LittleE 4 m (cdecl_arg s0)=ldiv_quot s0 /\ getmem 32 LittleE 4 m (cdecl_arg s0+4)=ldiv_rem s0.
Definition ldiv_invs (s0:store) (t:trace):option Prop:=match t with (Addr a,s)::_=>
  if a=?0x7527a then Some (s=s0) else if a=?0x7528e then
    Some (cdecl_leaf_post (ldiv_reference s0) (cdecl_arg s0) s) else None | _=>None end.
Definition ldiv_exit:=at_address 0x7528e.
Lemma ldiv_contents_memory:forall s0,ldiv_contents s0 (ldiv_memory s0).
Proof.
  intros s0. unfold ldiv_contents,ldiv_memory. split.
  - rewrite getmem_noverlap.
    + rewrite getmem_setmem by lia. apply N.mod_small;apply ofZ_bound.
    + intros (i & j & I & J & EQ).
      replace (cdecl_arg s0+4+i) with (cdecl_arg s0+(4+i)) in EQ by lia.
      apply (f_equal (fun a=>msub 32 a (cdecl_arg s0))) in EQ. cbn beta in EQ.
      rewrite !msub_mod_l,!add_msub_l in EQ by reflexivity. rewrite !N.mod_small in EQ by lia. lia.
  - rewrite getmem_setmem by lia. apply N.mod_small;apply ofZ_bound.
Qed.
Lemma ldiv_return_address:forall s0,ldiv_pre s0 ->
  getmem 32 LittleE 4 (ldiv_memory s0) (s0 R_ESP)=getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP).
Proof.
  intros s0 (_ & NZ & DEFINED & NO). unfold ldiv_memory. rewrite !getmem_noverlap;try reflexivity.
  - apply noverlap_symmetry. pose proof (noverlap_index_l 32 _ _ _ _ 0 4 NO ltac:(lia)) as LOW.
    rewrite N.add_0_r in LOW. exact LOW.
  - apply noverlap_symmetry. eapply noverlap_index_l;[exact NO|lia].
Qed.
Theorem ldiv_math_identity:forall s0,ldiv_den s0<>0 ->
  (toZ 32%N (ldiv_num s0)=ldiv_qz s0*toZ 32%N (ldiv_den s0)+ldiv_rz s0)%Z.
Proof.
  intros s0 NZ. unfold ldiv_qz,ldiv_rz. rewrite Z.mul_comm. apply Z.quot_rem.
  intro EQ. pose proof (f_equal (ofZ 32) EQ) as ZERO.
  rewrite ofZ_toZ,ofZ_0_r in ZERO.
  rewrite N.mod_small in ZERO by (unfold ldiv_den;apply getmem_bound). contradiction.
Qed.
Theorem ldiv_correct_local:forall s0 (PRE0:ldiv_pre s0) t xs (ENTRY:startof t xs=(Addr 0x7527a,s0)),
  satisfies_all ldiv_i386 (ldiv_invs s0) ldiv_exit (xs::t).
Proof.
  intros s0 PRE0 t xs ENTRY. apply prove_invs.
  - simpl. rewrite ENTRY. x86_step. reflexivity.
  - intros t1 a s t2 UT SPL PRE. clear -PRE PRE0. destruct_inv 32 PRE.
    + subst s. repeat x86_step.
      unfold cdecl_leaf_post,cdecl_leaf_frame,ldiv_reference,ldiv_memory,ldiv_quot,ldiv_rem,ldiv_qz,ldiv_rz,
        ldiv_num,ldiv_den,cdecl_arg.
      psimpl;elimstore;psimpl.
      rewrite !getmem_mod_l.
      rewrite !cdq_pcode_reassemble32 by apply getmem_bound.
      unfold sbop2. rewrite !signed_extend32_value,!setmem_ofZ64_word32.
      repeat split;reflexivity.
Qed.
Theorem ldiv_correct:forall prog (EXT:prog_subset ldiv_i386 prog) s0 (PRE0:ldiv_pre s0) t xs
  (ENTRY:startof t xs=(Addr 0x7527a,s0)),satisfies_all prog (ldiv_invs s0) ldiv_exit (xs::t).
Proof.
  intros prog EXT s0 PRE0 t xs ENTRY. eapply satisfies_all_pmono;[exact EXT| |].
  - intros a s tl EX NO. unfold ldiv_invs,ldiv_i386 in *.
    destruct a as [|a];[reflexivity|].
    repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
  - intros xs' t' START. apply ldiv_correct_local;[exact PRE0|]. rewrite START;exact ENTRY.
Qed.
Theorem ldiv_returns:forall prog (EXT:prog_subset ldiv_i386 prog) s0 (PRE0:ldiv_pre s0) t s x s'
  (ENTRY:startof t (Addr 0x7528e,s)=(Addr 0x7527a,s0))
  (XP:exec_prog prog ((x,s')::(Addr 0x7528e,s)::t)) (UT:unterminated ldiv_exit t),
  ldiv_contents s0 (s' V_MEM32) /\ cdecl_sret_returned (ldiv_reference s0) (cdecl_arg s0) x s' /\
  x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
  intros prog EXT s0 PRE0 t s x s' ENTRY XP UT.
  pose proof (ldiv_correct prog EXT s0 PRE0 t (Addr 0x7528e,s) ENTRY) as SA.
  pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
  change (cdecl_leaf_post (ldiv_reference s0) (cdecl_arg s0) s) in INV.
  assert (RETURN:cdecl_sret_returned (ldiv_reference s0) (cdecl_arg s0) x s').
  { eapply cdecl_sret_ret_step with (p:=prog) (ret:=0x7528e) (s:=s).
    - apply EXT;reflexivity.
    - exact INV.
    - exact (exec_prog_final _ _ _ _ XP). }
  split.
  - rewrite (proj1 (proj2 (proj2 (proj2 RETURN)))). apply ldiv_contents_memory.
  - split;[exact RETURN|]. pose proof (proj1 RETURN) as ADDRESS.
    change (x=Addr (getmem 32 LittleE 4 (ldiv_memory s0) (s0 R_ESP))) in ADDRESS.
    rewrite ldiv_return_address in ADDRESS by exact PRE0. exact ADDRESS.
Qed.
