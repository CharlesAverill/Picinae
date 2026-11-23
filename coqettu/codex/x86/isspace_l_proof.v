(* isspace_l -- musl i386, non-leaf locale classifier wrapper

   SEMANTICS / SPECIFICATION
   Return the existing isspace predicate for the first argument. The binary
   ignores the locale argument. Predicate source: local Linux man-pages 6.9.1,
   /usr/share/man/man3/isspace.3.gz (paraphrased); exact forwarding is established
   from this binary's calls. The accepted value is an ASCII whitespace character.

   PROVENANCE
   musl-1.2.6-r6, coqettu/alpine_musl/x86/lib/libc.musl-x86.so.1
   SHA256: 8affe9226ae00e51301465232d5ca760c186aab1142f715770bc7be5c3b698de
   Public isspace_l and strong __isspace_l alias share ELF VA 0x3f06a.
   Ghidra image base 0x10000; global RET 0x4f086. Frozen strict typed lifter.
   Model: Written by Codex (OpenAI); checked by Rocq.

   INPUT / OUTPUT
   Character and locale words: entry ESP+4 and ESP+8. Architectural registers
   have declared widths. No character or locale bit-pattern restriction.
   EAX is exactly the callee's zero/one result. Four stack-word writes are
   specified by the shared unary-call memory snapshot. Callee-saved registers,
   permissions and the original return address are restored; RET adds four.
   Scope: partial correctness in all programs containing caller, PIC thunk and
   callee. Neither termination nor concrete access success is asserted.
 *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_stack i386_deep_stack i386_calls i386_unary_call
  isspace_l_support isspace_l_i386 pc_thunk_bx_i386 isspace_i386 isspace_proof.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.

Definition isspace_l_spec:=isspace_spec.
Definition isspace_l_post (s0 s:store):=
  cdecl_leaf_post (isspace_l_reference s0) (isspace_l_spec (cdecl_arg s0)) s.
Definition isspace_l_invs (s0:store) (t:trace):option Prop:=
  match t with (Addr a,s)::_ => match a with
  | 0x4f06a=>Some (s=s0)
  | 0x4f06b=>Some (isspace_l_frame s0 (isspace_l_m1 s0) 4 s)
  | 0x4f070=>Some (isspace_l_frame s0 (isspace_l_m2 s0) 4 s /\ s R_EBX=0x4f070)
  | 0x4f07d=>Some (isspace_l_frame s0 (isspace_l_m3 s0) 28 s /\ s R_EBX=isspace_l_got)
  | 0x4f082=>Some (isspace_l_frame s0 (isspace_l_m4 s0) 28 s /\ s R_EBX=isspace_l_got /\
      s R_EAX=isspace_l_spec (cdecl_arg s0))
  | 0x4f086=>Some (isspace_l_post s0 s)
  | _=>None end | _=>None end.
Definition isspace_l_exit:=at_address 0x4f086.

Lemma isspace_code_supported:forall s0,code_supported isspace_i386 (isspace_invs s0) isspace_exit.
Proof. intro s0. apply unary_leaf_supported;intros;discriminate. Qed.
Lemma isspace_l_isspace_disjoint:forall s0 a s t,isspace_i386 s a<>None ->
  isspace_l_invs s0 ((Addr a,s)::t)=None /\ isspace_l_exit ((Addr a,s)::t)=false.
Proof.
  intros s0 a s t CODE. unfold isspace_i386,isspace_l_invs,isspace_l_exit,at_address in *.
  destruct a as [|a];[contradiction|].
  repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma isspace_l_call_return:forall s0 sc x se,
  isspace_l_frame s0 (isspace_l_m4 s0) 32 sc ->sc R_EBX=isspace_l_got ->
  cdecl_returned sc (isspace_spec (cdecl_arg sc)) x se ->
  x=Addr 0x4f082 /\ isspace_l_frame s0 (isspace_l_m4 s0) 28 se /\
  se R_EBX=isspace_l_got /\ se R_EAX=isspace_l_spec (cdecl_arg s0).
Proof. intros. exact (unary_call_return s0 0x4f070 0x4f082 isspace_l_got isspace_spec sc x se H H0 H1). Qed.
Lemma isspace_l_isspace_call:forall s0 sc,
  isspace_l_frame s0 (isspace_l_m4 s0) 32 sc ->sc R_EBX=isspace_l_got ->forall t,
  nextinv isspace_l_linked (isspace_l_invs s0) isspace_l_exit true ((Addr 0x4f051,sc)::t).
Proof.
  intros s0 sc FRAME BX t. unfold nextinv. intro XP0.
  eapply exec_subroutine with (Invs2:=closed_invs isspace_i386 (isspace_invs sc)) (xp2:=isspace_exit).
  - intros tl xs START. eapply satisfies_all_closed_pmono.
    + apply isspace_l_linked_isspace.
    + intros a s h EX NO. exact (proj1 (isspace_code_supported sc ((Addr a,s)::h) NO)).
    + intros xs' tl' EQ. apply isspace_correct_local. rewrite EQ. exact START.
  - apply may_call_closed.
    + apply isspace_l_linked_isspace.
    + apply isspace_code_supported.
    + apply isspace_l_isspace_disjoint.
    + intros [[a|i] st] tl;reflexivity.
    + intros [[a|i] st] tl;reflexivity.
  - intros a sr tl START XP UT POST.
    unfold get_postcondition,isspace_exit,at_address in POST.
    destruct (a=?0x4f069) eqn:EXIT;[|contradiction].
    apply N.eqb_eq in EXIT. subst a.
    change (cdecl_leaf_post sc (isspace_spec (cdecl_arg sc)) sr) in POST.
    eapply NIStep';[reflexivity|reflexivity|]. intros c2 s2 x XS.
    assert (RETURN:cdecl_returned sc (isspace_spec (cdecl_arg sc))
      (exitof (0x4f069+1) x) (reset_temps sr s2)).
    { eapply cdecl_ret_step with (p:=isspace_l_linked) (ret:=0x4f069) (s:=sr).
      - reflexivity.
      - exact POST.
      - eapply CanStep;[reflexivity|exact XS]. }
    destruct (isspace_l_call_return s0 sc _ _ FRAME BX RETURN) as (PC & F & B & R).
    rewrite PC. apply NIHere'. change (isspace_l_frame s0 (isspace_l_m4 s0) 28 (reset_temps sr s2) /\
      (reset_temps sr s2) R_EBX=isspace_l_got /\ (reset_temps sr s2) R_EAX=isspace_l_spec (cdecl_arg s0)).
    exact (conj F (conj B R)).
Qed.

Theorem isspace_l_correct_local:forall s0 (MDL0:models x86typctx s0) t xs
  (ENTRY:startof t xs=(Addr 0x4f06a,s0)),
  satisfies_all isspace_l_linked (isspace_l_invs s0) isspace_l_exit (xs::t).
Proof.
  intros s0 MDL0 t xs ENTRY. apply prove_invs.
  - simpl. rewrite ENTRY. x86_step. reflexivity.
  - intros t1 a s t2 UT SPL PRE. clear - PRE MDL0.
    destruct_inv 32 PRE.
    + clear MDL0. subst s. repeat x86_step.
      unfold isspace_l_frame,unary_frame,isspace_l_m1,unary_m1,save_ebx_memory. psimpl. repeat split;first[reflexivity|assumption].
    + clear MDL0. unfold isspace_l_frame,unary_frame in PRE. destruct PRE as (MEM & SP & SI & DI & BP & RD & WR).
      repeat x86_step. unfold isspace_l_frame,unary_frame,isspace_l_m2,unary_m2,isspace_l_m1,unary_m1. psimpl;elimstore;psimpl.
      repeat split;first[reflexivity|assumption].
    + clear MDL0. destruct PRE as [F BX]. unfold isspace_l_frame,unary_frame in F.
      destruct F as (MEM & SP & SI & DI & BP & RD & WR).
      repeat x86_step. unfold isspace_l_frame,unary_frame,isspace_l_m3,unary_m3,isspace_l_got. psimpl;elimstore;psimpl.
      rewrite isspace_l_m2_stack by lia. unfold cdecl_arg. repeat split;first[reflexivity|assumption].
    + clear MDL0. destruct PRE as [F BX]. ISA_invseek. apply isspace_l_isspace_call.
      * unfold isspace_l_frame,unary_frame in *. destruct F as (MEM & SP & SI & DI & BP & RD & WR).
        unfold isspace_l_m4,unary_memory. psimpl;elimstore;psimpl. rewrite MEM,SP. psimpl. repeat split;first[reflexivity|assumption].
      * psimpl. exact BX.
    + destruct PRE as [F [BX AX]]. unfold isspace_l_frame,unary_frame in F.
      destruct F as (MEM & SP & SI & DI & BP & RD & WR).
      pose proof (MDL0 R_ESP 32 eq_refl) as SPBOUND.
      pose proof (MDL0 R_EBX 32 eq_refl) as BXBOUND. clear MDL0.
      repeat x86_step. unfold isspace_l_post,cdecl_leaf_post,cdecl_leaf_frame,isspace_l_reference,unary_reference.
      psimpl;elimstore;psimpl.
      rewrite (N.mod_small _ _ SPBOUND),(isspace_l_saved_bx s0 BXBOUND).
      repeat split;first[reflexivity|assumption].
Qed.

Theorem isspace_l_correct:forall prog (EXT:prog_subset isspace_l_linked prog) s0 (MDL0:models x86typctx s0) t xs
  (ENTRY:startof t xs=(Addr 0x4f06a,s0)),
  satisfies_all prog (isspace_l_invs s0) isspace_l_exit (xs::t).
Proof.
  intros prog EXT s0 MDL0 t xs ENTRY. eapply satisfies_all_pmono;[exact EXT| |].
  - intros a s tl EX NO. unfold isspace_l_invs,isspace_l_linked,updateall2,updateall,
      isspace_l_i386,pc_thunk_bx_i386,isspace_i386 in *.
    destruct a as [|a];[reflexivity|].
    repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
  - intros xs' t' START. apply isspace_l_correct_local;[exact MDL0|]. rewrite START. exact ENTRY.
Qed.

Theorem isspace_l_returns:forall prog (EXT:prog_subset isspace_l_linked prog) s0 (MDL0:models x86typctx s0) t s x s'
  (ENTRY:startof t (Addr 0x4f086,s)=(Addr 0x4f06a,s0))
  (XP:exec_prog prog ((x,s')::(Addr 0x4f086,s)::t)) (UT:unterminated isspace_l_exit t),
  cdecl_returned (isspace_l_reference s0) (isspace_l_spec (cdecl_arg s0)) x s' /\
  x=Addr (getmem 32 LittleE 4 (s0 V_MEM32) (s0 R_ESP)).
Proof.
  intros prog EXT s0 MDL0 t s x s' ENTRY XP UT.
  pose proof (isspace_l_correct prog EXT s0 MDL0 t (Addr 0x4f086,s) ENTRY) as SA.
  pose proof (satall_trueif_inv prog _ _ _ SA (exec_prog_tail _ _ _ XP) UT) as INV.
  change (isspace_l_post s0 s) in INV.
  assert (RETURN:cdecl_returned (isspace_l_reference s0) (isspace_l_spec (cdecl_arg s0)) x s').
  { eapply cdecl_ret_step with (p:=prog) (ret:=0x4f086) (s:=s).
    - apply EXT. reflexivity.
    - exact INV.
    - exact (exec_prog_final _ _ _ _ XP). }
  split;[exact RETURN|]. pose proof (proj1 RETURN) as ADDRESS.
  change (x=Addr (getmem 32 LittleE 4 (isspace_l_m4 s0) (s0 R_ESP))) in ADDRESS.
  pose proof (isspace_l_outer_stack s0 0 ltac:(lia)) as STACK. rewrite N.add_0_l in STACK.
  rewrite STACK in ADDRESS. exact ADDRESS.
Qed.
