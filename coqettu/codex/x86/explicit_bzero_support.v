(* Linked strict caller/thunk/memset code and exact zeroing invariants. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
  i386_common i386_stack i386_deep_stack i386_unary_call i386_calls i386_memory
  memset_i386 memset_support memset_proof pc_thunk_bx_i386.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
From Picinae.coqettu.codex.x86 Require Import i386_zero_call explicit_bzero_i386.

Definition explicit_bzero_linked:=updateall2 explicit_bzero_i386 (updateall2 pc_thunk_bx_i386 memset_i386).
Lemma explicit_bzero_linked_caller:prog_subset explicit_bzero_i386 explicit_bzero_linked.
Proof.
  intros s a insn H. unfold explicit_bzero_linked,updateall2,updateall,explicit_bzero_i386,pc_thunk_bx_i386,memset_i386 in *.
  destruct a as [|a];[discriminate|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma explicit_bzero_linked_memset:prog_subset memset_i386 explicit_bzero_linked.
Proof. intros s a insn H. unfold explicit_bzero_linked,updateall2,updateall. rewrite H;reflexivity. Qed.
Lemma explicit_bzero_linked_thunk:prog_subset pc_thunk_bx_i386 explicit_bzero_linked.
Proof.
  intros s a insn H. unfold explicit_bzero_linked,updateall2,updateall,pc_thunk_bx_i386,memset_i386 in *.
  destruct a as [|a];[discriminate|]. repeat (destruct a as [a|a|];cbn in *;try reflexivity;try congruence).
Qed.
Lemma explicit_bzero_linked_welltyped:welltyped_prog x86typctx explicit_bzero_linked.
Proof.
  intros s a. unfold explicit_bzero_linked,updateall2,updateall.
  destruct (memset_i386 s a) as [[sz q]|] eqn:M.
  - pose proof (memset_i386.welltyped s a) as WT. rewrite M in WT;exact WT.
  - destruct (pc_thunk_bx_i386 s a) as [[sz q]|] eqn:T.
    + pose proof (pc_thunk_bx_i386.welltyped s a) as WT. rewrite T in WT;exact WT.
    + apply explicit_bzero_i386.welltyped.
Qed.
Definition explicit_bzero_tr:N:=0x75d90.
Definition explicit_bzero_cr:N:=0x75da8.
Definition explicit_bzero_pre:=zero_pre.
Definition explicit_bzero_result s0 m:=zero_result s0 explicit_bzero_tr explicit_bzero_cr m.
Definition explicit_bzero_post s0 s:=exists m,
  cdecl_leaf_post (s0[V_MEM32:=m]) (cdecl_arg s0) s /\explicit_bzero_result s0 m /\s R_DF=0.
Definition explicit_bzero_invs s0 (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
  |0x75d8a=>Some (s=s0)
  |0x75d8b=>Some (zero_frame s0 (zero_m1 s0) 4 s)
  |0x75d90=>Some (zero_frame s0 (zero_m2 s0 explicit_bzero_tr) 4 s /\s R_EBX=explicit_bzero_tr)
  |0x75da3=>Some (zero_frame s0 (zero_m5 s0 explicit_bzero_tr) 28 s /\s R_EBX=zero_got)
  |0x75da8=>Some (exists m,zero_frame s0 m 28 s /\s R_EBX=zero_got /\s R_EAX=cdecl_arg s0 /\explicit_bzero_result s0 m)
  |0x75dac=>Some (explicit_bzero_post s0 s)
  |_=>None end|_=>None end.
Definition explicit_bzero_exit:=at_address 0x75dac.
Theorem explicit_bzero_preserves_df:forall_endstates explicit_bzero_linked (fun _ s _ s'=>s R_DF=s' R_DF).
Proof. apply noassign_prog_same;prove_noassign. Qed.
Lemma explicit_bzero_memset_disjoint:forall s0 a s t,memset_i386 s a<>None ->
  explicit_bzero_invs s0 ((Addr a,s)::t)=None /\explicit_bzero_exit ((Addr a,s)::t)=false.
Proof.
  intros s0 a s t CODE. unfold memset_i386,explicit_bzero_invs,explicit_bzero_exit,at_address in *.
  destruct a as [|a];[contradiction|].
  repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma explicit_bzero_memset_call:forall s0 sc,
  explicit_bzero_pre s0 ->models x86typctx sc ->
  zero_frame s0 (zero_entry s0 explicit_bzero_tr explicit_bzero_cr) 32 sc ->sc R_EBX=zero_got ->forall t,
  nextinv explicit_bzero_linked (explicit_bzero_invs s0) explicit_bzero_exit true ((Addr 0x75e19,sc)::t).
Proof.
  intros s0 sc PRE MDL FRAME BX t.
  pose proof (zero_callee_pre s0 explicit_bzero_tr explicit_bzero_cr sc PRE MDL FRAME) as CPRE.
  unfold nextinv. intro XP0. eapply exec_subroutine with
    (Invs2:=closed_invs memset_i386 (memset_invs sc)) (xp2:=memset_exit).
  - intros tl xs START. eapply satisfies_all_closed_pmono.
    + apply explicit_bzero_linked_memset.
    + intros a s h EX NO. exact (proj1 (zero_memset_supported sc ((Addr a,s)::h) NO)).
    + intros xs' tl' EQ. apply memset_correct_local;[exact CPRE|]. rewrite EQ;exact START.
  - apply may_call_closed.
    + apply explicit_bzero_linked_memset.
    + apply zero_memset_supported.
    + apply explicit_bzero_memset_disjoint.
    + intros [[a|i] st] tl;reflexivity.
    + intros [[a|i] st] tl;reflexivity.
  - intros a sr tl START XP UT POST. unfold get_postcondition in POST.
    destruct (memset_exit ((Addr a,sr)::tl++t)) eqn:EXIT;[|contradiction].
    assert (SITE:a=0x75e8f \/a=0x75ebc).
    { unfold memset_exit,at_address in EXIT. apply orb_true_iff in EXIT.
      destruct EXIT as [E|E];apply N.eqb_eq in E;[left|right];exact E. }
    assert (MPOST:memset_post sc sr) by (destruct SITE as [E|E];subst a;exact POST).
    pose proof (explicit_bzero_preserves_df tl (Addr 0x75e19) sc (Addr a) sr XP START) as DF.
    assert (RDF:sr R_DF=0) by (rewrite <-DF;exact (proj2 FRAME)).
    assert (LOOK:explicit_bzero_linked sr a=Some (1,i386_ret)).
    { apply explicit_bzero_linked_memset. destruct SITE as [E|E];subst a;reflexivity. }
    assert (NOI:effinv true explicit_bzero_linked (explicit_bzero_invs s0) explicit_bzero_exit ((Addr a,sr)::tl++t)=None)
      by (destruct SITE as [E|E];subst a;reflexivity).
    eapply NIStep';[exact NOI|exact LOOK|]. intros c2 s2 x XS.
    assert (RETURN:cdecl_returned (sc[V_MEM32:=sr V_MEM32]) (cdecl_arg sc) (exitof (a+1) x) (reset_temps sr s2)).
    { eapply cdecl_ret_step with (p:=explicit_bzero_linked) (ret:=a) (s:=sr).
      - exact LOOK.
      - exact (proj1 MPOST).
      - eapply CanStep;[exact LOOK|exact XS]. }
    assert (RDF2:(reset_temps sr s2) R_DF=0).
    { apply (zero_ret_df sr c2 s2 x);[|exact RDF].
      destruct SITE as [E|E];subst a;exact XS. }
    destruct (zero_memset_return s0 explicit_bzero_tr explicit_bzero_cr sc sr _ _ PRE
      ltac:(unfold explicit_bzero_cr;reflexivity) MDL FRAME BX MPOST RETURN RDF2) as (PC & F & BX2 & AX & R).
    rewrite PC. apply NIHere'. change (exists m,zero_frame s0 m 28 (reset_temps sr s2) /\
      (reset_temps sr s2) R_EBX=zero_got /\(reset_temps sr s2) R_EAX=cdecl_arg s0 /\explicit_bzero_result s0 m).
    exists (sr V_MEM32). exact (conj F (conj BX2 (conj AX R))).
Qed.
