(* Closed composition of the actual CALLstrchrnul and its real RET. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_stack4 i386_strings i386_byte_search strchrnul_i386 strchrnul_support strchrnul_proof strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_environment i386_environment_frame i386_environment_stack getenv_initial getenv_search getenv_linked getenv_invariants.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma getenv_search_disjoint:forall s0 a s t,strchrnul_linked s a<>None ->
 getenv_invs s0 ((Addr a,s)::t)=None /\getenv_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t CODE;unfold strchrnul_linked,updateall2,updateall,strchrnul_i386,strlen_i386,pc_thunk_bx_i386,
 getenv_invs,getenv_exit,at_address in *.
 destruct a as [|a];[contradiction|]. repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma getenv_search_return:forall s0 sc value x se,getenv_pre s0 ->getenv_search_frame s0 sc ->
 strchrnul_result sc value ->cdecl_returned (sc[V_MEM32:=strchrnul_memory sc]) value x se ->
 x=Addr 0x501f5 /\getenv_after_search s0 se.
Proof.
 intros s0 sc value x se PRE F RESULT RETURN.
 pose proof (getenv_search_exit_memory s0 sc F) as MF.
 pose proof (getenv_search_exit_saved s0 sc PRE F) as SAVED.
 pose proof (getenv_search_exit_ra s0 sc F) as RA.
 destruct (getenv_search_result_transport s0 sc value PRE F RESULT) as (n & STOP & VALUE).
 destruct F as [(MEM & SP & RD & WR) (DI & BX & SI & BP)].
 unfold cdecl_returned in RETURN;simpl_stores in RETURN.
 destruct RETURN as (PC & AX & ESP & MM & RBX & RSI & RDI & RBP & READ & WRITE).
 rewrite RA in PC;change (x=Addr 0x501f5) in PC.
 split;[exact PC|]. unfold getenv_after_search,environment_caller_frame.
 split.
 - rewrite MM,ESP,READ,WRITE,SP,RD,WR;psimpl.
   split;[exact MF|]. split;[exact SAVED|]. repeat split;reflexivity.
 - split;[rewrite RDI;exact DI|]. split;[rewrite RBX;exact BX|]. exists n.
   split;[exact STOP|rewrite AX;exact VALUE].
Qed.
Lemma getenv_strchrnul_call:forall s0 sc,getenv_pre s0 ->models x86typctx sc ->getenv_search_frame s0 sc ->forall t,
 nextinv getenv_linked (getenv_invs s0) getenv_exit true ((Addr 0x31400,sc)::t).
Proof.
 intros s0 sc PRE MDL F t;pose proof (getenv_search_pre s0 sc PRE MDL F) as CPRE.
 unfold nextinv;intro XP0;eapply exec_subroutine with (Invs2:=closed_invs strchrnul_linked (strchrnul_invs sc)) (xp2:=strchrnul_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply getenv_linked_strchrnul.
   + intros a s ht EX NO;exact (proj1 (getenv_strchrnul_supported sc ((Addr a,s)::ht) NO)).
   + intros xs' tl' EQ;apply strchrnul_correct_local;[exact CPRE|rewrite EQ;exact START].
 - apply may_call_closed.
   + apply getenv_linked_strchrnul.
   + apply getenv_strchrnul_supported.
   + apply getenv_search_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition in POST.
   destruct (strchrnul_exit ((Addr a,sr)::tl++t)) eqn:EXIT;[|contradiction].
   unfold strchrnul_exit,at_address in EXIT;apply N.eqb_eq in EXIT;subst a.
   change (strchrnul_post sc sr) in POST;destruct POST as (FRAME & RESULT).
   assert (LOOK:getenv_linked sr 0x31453=Some (1,i386_ret)) by
    (apply getenv_linked_strchrnul;apply strchrnul_linked_caller;reflexivity).
   eapply NIStep';[reflexivity|exact LOOK|]. intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (sc[V_MEM32:=strchrnul_memory sc]) (sr R_EAX)
    (exitof (0x31453+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=getenv_linked) (ret:=0x31453) (s:=sr).
     - exact LOOK.
     - split;[reflexivity|exact FRAME].
     - eapply CanStep;[exact LOOK|exact XS]. }
   destruct (getenv_search_return s0 sc _ _ _ PRE F RESULT RETURN) as (PC & AFTER).
   rewrite PC;apply NIHere';exact AFTER.
Qed.
