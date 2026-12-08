(* Closed composition through the actual memcpy CALL and RET. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_stack i386_calls i386_memory_copy memcpy_i386 memcpy_support memcpy_proof i386_zero_call.
From Picinae.coqettu.codex.x86 Require Import i386_memory_copy_call mempcpy_i386 mempcpy_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma mempcpy_memcpy_call:forall s0 sc,mempcpy_pre s0 ->models x86typctx sc ->
 mempcpy_frame s0 (mempcpy_entry s0) 32 sc ->sc R_EBX=0xb4f9c ->forall t,
 nextinv mempcpy_linked (mempcpy_invs s0) mempcpy_exit true ((Addr 0x75dad,sc)::t).
Proof.
 intros s0 sc PRE MDL FRAME BX t.
 pose proof (mempcpy_callee_pre s0 sc PRE MDL FRAME) as CPRE.
 unfold nextinv;intro XP0;eapply exec_subroutine with
 (Invs2:=closed_invs memcpy_i386 (memcpy_invs sc)) (xp2:=memcpy_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply mempcpy_linked_memcpy.
   + intros a s h EX NO;exact (proj1 (mempcpy_memcpy_supported sc ((Addr a,s)::h) NO)).
   + intros xs' tl' EQ;apply memcpy_correct_local;[exact CPRE|rewrite EQ;exact START].
 - apply may_call_closed.
   + apply mempcpy_linked_memcpy.
   + apply mempcpy_memcpy_supported.
   + apply mempcpy_memcpy_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition in POST.
   destruct (memcpy_exit ((Addr a,sr)::tl++t)) eqn:EXIT;[|contradiction].
   unfold memcpy_exit,at_address in EXIT;apply N.eqb_eq in EXIT;subst a.
   change (memcpy_post sc sr) in POST;destruct POST as [POST DF].
   assert (LOOK:mempcpy_linked sr 0x75de6=Some (1,i386_ret)) by (apply mempcpy_linked_memcpy;reflexivity).
   eapply NIStep';[reflexivity|exact LOOK|];intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (memory_copy_reference sc) (cdecl_arg sc)
    (exitof (0x75de6+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=mempcpy_linked) (ret:=0x75de6) (s:=sr).
     - exact LOOK.
     - exact POST.
     - eapply CanStep;[exact LOOK|exact XS]. }
   assert (RDF:(reset_temps sr s2) R_DF=0) by (apply (zero_ret_df sr c2 s2 x XS DF)).
   assert (RA:exitof (0x75de6+1) x=Addr (getmem 32 LittleE 4 (sc V_MEM32) (sc R_ESP))).
   { pose proof (proj1 RETURN) as ADDRESS;unfold memory_copy_reference in ADDRESS;simpl_stores in ADDRESS.
     rewrite memory_copy_return_address in ADDRESS by exact CPRE;exact ADDRESS. }
   destruct (mempcpy_callee_return s0 sc _ _ PRE FRAME BX RETURN RDF RA) as (PC & CF & BX2 & AX).
   rewrite PC;apply NIHere';change (mempcpy_frame s0 (mempcpy_endmem s0) 28 (reset_temps sr s2) /\
    (reset_temps sr s2) R_EBX=0xb4f9c /\(reset_temps sr s2) R_EAX=cdecl_arg s0).
   exact (conj CF (conj BX2 AX)).
Qed.
