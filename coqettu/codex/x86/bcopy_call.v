(* Closed composition through the actual memmove CALL and both real RET sites. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_binary_call i386_stack i386_calls i386_memory_copy i386_memory_move memmove_i386 memcpy_i386 memmove_support memmove_proof i386_zero_call.
From Picinae.coqettu.codex.x86 Require Import i386_memory_move_call bcopy_i386 bcopy_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma bcopy_memmove_call:forall s0 sc,bcopy_pre s0 ->models x86typctx sc ->
 bcopy_frame s0(bcopy_entry s0)32 sc ->sc R_EBX=0xb4f9c ->forall t,
 nextinv bcopy_linked(bcopy_invs s0)bcopy_exit true((Addr 0x75de7,sc)::t).
Proof.
 intros s0 sc PRE MDL FRAME BX t;pose proof(bcopy_callee_pre s0 sc PRE MDL FRAME)as CPRE.
 unfold nextinv;intro XP0;eapply exec_subroutine with(Invs2:=closed_invs memmove_linked(memmove_invs sc))(xp2:=memmove_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply bcopy_linked_memmove.
   + intros a s h EX NO;exact(proj1(bcopy_memmove_supported sc((Addr a,s)::h)NO)).
   + intros xs' tl' EQ;apply memmove_correct_local;[exact CPRE|rewrite EQ;exact START].
 - apply may_call_closed.
   + apply bcopy_linked_memmove.
   + apply bcopy_memmove_supported.
   + apply bcopy_memmove_disjoint.
   + intros [[a|i]st]tl;reflexivity.
   + intros [[a|i]st]tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition in POST.
   destruct(memmove_exit((Addr a,sr)::tl++t))eqn:EXIT;[|contradiction].
   assert(RETS:a=0x75e18 \/a=0x75de6).
   { unfold memmove_exit,at_address in EXIT;apply Bool.orb_true_iff in EXIT;destruct EXIT as[H|H];[left|right];apply N.eqb_eq;exact H. }
   assert(CPOST:memmove_post sc sr)by(destruct RETS as[EQ|EQ];subst a;exact POST).
   destruct CPOST as[LEAF DF].
   assert(LOOK:bcopy_linked sr a=Some(1,i386_ret)).
   { apply bcopy_linked_memmove;destruct RETS as[EQ|EQ];subst a;[apply memmove_linked_caller|apply memmove_linked_memcpy];reflexivity. }
   eapply NIStep';[destruct RETS as[EQ|EQ];subst a;reflexivity|exact LOOK|];intros c2 s2 x XS.
   assert(RETURN:cdecl_returned(memory_move_reference sc)(cdecl_arg sc)(exitof(a+1)x)(reset_temps sr s2)).
   { eapply cdecl_ret_step with(p:=bcopy_linked)(ret:=a)(s:=sr);[exact LOOK|exact LEAF|];eapply CanStep;[exact LOOK|exact XS]. }
   assert(RDF:(reset_temps sr s2)R_DF=0)by(apply(zero_ret_df sr c2 s2 x XS DF)).
   assert(RA:exitof(a+1)x=Addr(getmem 32 LittleE 4(sc V_MEM32)(sc R_ESP))).
   { pose proof(proj1 RETURN)as ADDRESS;unfold memory_move_reference in ADDRESS;simpl_stores in ADDRESS;rewrite memory_move_return_address in ADDRESS by exact CPRE;exact ADDRESS. }
   destruct(bcopy_callee_return s0 sc _ _ PRE FRAME BX RETURN RDF RA)as(PC & CF & BX2 & AX).
   rewrite PC;apply NIHere';change(bcopy_frame s0(bcopy_endmem s0)28(reset_temps sr s2) /\(reset_temps sr s2)R_EBX=0xb4f9c /\(reset_temps sr s2)R_EAX=binary_arg2 s0).
   exact(conj CF(conj BX2 AX)).
Qed.
