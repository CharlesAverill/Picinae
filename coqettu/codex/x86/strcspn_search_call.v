(* Actual strchrnul CALL/RET, including its checked zero-needle strlen path. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_strings i386_zero_call strchrnul_i386 strchrnul_support strchrnul_proof strlen_i386 pc_thunk_bx_i386.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_i386 strcspn_support strcspn_short_memory strcspn_search_return strcspn_fill_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strcspn_search_supported:forall sc,code_supported strchrnul_linked (strchrnul_invs sc) strchrnul_exit.
Proof.
 intros sc [|[[a|i] s] t] NO;try (split;reflexivity).
 unfold strchrnul_linked,updateall2,updateall,strchrnul_i386,strlen_i386,pc_thunk_bx_i386,strchrnul_invs,strchrnul_exit,at_address in *.
 destruct a as [|a];[split;reflexivity|];repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma strcspn_search_disjoint:forall s0 a s t,strchrnul_linked s a<>None ->
 strcspn_invs s0 ((Addr a,s)::t)=None /\strcspn_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t NO;unfold strchrnul_linked,updateall2,updateall,strchrnul_i386,strlen_i386,pc_thunk_bx_i386,strcspn_invs,strcspn_exit,at_address in *.
 destruct a as [|a];[contradiction|];repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma strcspn_strchrnul_call:forall s0 sc,span_pre s0 ->models x86typctx sc ->strcspn_search_entry s0 sc ->forall t,
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit true ((Addr 0x31400,sc)::t).
Proof.
 intros s0 sc PRE MDL F t;pose proof (strcspn_search_pre s0 sc PRE MDL F) as CPRE.
 unfold nextinv;intro XP0;eapply exec_subroutine with (Invs2:=closed_invs strchrnul_linked (strchrnul_invs sc)) (xp2:=strchrnul_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply strcspn_linked_search.
   + intros a s h EX NO;exact (proj1 (strcspn_search_supported sc ((Addr a,s)::h) NO)).
   + intros xs' tl' EQ;apply strchrnul_correct_local;[exact CPRE|rewrite EQ;exact START].
 - apply may_call_closed.
   + apply strcspn_linked_search.
   + apply strcspn_search_supported.
   + apply strcspn_search_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition in POST.
   destruct (strchrnul_exit ((Addr a,sr)::tl++t)) eqn:EXIT;[|contradiction].
   unfold strchrnul_exit,at_address in EXIT;apply N.eqb_eq in EXIT;subst a.
   change (strchrnul_post sc sr) in POST;destruct POST as [FRAME RESULT].
   assert (LOOK:strcspn_linked sr 0x31453=Some (1,i386_ret)) by (apply strcspn_linked_search;apply strchrnul_linked_caller;reflexivity).
   pose proof (strcspn_preserves_df tl (Addr 0x31400) sc (Addr 0x31453) sr XP START) as DF.
   assert (RDF:sr R_DF=0) by (rewrite <-DF;destruct F as [(MF & SAVED & SP & DI & BP & RD & WR & CDF) REST];exact CDF).
   eapply NIStep';[reflexivity|exact LOOK|];intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (sc[V_MEM32:=strchrnul_memory sc]) (sr R_EAX) (exitof (0x31453+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=strcspn_linked) (ret:=0x31453) (s:=sr).
     - exact LOOK.
     - exact (conj eq_refl FRAME).
     - eapply CanStep;[exact LOOK|exact XS]. }
   assert (DF2:(reset_temps sr s2) R_DF=0) by (exact (zero_ret_df sr c2 s2 x XS RDF)).
   destruct (strcspn_search_return s0 sc _ _ _ PRE F RESULT RETURN DF2) as [PC AFTER].
   rewrite PC;apply NIHere';exact AFTER.
Qed.
