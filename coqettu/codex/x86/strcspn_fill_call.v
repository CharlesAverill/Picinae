(* Closed composition of the real CALLmemset, including both proved RET sites. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_memory memset_i386 memset_support memset_proof i386_zero_call.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set i386_string_span i386_span_stack strcspn_i386 strcspn_support strcspn_fill_memory.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Theorem strcspn_preserves_df:forall_endstates strcspn_linked (fun _ s _ s'=>s R_DF=s' R_DF).
Proof. apply noassign_prog_same;prove_noassign. Qed.
Lemma strcspn_fill_disjoint:forall s0 a s t,memset_i386 s a<>None ->
 strcspn_invs s0 ((Addr a,s)::t)=None /\strcspn_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t NO;unfold memset_i386,strcspn_invs,strcspn_exit,at_address in *.
 destruct a as [|a];[contradiction|];repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma strcspn_memset_call:forall s0 sc,models x86typctx sc ->strcspn_fill_entry s0 sc ->forall t,
 nextinv strcspn_linked (strcspn_invs s0) strcspn_exit true ((Addr 0x75e19,sc)::t).
Proof.
 intros s0 sc MDL F t;pose proof (strcspn_fill_pre s0 sc MDL F) as CPRE.
 unfold nextinv;intro XP0;eapply exec_subroutine with (Invs2:=closed_invs memset_i386 (memset_invs sc)) (xp2:=memset_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply strcspn_linked_fill.
   + intros a s h EX NO;exact (proj1 (zero_memset_supported sc ((Addr a,s)::h) NO)).
   + intros xs' tl' EQ;apply memset_correct_local;[exact CPRE|rewrite EQ;exact START].
 - apply may_call_closed.
   + apply strcspn_linked_fill.
   + apply zero_memset_supported.
   + apply strcspn_fill_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition in POST.
   destruct (memset_exit ((Addr a,sr)::tl++t)) eqn:EXIT;[|contradiction].
   assert (SITE:a=0x75e8f \/a=0x75ebc).
   { unfold memset_exit,at_address in EXIT;apply orb_true_iff in EXIT;destruct EXIT as [E|E];apply N.eqb_eq in E;[left|right];exact E. }
   assert (MPOST:memset_post sc sr) by (destruct SITE as [E|E];subst a;exact POST).
   pose proof (strcspn_preserves_df tl (Addr 0x75e19) sc (Addr a) sr XP START) as DF.
   assert (RDF:sr R_DF=0) by (rewrite <-DF;exact (proj1 (proj2 CPRE))).
   assert (LOOK:strcspn_linked sr a=Some (1,i386_ret)) by (apply strcspn_linked_fill;destruct SITE as [E|E];subst a;reflexivity).
   assert (NOI:effinv true strcspn_linked (strcspn_invs s0) strcspn_exit ((Addr a,sr)::tl++t)=None) by (destruct SITE as [E|E];subst a;reflexivity).
   eapply NIStep';[exact NOI|exact LOOK|];intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (sc[V_MEM32:=sr V_MEM32]) (cdecl_arg sc) (exitof (a+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=strcspn_linked) (ret:=a) (s:=sr).
     - exact LOOK.
     - exact (proj1 MPOST).
     - eapply CanStep;[exact LOOK|exact XS]. }
   assert (DF2:(reset_temps sr s2) R_DF=0).
   { apply (zero_ret_df sr c2 s2 x);[destruct SITE as [E|E];subst a;exact XS|exact RDF]. }
   destruct (strcspn_fill_return s0 sc sr _ _ _ F (proj2 MPOST) RETURN DF2) as [PC AFTER].
   rewrite PC;apply NIHere';exact AFTER.
Qed.
