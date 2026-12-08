(* Closed composition of the actual strcpy/stpcpy call and final return. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_strings i386_binary_call i386_copy_call strcpy_i386 stpcpy_i386 strcpy_support strcpy_proof strlcpy_linked.
From Picinae.coqettu.codex.x86 Require Import strcat_i386 i386_append_memory strcat_memory strcat_copy_transport strcat_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strcat_copy_supported:forall sc,code_supported strcpy_linked (strcpy_invs sc) strcpy_exit.
Proof.
 intros sc [|[[a|i] s] t] NO;try (split;reflexivity).
 unfold strcpy_linked,updateall2,updateall,strcpy_i386,stpcpy_i386, strcpy_invs,strcpy_exit,at_address in *;destruct a as [|a];[split;reflexivity|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma strcat_copy_disjoint:forall s0 a s t,strcpy_linked s a<>None ->
 strcat_invs s0 ((Addr a,s)::t)=None /\strcat_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t NO;unfold strcpy_linked,updateall2,updateall,strcpy_i386,stpcpy_i386,strcat_invs,strcat_exit,at_address in *;destruct a as [|a];[contradiction|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma strcat_actual_copy_call:forall s0 d sc,append_pre s0 ->first_nul (s0 V_MEM32) (cdecl_arg s0) d ->models x86typctx sc ->strcat_frame s0 (strcat_copy_m3 s0 d) 32 sc ->forall t,
 nextinv strcat_linked (strcat_invs s0) strcat_exit true ((Addr 0x76082,sc)::t).
Proof.
 intros s0 d sc PRE FIRST MDL F t;pose proof (strcat_copy_pre s0 d sc PRE FIRST MDL F) as CPRE.
 unfold nextinv;intro XP0;eapply exec_subroutine with (Invs2:=closed_invs strcpy_linked (strcpy_invs sc)) (xp2:=strcpy_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply strcat_linked_copy.
   + intros a s h EX NO;exact (proj1 (strcat_copy_supported sc ((Addr a,s)::h) NO)).
   + intros xs' tl' EQ;apply strcpy_correct_local;[exact CPRE|rewrite EQ;exact START].
 - apply may_call_closed.
   + apply strcat_linked_copy.
   + apply strcat_copy_supported.
   + apply strcat_copy_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition in POST.
   destruct (strcpy_exit ((Addr a,sr)::tl++t)) eqn:EXIT;[|contradiction].
   unfold strcpy_exit,at_address in EXIT;apply N.eqb_eq in EXIT;subst a.
   change (strcpy_post sc sr) in POST;destruct POST as (k & SF & LEAF).
   assert (LOOK:strcat_linked sr 0x76099=Some (1,i386_ret)) by (apply strcat_linked_copy;apply strcpy_linked_caller;reflexivity).
   pose proof (strcat_preserves_df tl (Addr 0x76082) sc (Addr 0x76099) sr XP START) as DF.
   assert (RDF:sr R_DF=s0 R_DF).
   { rewrite <-DF;exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 F)))))))). }
   eapply NIStep';[reflexivity|exact LOOK|];intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (sc[V_MEM32:=strcpy_endmem sc k]) (cdecl_arg sc) (exitof (0x76099+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=strcat_linked) (ret:=0x76099) (s:=sr).
     - exact LOOK.
     - exact LEAF.
     - eapply CanStep;[exact LOOK|exact XS]. }
   assert (DF2:(reset_temps sr s2) R_DF=s0 R_DF) by (rewrite (strlcpy_ret_preserves_df sr c2 s2 x XS);exact RDF).
   destruct (strcat_copy_return s0 d sc k _ _ PRE FIRST F SF RETURN DF2) as (PC & AFTER & ORIGINAL).
   rewrite PC;apply NIHere';change (strcat_copied s0 (reset_temps sr s2));exists d,k;exact (conj AFTER (conj FIRST ORIGINAL)).
Qed.
