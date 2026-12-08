(* Closed composition through the actual CALLstrlen and actual RET. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_strings i386_binary_call  strlen_i386 strlen_proof.
From Picinae.coqettu.codex.x86 Require Import strlcpy_linked.
From Picinae.coqettu.codex.x86 Require Import strcat_i386 i386_append_memory strcat_memory strcat_support.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strcat_strlen_supported:forall sc,code_supported strlen_i386 (strlen_invs sc) strlen_exit.
Proof.
 intros sc [|[[a|i] s] t] NO;try (split;reflexivity).
 unfold strlen_i386,strlen_invs,strlen_exit,at_address in *;destruct a as [|a];[split;reflexivity|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma strcat_strlen_disjoint:forall s0 a s t,strlen_i386 s a<>None ->
 strcat_invs s0 ((Addr a,s)::t)=None /\strcat_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t NO;unfold strlen_i386,strcat_invs,strcat_exit,at_address in *;destruct a as [|a];[contradiction|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma strcat_strlen_call:forall s0 sc,append_pre s0 ->models x86typctx sc ->strcat_frame s0 (strcat_m5 s0) 32 sc ->forall t,
 nextinv strcat_linked (strcat_invs s0) strcat_exit true ((Addr 0x3f500,sc)::t).
Proof.
 intros s0 sc PRE MDL F t.
 unfold nextinv;intro XP0;eapply exec_subroutine with (Invs2:=closed_invs strlen_i386 (strlen_invs sc)) (xp2:=strlen_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply strcat_linked_strlen.
   + intros a s ht EX NO;exact (proj1 (strcat_strlen_supported sc ((Addr a,s)::ht) NO)).
   + intros xs' tl' EQ;apply strlen_correct_local;rewrite EQ;exact START.
 - apply may_call_closed.
   + apply strcat_linked_strlen.
   + apply strcat_strlen_supported.
   + apply strcat_strlen_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition in POST.
   destruct (strlen_exit ((Addr a,sr)::tl++t)) eqn:EXIT;[|contradiction].
   unfold strlen_exit,at_address in EXIT;apply N.eqb_eq in EXIT;subst a.
   change (strlen_post sc sr) in POST;destruct POST as (FRAME & rest & AX & FIRST).
   assert (LOOK:strcat_linked sr 0x3f54c=Some (1,i386_ret)) by (apply strcat_linked_strlen;reflexivity).
   pose proof (strcat_length_arg s0 sc F) as ARG.
   rewrite ARG,(proj1 F) in FIRST.
   pose proof (append_dest_first s0 (strcat_m5 s0) rest PRE (strcat_m5_frame s0) FIRST) as ORIGINAL.
   pose proof (strcat_preserves_df tl (Addr 0x3f500) sc (Addr 0x3f54c) sr XP START) as DF.
   assert (RDF:sr R_DF=s0 R_DF).
   { rewrite <-DF;exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 F)))))))). }
   eapply NIStep';[reflexivity|exact LOOK|];intros c2 s2 x XS.
   assert (RETURN:cdecl_returned sc rest (exitof (0x3f54c+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=strcat_linked) (ret:=0x3f54c) (s:=sr).
     - exact LOOK.
     - exact (conj AX FRAME).
     - eapply CanStep;[exact LOOK|exact XS]. }
   assert (DF2:(reset_temps sr s2) R_DF=s0 R_DF) by (rewrite (strlcpy_ret_preserves_df sr c2 s2 x XS);exact RDF).
   destruct (strcat_length_return s0 sc rest _ _ F RETURN DF2) as (PC & AFTER & AX2).
   rewrite PC;apply NIHere';change (strcat_length_count s0 (reset_temps sr s2));exists rest;exact (conj AFTER (conj AX2 ORIGINAL)).
Qed.
