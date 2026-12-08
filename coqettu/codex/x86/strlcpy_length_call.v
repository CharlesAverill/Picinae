(* Closed composition through the actual CALLstrlen and actual RET. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_strings i386_binary_call i386_bounded_copy i386_memory_copy strlen_i386 strlen_proof.
From Picinae.coqettu.codex.x86 Require Import i386_truncating_memory strlcpy_i386 strlcpy_linked strlcpy_support strlcpy_length.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma strlcpy_strlen_supported:forall sc,code_supported strlen_i386 (strlen_invs sc) strlen_exit.
Proof.
 intros sc [|[[a|i] s] t] NO;try (split;reflexivity).
 unfold strlen_i386,strlen_invs,strlen_exit,at_address in *;destruct a as [|a];[split;reflexivity|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try discriminate).
Qed.
Lemma strlcpy_strlen_disjoint:forall s0 a s t,strlen_i386 s a<>None ->
 strlcpy_invs s0 ((Addr a,s)::t)=None /\strlcpy_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t NO;unfold strlen_i386,strlcpy_invs,strlcpy_exit,at_address in *;destruct a as [|a];[contradiction|].
 repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma strlcpy_strlen_call:forall s0 h k sc,truncating_copy_pre s0 ->models x86typctx sc ->strlcpy_length_frame s0 h k sc ->forall t,
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit true ((Addr 0x3f500,sc)::t).
Proof.
 intros s0 h k sc PRE MDL F t.
 unfold nextinv;intro XP0;eapply exec_subroutine with (Invs2:=closed_invs strlen_i386 (strlen_invs sc)) (xp2:=strlen_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + apply strlcpy_linked_strlen.
   + intros a s ht EX NO;exact (proj1 (strlcpy_strlen_supported sc ((Addr a,s)::ht) NO)).
   + intros xs' tl' EQ;apply strlen_correct_local;rewrite EQ;exact START.
 - apply may_call_closed.
   + apply strlcpy_linked_strlen.
   + apply strlcpy_strlen_supported.
   + apply strlcpy_strlen_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition in POST.
   destruct (strlen_exit ((Addr a,sr)::tl++t)) eqn:EXIT;[|contradiction].
   unfold strlen_exit,at_address in EXIT;apply N.eqb_eq in EXIT;subst a.
   change (strlen_post sc sr) in POST;destruct POST as (FRAME & rest & AX & FIRST).
   assert (LOOK:strlcpy_linked sr 0x3f54c=Some (1,i386_ret)) by (apply strlcpy_linked_strlen;reflexivity).
   pose proof (strlcpy_preserves_df tl (Addr 0x3f500) sc (Addr 0x3f54c) sr XP START) as DF.
   assert (RDF:sr R_DF=s0 R_DF).
   { rewrite <-DF;destruct F as (STOP & H & MEM & SP & DI & SI & BX & RD & WR & CDF);exact CDF. }
   eapply NIStep';[reflexivity|exact LOOK|];intros c2 s2 x XS.
   assert (RETURN:cdecl_returned sc rest (exitof (0x3f54c+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=strlcpy_linked) (ret:=0x3f54c) (s:=sr).
     - exact LOOK.
     - exact (conj AX FRAME).
     - eapply CanStep;[exact LOOK|exact XS]. }
   assert (DF2:(reset_temps sr s2) R_DF=s0 R_DF) by (rewrite (strlcpy_ret_preserves_df sr c2 s2 x XS);exact RDF).
   destruct (strlcpy_length_return s0 h k sc rest _ _ PRE F FIRST RETURN DF2) as [PC AFTER].
   rewrite PC;apply NIHere';exact AFTER.
Qed.
Lemma strlcpy_actual_length_segment:forall s0 s (PRE0:truncating_copy_pre s0) t1,models x86typctx s ->strlcpy_before_length s0 s ->
 nextinv strlcpy_linked (strlcpy_invs s0) strlcpy_exit false ((Addr 0x3158d,s)::t1).
Proof.
 intros s0 s PRE0 t1 MDL (h & k & STOP & H & MEM & SP & DI & SI & BX & RD & WR & DF).
 pose proof (strlcpy_final_written_fits s0 k (proj1 STOP)) as FIT.
 assert (NO:forall depth,depth<=64 ->~overlap 32 (cdecl_arg s0) (k+if negb (memory_copy_count s0=?0) then 1 else 0) (msub 32 (s0 R_ESP) depth) 4).
 { intros depth D;eapply noverlap_shrink;[|exact (truncating_copy_stack_protected s0 depth PRE0 D)];rewrite msub_diag;exact FIT. }
 ISA_invseek;eapply models_after_steps with (t1:=nil);[exact MDL|apply strlcpy_linked_welltyped|].
 intro CMDL;apply (strlcpy_strlen_call s0 h k);[exact PRE0|exact CMDL|].
 unfold strlcpy_length_frame;psimpl.
 split;[exact STOP|]. split;[exact H|].
 unfold strlcpy_call_memory,strlcpy_pic_memory,truncating_copy_memory in *;psimpl.
 rewrite !copy_maybe_zero_store_commute by (apply NO;clear;lia).
 split;[unfold truncating_copy_endmem,truncating_copy_call_seed;rewrite ?setmem_mod_r;reflexivity|].
 repeat split;first[assumption|reflexivity].
Qed.
