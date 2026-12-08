Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import
 i386_common i386_stack i386_stack2 i386_stack4 i386_deep_stack i386_memory
 i386_binary_call i386_strings i386_byte_copy i386_byte_copy_word i386_search_arith
 i386_calls i386_call_pair i386_zero_call pc_thunk_ax_i386 memset_i386 memset_support memset_proof.
From Picinae.coqettu.codex.x86 Require Import i386_bounded_copy i386_bounded_copy_call stpncpy_i386 stpncpy_support.
From Stdlib Require Import NArith Lia Bool.
Import X86Notations.
Open Scope N.
Lemma bounded_copy_terminated_word:forall s0 h k (z:bool) depth,
 bounded_copy_pre s0 ->k+(if z then 1 else 0)<=bounded_copy_count s0 ->depth<=64 ->
 getmem 32 LittleE 4 (bounded_copy_terminated s0 h k z) (msub 32 (s0 R_ESP) depth)=
 getmem 32 LittleE 4 (bounded_copy_seed s0 h) (msub 32 (s0 R_ESP) depth).
Proof.
 intros s0 h k z depth PRE K DEP.
 change (getmem 32 LittleE 4 (copy_maybe_zero (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k z (bounded_copy_seed s0 h)) (msub 32 (s0 R_ESP) depth)=getmem 32 LittleE 4 (bounded_copy_seed s0 h) (msub 32 (s0 R_ESP) depth)).
 apply copy_maybe_zero_frame. eapply noverlap_shrink;
 [|exact (bounded_copy_stack_protected s0 depth PRE DEP)]. rewrite msub_diag;exact K.
Qed.
Lemma bounded_copy_got_word:forall s0 h,
 getmem 32 LittleE 4 (bounded_copy_seed s0 h) (msub 32 (s0 R_ESP) 32)=0xb4f9c.
Proof.
 intros s0 [j|];unfold bounded_copy_seed,bounded_copy_init;
 rewrite ?deep_saved_word_frame by lia;rewrite getmem_setmem by lia;reflexivity.
Qed.
Lemma bounded_copy_pad_entry:forall s0 h k (z:bool),
 bounded_copy_pre s0 ->k+(if z then 1 else 0)<=bounded_copy_count s0 ->
 setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4 (bounded_copy_terminated s0 h k z) (msub 32 (s0 R_ESP) 52) (bounded_copy_count s0-k))
 (msub 32 (s0 R_ESP) 56) 0)
 (msub 32 (s0 R_ESP) 60) ((cdecl_arg s0+k) mod 2^32))
 (msub 32 (s0 R_ESP) 64) 0x313e6=bounded_copy_pad_memory s0 h k z.
Proof.
 intros s0 h k z PRE K. unfold bounded_copy_pad_memory,bounded_copy_call_base.
 change (setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4
 (setmem 32 LittleE 4 (copy_maybe_zero (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k z (bounded_copy_seed s0 h))
 (msub 32 (s0 R_ESP) 52) (bounded_copy_count s0-k))
 (msub 32 (s0 R_ESP) 56) 0)
 (msub 32 (s0 R_ESP) 60) ((cdecl_arg s0+k) mod 2^32))
 (msub 32 (s0 R_ESP) 64) 0x313e6=copy_maybe_zero (s0 V_MEM32) (binary_arg2 s0) (cdecl_arg s0) k z (bounded_copy_call_base s0 h k)).
 rewrite !copy_maybe_zero_store_commute by
 (eapply noverlap_shrink;[rewrite msub_diag;exact K|apply bounded_copy_stack_protected;[exact PRE|lia]]).
 reflexivity.
Qed.
Lemma bounded_copy_pad_return_address:forall s0 h k (z:bool),
 bounded_copy_pre s0 ->k+(if z then 1 else 0)<=bounded_copy_count s0 ->
 getmem 32 LittleE 4 (bounded_copy_pad_memory s0 h k z) (msub 32 (s0 R_ESP) 64)=0x313e6.
Proof.
 intros s0 h k z PRE K. rewrite bounded_copy_pad_memory_word by (try exact PRE;try exact K;lia).
 unfold bounded_copy_call_base;rewrite getmem_setmem by lia;reflexivity.
Qed.
Lemma bounded_copy_memset_return:forall s0 h k (z:bool) sc m value x se,
 bounded_copy_pre s0 ->models x86typctx sc ->k+(if z then 1 else 0)<=bounded_copy_count s0 ->
 bounded_copy_callee_frame s0 h k z sc ->
 memset_result sc m ->cdecl_returned (sc[V_MEM32:=m]) value x se ->se R_DF=0 ->
 x=Addr 0x313e6 /\stpncpy_frame s0 m 60 se /\
 bounded_copy_result s0 h k (sc R_EDI) m /\se R_ESI=(cdecl_arg s0+k) mod 2^32.
Proof.
 intros s0 h k z sc m value x se PRE MDL K F RESULT RETURN DF2.
 pose proof (bounded_copy_callee_pre s0 h k z sc PRE K MDL F) as CPRE.
 pose proof (bounded_copy_callee_result s0 h k z sc m PRE K F RESULT) as COPY.
 pose proof (memset_return_address sc m CPRE RESULT) as RA.
 destruct F as (MEM & SP & SI & BX & DF & RD & WR).
 unfold cdecl_returned in RETURN;simpl_stores in RETURN.
 destruct RETURN as (PC & AX & ESP & MEMORY & EBX & ESI & EDI & EBP & READ & WRITE).
 rewrite RA,MEM,SP,bounded_copy_pad_return_address in PC by assumption.
 split;[exact PC|]. split.
 - unfold stpncpy_frame. rewrite MEMORY,ESP,READ,WRITE,SP,RD,WR;psimpl.
   repeat split;first[reflexivity|exact DF2].
 - split;[exact COPY|]. rewrite ESI;exact SI.
Qed.
Lemma stpncpy_memset_disjoint:forall s0 a s t,memset_i386 s a<>None ->
 stpncpy_invs s0 ((Addr a,s)::t)=None /\stpncpy_exit ((Addr a,s)::t)=false.
Proof.
 intros s0 a s t CODE. unfold memset_i386,stpncpy_invs,stpncpy_exit,at_address in *.
 destruct a as [|a];[contradiction|]. repeat (destruct a as [a|a|];cbn in *;try (split;reflexivity);try contradiction).
Qed.
Lemma stpncpy_memset_call:forall s0 sc h k z,
 bounded_copy_pre s0 ->models x86typctx sc ->bounded_copy_callee_frame s0 h k z sc ->
 bounded_copy_stop s0 k ->bounded_copy_history k h ->k+(if z then 1 else 0)<=bounded_copy_count s0 ->forall t,
 nextinv stpncpy_linked (stpncpy_invs s0) stpncpy_exit true ((Addr 0x75e19,sc)::t).
Proof.
 intros s0 sc h k z PRE MDL FRAME STOP HIST FIT t.
 pose proof (bounded_copy_callee_pre s0 h k z sc PRE FIT MDL FRAME) as CPRE.
 unfold nextinv;intro XP0. eapply exec_subroutine with
 (Invs2:=closed_invs memset_i386 (memset_invs sc)) (xp2:=memset_exit).
 - intros tl xs START. eapply satisfies_all_closed_pmono.
   + apply stpncpy_linked_memset.
   + intros a s ht EX NO. exact (proj1 (zero_memset_supported sc ((Addr a,s)::ht) NO)).
   + intros xs' tl' EQ. apply memset_correct_local;[exact CPRE|]. rewrite EQ;exact START.
 - apply may_call_closed.
   + apply stpncpy_linked_memset.
   + apply zero_memset_supported.
   + apply stpncpy_memset_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST. unfold get_postcondition in POST.
   destruct (memset_exit ((Addr a,sr)::tl++t)) eqn:EXIT;[|contradiction].
   assert (SITE:a=0x75e8f \/a=0x75ebc).
   { unfold memset_exit,at_address in EXIT. apply orb_true_iff in EXIT.
     destruct EXIT as [E|E];apply N.eqb_eq in E;[left|right];exact E. }
   assert (MPOST:memset_post sc sr) by (destruct SITE as [E|E];subst a;exact POST).
   pose proof (stpncpy_noassign_df tl (Addr 0x75e19) sc (Addr a) sr XP START) as DF.
   assert (RDF:sr R_DF=0) by (rewrite <-DF;exact (proj1 (proj2 (proj2 (proj2 (proj2 FRAME)))))).
   assert (LOOK:stpncpy_linked sr a=Some (1,i386_ret)).
   { apply stpncpy_linked_memset. destruct SITE as [E|E];subst a;reflexivity. }
   assert (NOI:effinv true stpncpy_linked (stpncpy_invs s0) stpncpy_exit ((Addr a,sr)::tl++t)=None)
     by (destruct SITE as [E|E];subst a;reflexivity).
   eapply NIStep';[exact NOI|exact LOOK|]. intros c2 s2 x XS.
   assert (RETURN:cdecl_returned (sc[V_MEM32:=sr V_MEM32]) (cdecl_arg sc) (exitof (a+1) x) (reset_temps sr s2)).
   { eapply cdecl_ret_step with (p:=stpncpy_linked) (ret:=a) (s:=sr).
     - exact LOOK.
     - exact (proj1 MPOST).
     - eapply CanStep;[exact LOOK|exact XS]. }
   assert (RDF2:(reset_temps sr s2) R_DF=0).
   { apply (zero_ret_df sr c2 s2 x XS RDF). }
   destruct (bounded_copy_memset_return s0 h k z sc (sr V_MEM32) _ _ _ PRE MDL FIT FRAME
     (proj2 MPOST) RETURN RDF2) as (PC & F & RESULT & SI).
   rewrite PC. apply NIHere'. change (stpncpy_after s0 (reset_temps sr s2)).
   unfold stpncpy_after. exists h,k,(sc R_EDI).
   pose proof (proj1 (proj2 (proj2 (proj2 RETURN)))) as MEMORY. simpl_stores in MEMORY.
   rewrite MEMORY. exact (conj F (conj STOP (conj HIST (conj RESULT SI)))).
Qed.
