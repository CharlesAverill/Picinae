(* Closed composition through actual memcpy code and its actual machine RET. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_memory_copy memcpy_i386 memcpy_support memcpy_proof i386_zero_call mempcpy_support.
From Picinae.coqettu.codex.x86 Require Import lsearch_i386 i386_array_search lsearch_memory lsearch_world lsearch_support lsearch_program lsearch_copy_memory lsearch_copy_return.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Lemma lsearch_memcpy_disjoint:forall s0 order a s tl,memcpy_i386 s a<>None ->
 lsearch_invs s0 order ((Addr a,s)::tl)=None /\lsearch_exit ((Addr a,s)::tl)=false.
Proof.
 intros s0 order a s tl CODE;unfold memcpy_i386,lsearch_invs,lsearch_exit,at_address in *.
 destruct a as [|a];[contradiction|];repeat(destruct a as [a|a|];cbn in *;try(split;reflexivity);try contradiction).
Qed.
Lemma lsearch_actual_memcpy:forall s0 order (body:lsearch_body s0 order) seed sc,
 lsearch_pre s0 ->lsearch_insert_pre s0 ->linear_prefix order (linear_count s0) ->lsearch_world s0 seed ->models x86typctx sc ->lsearch_copy_frame s0 seed 64 sc ->forall t,
 nextinv(lsearch_linked s0 order body)(lsearch_invs s0 order) lsearch_exit true ((Addr 0x75dad,sc)::t).
Proof.
 intros s0 order body seed sc PRE INSERT PREFIX WORLD MDL F t.
 pose proof(lsearch_memcpy_pre s0 seed sc PRE INSERT MDL F) as CPRE.
 assert (EXT:prog_subset memcpy_i386 (lsearch_linked s0 order body)).
 { intros s a q LOOK;apply lsearch_linked_static;apply lsearch_static_linked_memcpy;exact LOOK. }
 unfold nextinv;intro XP0;eapply exec_subroutine with(Invs2:=closed_invs memcpy_i386 (memcpy_invs sc))(xp2:=memcpy_exit).
 - intros tl xs START;eapply satisfies_all_closed_pmono.
   + exact EXT.
   + intros a s h EX NO;exact(proj1(mempcpy_memcpy_supported sc ((Addr a,s)::h) NO)).
   + intros xs' tl' EQ;apply memcpy_correct_local;[exact CPRE|exact(eq_trans EQ START)].
 - apply may_call_closed.
   + exact EXT.
   + apply mempcpy_memcpy_supported.
   + apply lsearch_memcpy_disjoint.
   + intros [[a|i] st] tl;reflexivity.
   + intros [[a|i] st] tl;reflexivity.
 - intros a sr tl START XP UT POST;unfold get_postcondition in POST.
   destruct(memcpy_exit ((Addr a,sr)::tl++t))eqn:EXIT;[|contradiction].
   unfold memcpy_exit,at_address in EXIT;apply N.eqb_eq in EXIT;subst a.
   assert(LOOK:(lsearch_linked s0 order body) sr 0x75de6=Some(1,i386_ret)) by (apply EXT;reflexivity).
   rewrite LOOK in POST.
   rewrite(closed_invs_code memcpy_i386 (memcpy_invs sc) 0x75de6 sr (tl++t) (1,i386_ret) eq_refl) in POST.
   change(memcpy_post sc sr) in POST;destruct POST as[LEAF DF].
   pose proof(lsearch_memcpy_disjoint s0 order 0x75de6 sr (tl++t) ltac:(discriminate)) as[INONE EXFALSE].
   eapply NIStep';[|exact LOOK|].
   { unfold effinv,effexit;rewrite INONE,EXFALSE,LOOK;reflexivity. }
   intros c2 s2 x XS.
   assert(RETURN:cdecl_returned(memory_copy_reference sc)(cdecl_arg sc)(exitof(0x75de6+1)x)(reset_temps sr s2)).
   { eapply cdecl_ret_step;[exact LOOK|exact LEAF|eapply CanStep;[exact LOOK|exact XS]]. }
   assert(RDF:(reset_temps sr s2)R_DF=0) by (apply(zero_ret_df sr c2 s2 x XS DF)).
   destruct(lsearch_memcpy_return s0 order seed sc _ _ PRE INSERT PREFIX WORLD MDL F RETURN RDF) as[PC AFTER].
   rewrite PC;apply NIHere';change(lsearch_after_copy s0 order(reset_temps sr s2));exact AFTER.
Qed.
