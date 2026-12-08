(* Verified comparator bodies for actual indirect CALL / machine RET composition.
   A callback implementation supplies its own code, invariant proof and complete
   return/frame specification. No comparator result is supplied as a search
   stopping witness. A concrete returning implementation is proved separately. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition comparison_word order value:=match order with
 |Eq=>value=0
 |Lt=>2^31<=value<2^32
 |Gt=>0<value<2^31
 end.
Definition comparator_entry_pre key element count (Data:memory->Prop) i sc:=
 i<count /\models x86typctx sc /\cdecl_arg sc=key /\binary_arg2 sc=element i /\Data (sc V_MEM32).
Record array_comparator (caller:program) entry key element count
 (Data:memory->Prop) (Protected:memory->memory->Prop) (order:N->comparison):Type:={
 comparator_code:program;
 comparator_invs:N->store->trace->option Prop;
 comparator_exit:N->store->trace->bool;
 comparator_welltyped:welltyped_prog x86typctx comparator_code;
 comparator_disjoint:forall a s,comparator_code s a<>None ->caller s a=None;
 comparator_supported:forall i sc,code_supported comparator_code (comparator_invs i sc) (comparator_exit i sc);
 comparator_head:forall i sc xs tl,comparator_invs i sc (xs::tl)=comparator_invs i sc (xs::nil);
 comparator_exit_head:forall i sc xs tl,comparator_exit i sc (xs::tl)=comparator_exit i sc (xs::nil);
 comparator_entry_code:forall i sc,comparator_entry_pre key element count Data i sc ->comparator_code sc entry<>None;
 comparator_correct:forall i sc,comparator_entry_pre key element count Data i sc ->forall t xs,
  startof t xs=(Addr entry,sc) ->satisfies_all comparator_code (comparator_invs i sc) (comparator_exit i sc) (xs::t);
 comparator_return:forall i sc a sr tl,
  comparator_entry_pre key element count Data i sc ->comparator_exit i sc ((Addr a,sr)::tl)=true ->
  true_inv (get_postcondition comparator_code (comparator_invs i sc) (comparator_exit i sc) a sr tl) ->
  exists m value,comparator_code sr a=Some (1,i386_ret) /\
   cdecl_leaf_post (sc[V_MEM32:=m]) value sr /\sr R_DF=sc R_DF /\
   getmem 32 LittleE 4 m (sc R_ESP)=getmem 32 LittleE 4 (sc V_MEM32) (sc R_ESP) /\
   Data m /\Protected (sc V_MEM32) m /\comparison_word (order i) value
}.
Lemma comparison_word_bound:forall order value,comparison_word order value ->value<2^32.
Proof. intros order value;destruct order;unfold comparison_word;intros;clear - H;lia. Qed.
Lemma comparison_word_zero:forall order value,comparison_word order value ->(value=0 <->order=Eq).
Proof. intros order value;destruct order;unfold comparison_word;intros;split;intros;first[reflexivity|assumption|discriminate|clear - H H0;lia]. Qed.
Lemma comparator_closed_correct:forall caller entry key element count Data Protected order
 (body:array_comparator caller entry key element count Data Protected order) prog
 (EXT:prog_subset (comparator_code _ _ _ _ _ _ _ _ body) prog) i sc
 (PRE:comparator_entry_pre key element count Data i sc) t xs
 (ENTRY:startof t xs=(Addr entry,sc)),
 satisfies_all prog
  (closed_invs (comparator_code _ _ _ _ _ _ _ _ body) (comparator_invs _ _ _ _ _ _ _ _ body i sc))
  (comparator_exit _ _ _ _ _ _ _ _ body i sc) (xs::t).
Proof.
 intros caller entry key element count Data Protected order body prog EXT i sc PRE t xs ENTRY.
 eapply satisfies_all_closed_pmono;[exact EXT| |].
 - intros a s h EX NO;exact (proj1 (comparator_supported _ _ _ _ _ _ _ _ body i sc ((Addr a,s)::h) NO)).
 - intros xs' t' START;apply (comparator_correct _ _ _ _ _ _ _ _ body i sc PRE);exact (eq_trans START ENTRY).
Qed.
