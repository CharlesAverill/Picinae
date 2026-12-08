(* A concrete, terminating comparator witness: MOVE EAX,0 followed by RET.
   This is a handwritten Picinae witness, not another claimed musl export. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_common i386_calls i386_binary_call.
From Picinae.coqettu.codex.x86 Require Import i386_array_callback.
From Stdlib Require Import NArith Lia.
Import X86Notations.
Open Scope N.
Definition callback_zero_code:program:=fun _ a=>
 if a=?0x100000 then Some (5,Move R_EAX (Word 0 32)) else
 if a=?0x100005 then Some (1,i386_ret) else None.
Definition callback_zero_post sc sr:=cdecl_leaf_post sc 0 sr /\sr R_DF=sc R_DF.
Definition callback_zero_invs sc (t:trace):option Prop:=match t with (Addr a,s)::_=>match a with
 |0x100000=>Some (s=sc)
 |0x100005=>Some (callback_zero_post sc s)
 |_=>None end|_=>None end.
Definition callback_zero_exit:=at_address 0x100005.
Lemma callback_zero_welltyped:welltyped_prog x86typctx callback_zero_code.
Proof. Picinae_typecheck. Qed.
Lemma callback_zero_only:forall s a,callback_zero_code s a<>None ->a=0x100000 \/a=0x100005.
Proof.
 intros s a CODE;unfold callback_zero_code in CODE;destruct (a=?0x100000) eqn:E;[left;apply N.eqb_eq;exact E|].
 destruct (a=?0x100005) eqn:R;[right;apply N.eqb_eq;exact R|contradiction].
Qed.
Lemma callback_zero_supported:forall sc,code_supported callback_zero_code (callback_zero_invs sc) callback_zero_exit.
Proof.
 intros sc t NO;destruct t as [|[[a|i] s] tl];try (split;reflexivity).
 unfold callback_zero_code in NO;unfold callback_zero_exit,at_address;destruct (a=?0x100000) eqn:E;[discriminate|].
 destruct (a=?0x100005) eqn:R;[discriminate|];split;[|reflexivity].
 unfold callback_zero_invs;destruct a as [|a];[reflexivity|];repeat (destruct a as [a|a|];cbn in *;try reflexivity;try discriminate).
Qed.
Lemma callback_zero_correct:forall sc t xs,startof t xs=(Addr 0x100000,sc) ->
 satisfies_all callback_zero_code (callback_zero_invs sc) callback_zero_exit (xs::t).
Proof.
 intros sc t xs ENTRY;apply prove_invs.
 - rewrite ostartof_cons.
   assert (AT:nextinv callback_zero_code (callback_zero_invs sc) callback_zero_exit true ((Addr 0x100000,sc)::nil)) by (x86_step;reflexivity).
   exact (eq_rect_r (fun initial=>nextinv callback_zero_code (callback_zero_invs sc) callback_zero_exit true (initial::nil)) AT ENTRY).
 - intros t1 a s t2 UT SPL PRE;clear - PRE;destruct_inv 32 PRE;subst s;repeat x86_step.
   unfold callback_zero_post,cdecl_leaf_post,cdecl_leaf_frame;psimpl;elimstore;psimpl;repeat split;reflexivity.
Qed.
Lemma callback_zero_return:forall key element count Data Protected
 (REFL:forall m,Protected m m) i sc a sr tl,
 comparator_entry_pre key element count Data i sc ->callback_zero_exit ((Addr a,sr)::tl)=true ->
 true_inv (get_postcondition callback_zero_code (callback_zero_invs sc) callback_zero_exit a sr tl) ->
 exists m value,callback_zero_code sr a=Some (1,i386_ret) /\
 cdecl_leaf_post (sc[V_MEM32:=m]) value sr /\sr R_DF=sc R_DF /\
 getmem 32 LittleE 4 m (sc R_ESP)=getmem 32 LittleE 4 (sc V_MEM32) (sc R_ESP) /\
 Data m /\Protected (sc V_MEM32) m /\comparison_word Eq value.
Proof.
 intros key element count Data Protected REFL i sc a sr tl PRE EXIT POST.
 unfold callback_zero_exit,at_address in EXIT;apply N.eqb_eq in EXIT;subst a.
 change (callback_zero_post sc sr) in POST;destruct POST as [LEAF DF].
 exists (sc V_MEM32),0;split;[reflexivity|];split.
 - unfold cdecl_leaf_post,cdecl_leaf_frame in *;psimpl;exact LEAF.
 - split;[exact DF|];split;[reflexivity|];split;[exact (proj2 (proj2 (proj2 (proj2 PRE))))|];split;[apply REFL|reflexivity].
Qed.
Definition array_comparator_zero caller key element count Data Protected
 (REFL:forall m,Protected m m)
 (DIS:forall s,caller s 0x100000=None /\caller s 0x100005=None):
 array_comparator caller 0x100000 key element count Data Protected (fun _=>Eq).
Proof.
 refine {|comparator_code:=callback_zero_code;
  comparator_invs:=fun _ sc=>callback_zero_invs sc;
  comparator_exit:=fun _ _=>callback_zero_exit;
  comparator_welltyped:=callback_zero_welltyped|}.
 - intros a s CODE;destruct (callback_zero_only s a CODE) as [E|E];subst a;[exact (proj1 (DIS s))|exact (proj2 (DIS s))].
 - intros;apply callback_zero_supported.
 - intros qi qs xs tl;destruct xs as [[address|irq] st];reflexivity.
 - intros qi qs xs tl;destruct xs as [[address|irq] st];reflexivity.
 - intros i sc PRE;unfold callback_zero_code;discriminate.
 - intros i sc PRE t xs ENTRY;apply callback_zero_correct;exact ENTRY.
 - intros i sc a sr tl PRE EXIT POST;apply (callback_zero_return key element count Data Protected REFL i sc a sr tl PRE EXIT POST).
Defined.
