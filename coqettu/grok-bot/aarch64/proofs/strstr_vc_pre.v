(* strstr: shape of the strchr return state as seen from the strstr family.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokStep.
From Grok.proofs Require strchr_callees.
From Grok.proofs Require Import strstr_defs.
Import ARM8Notations.
Open Scope N.

Lemma ssq_pre:
  ∀ sp mem raddr x29 h n hl nl mc cc a' s t,
  true_inv (get_postcondition ss_prog
             (make_invs 2 ss_prog (invs sp mem raddr x29 h n hl nl mc cc))
             (make_exits 2 ss_prog (invs sp mem raddr x29 h n hl nl mc cc)) a' s t) ->
  a' = 0x15ebf0 /\ strchr_callees.strchr_post (sp ⊖ 32) mc 0x15f6a8 h cc (sp ⊖ 32) s.
Proof.
  intros until t. intro PRE.
  destruct_inv 64 PRE.
  split. reflexivity. exact PRE.
Qed.
