(* a64l: shape of strchr's postcondition as seen from a64l's level-2 call.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall GrokKeep.
From Grok.proofs Require strchr_callees.
From Grok.proofs Require Import a64l_defs.
Import ARM8Notations.
Open Scope N.

Lemma a6q_pre:
  ∀ sp mem raddr x19 x20 x21 x22 x29 p mc cc n acc a' s t,
  true_inv (get_postcondition a6_prog
             (make_invs 2 a6_prog (invs sp mem raddr x19 x20 x21 x22 x29 p mc cc n acc))
             (make_exits 2 a6_prog (invs sp mem raddr x19 x20 x21 x22 x29 p mc cc n acc)) a' s t) ->
  a' = 0x15ebf0 /\ strchr_callees.strchr_post (sp ⊖ 48) mc 0x13b118 TBL cc (sp ⊖ 48) s /\
  s R_X19 = 6 * n /\ s R_X20 = p + n /\ s R_X21 = acc /\ s R_X22 = TBL.
Proof.
  intros until t. intro PRE.
  destruct_inv 64 PRE.
  destruct PRE as (P & K19 & K20 & K21 & K22 & _).
  split. reflexivity. split. exact P. split. exact K19. split. exact K20. split. exact K21. exact K22.
Qed.
