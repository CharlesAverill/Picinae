(* strcasestr: shapes of strlen's (level 0) and strncasecmp's (level 1)
   postconditions as seen from strcasestr's calls.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall GrokKeep.
From Grok.proofs Require strlen_proof.
From Grok.proofs Require Import tolower_proof strcasecmp_proof strncasecmp_proof.
From Grok.proofs Require Import strcasestr_defs strcasestr_callees.
Import ARM8Notations.
Open Scope N.

Lemma cs_slpre:
  ∀ sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i a' s t,
  true_inv (get_postcondition cs_prog
             (make_invs 0 cs_prog (invs sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i))
             (make_exits 0 cs_prog (invs sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i)) a' s t) ->
  a' = 0x15f000 /\
  (∃ k, k < 2^64 /\ s R_X0 = k /\ nilfree (cs_M0 sp mem raddr x19 x20 x29) nd k /\
        (cs_M0 sp mem raddr x19 x20 x29) Ⓑ[nd + k] = 0 /\
        s V_MEM64 = cs_M0 sp mem raddr x19 x20 x29 /\ s R_SP = sp ⊖ 48 /\ s R_X30 = 0x15eb40) /\
  s R_X19 = h /\ s R_X20 = nd /\ s R_X21 = x21 /\ s R_X22 = x22 /\ s R_X23 = x23 /\ s R_X29 = sp ⊖ 48.
Proof.
  intros until t. intro PRE.
  destruct_inv 64 PRE.
  destruct PRE as (P & K19 & K20 & K21 & K22 & K23 & K29 & _).
  split. reflexivity. split. exact P. split. exact K19. split. exact K20. split. exact K21. split. exact K22. split. exact K23. exact K29.
Qed.

Lemma cs_ncpre:
  ∀ sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i a' s t,
  true_inv (get_postcondition cs_prog
             (make_invs 1 cs_prog (invs sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i))
             (make_exits 1 cs_prog (invs sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln mc i)) a' s t) ->
  (a' = 0x15f0a4 /\ strncasecmp_post (sp ⊖ 48) mc 0x15eb64 (h + i) nd Ln (h + i) nd Ln x22 x23 (sp ⊖ 48) s) \/
  (a' = 0x15f0ac /\ strncasecmp_post0 (sp ⊖ 48) mc 0x15eb64 Ln (h + i) nd Ln x22 x23 (sp ⊖ 48) s).
Proof.
  intros until t. intro PRE.
  destruct_inv 64 PRE.
  left. split. reflexivity. exact PRE.
  right. split. reflexivity. exact PRE.
Qed.
