(* strdup: strlen's proof replayed inside strdup's abstract program (prog
   contains strdup, strlen and malloc), at level 0 of strdup's family.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokBits GrokStep GrokAbsProg.
From Grok.lifted Require strlen_armv8.
From Grok.proofs Require Import strdup_defs.
Import ARM8Notations.
Open Scope N.

Lemma dup_sf: ∀ sp mem raddr x19 x29 q ql lsp lmem mk q' ql' s0,
  same_invset_family (dup_invs sp mem raddr x19 x29 q ql lsp lmem mk) (mal_invs q' ql' s0).
Proof. intros. reflexivity. Qed.

Lemma dup_sf2: ∀ sp mem raddr x19 x29 q ql lsp lmem mk lsp' lmem' mk',
  same_invset_family (dup_invs sp mem raddr x19 x29 q ql lsp lmem mk) (dup_invs sp mem raddr x19 x29 q ql lsp' lmem' mk').
Proof. intros. reflexivity. Qed.

Theorem strlen_in_strdup:
  ∀ prog s sp mem raddr x19 x29 q ql lsp lmem mk t xs'
    (P0: prog_subset strlen_armv8.strlen_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x15efa8, s)) (B0: q < 2^64)
    (X0: s R_X0 = q) (MEM: s V_MEM64 = lmem) (SP: s R_SP = lsp) (X30: s R_X30 = 0x15edb4) (X19: s R_X19 = q),
  satisfies_all prog (make_invs 0 prog (dup_invs sp mem raddr x19 x29 q ql lsp lmem mk))
                     (make_exits 0 prog (dup_invs sp mem raddr x19 x29 q ql lsp lmem mk)) (xs'::t).
Proof.
  intros.
  apply prove_invs.
  - simpl. match goal with |- nextinv _ _ _ _ (?x1 :: nil) => replace x1 with (Addr 0x15efa8, s) by (symmetry; exact ENTRY) end. sub_here P0.
    repeat split; assumption.
  - intros. apply getpre_tot in PRE.
    clear - P0 PRE.
    destruct_inv 64 PRE.
    + (* entry *)
      destruct PRE as (X0 & P64 & MEM & SP & X30 & X19).
      repeat sub_step P0.
      exists 0. repeat split; try assumption.
      all: first [ apply nilfree_0 | rewrite N.add_0_r; symmetry; apply N.mod_small; exact P64 ].
    + (* byte loop until X1 is 8-aligned *)
      destruct PRE as (k & KLT & X0 & X1 & NF & MEM & SP & X30 & X19).
      repeat sub_step P0.
      * exists k. repeat split; assumption.
      * apply cbnz32_true in BC0; [|apply byte_lt32].
        exists ((k+1) mod 2^64). repeat split; try assumption.
        apply mp2_mod_lt. apply ptr_adv.
        eapply nilfree_mono. apply mod64_le. apply nilfree_succ; assumption.
      * apply cbnz32_false in BC0; [|apply byte_lt32].
        exists k. repeat split; assumption.
    + (* aligned word loop *)
      destruct PRE as (k & KLT & X0 & X1 & NF & X4 & MEM & SP & X30 & X19).
      repeat sub_step P0.
      * exists ((k+8) mod 2^64). repeat split; try assumption.
        apply mp2_mod_lt. apply ptr_adv.
        eapply nilfree_mono. apply mod64_le.
        intros i Hi. destruct (N.lt_ge_cases i k). apply NF; assumption.
        pose proof (haszero_test_zero _ (qword_lt64 lmem (q+k)) BC (i-k) ltac:(lia)) as H8.
        rewrite byte_of_qword in H8 by lia. replace (q + k + (i - k)) with (q + i) in H8 by lia.
        exact H8.
      * exists k. repeat split; assumption.
    + (* final byte loop *)
      destruct PRE as (k & KLT & X0 & X1 & NF & MEM & SP & X30 & X19).
      repeat sub_step P0.
      * apply cbnz32_true in BC; [|apply byte_lt32].
        exists ((k+1) mod 2^64). repeat split; try assumption.
        apply mp2_mod_lt. apply ptr_adv.
        eapply nilfree_mono. apply mod64_le. apply nilfree_succ; assumption.
      * apply cbnz32_false in BC; [|apply byte_lt32].
        exists k. repeat split; assumption.
Qed.
