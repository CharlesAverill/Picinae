From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
Import ARM7Notations.
Open Scope N.

Lemma memcpy_sp4 sp : 40 <= sp -> sp < 2^32 -> sp⊖4 = sp⊖40+36.
Proof. intros H1 H2. rewrite !msub_sub by lia. rewrite !N.mod_small by lia. lia. Qed.

Lemma memcpy_sp8 sp : 40 <= sp -> sp < 2^32 -> sp⊖8 = sp⊖40+32.
Proof. intros H1 H2. rewrite !msub_sub by lia. rewrite !N.mod_small by lia. lia. Qed.

Lemma memcpy_sp12 sp : 40 <= sp -> sp < 2^32 -> sp⊖12 = sp⊖40+28.
Proof. intros H1 H2. rewrite !msub_sub by lia. rewrite !N.mod_small by lia. lia. Qed.

Lemma memcpy_sp40_add sp off : 40 <= sp -> sp < 2^32 -> off <= 40 ->
  sp⊖40+off = sp⊖(40-off).
Proof. intros H1 H2 H3. rewrite !msub_sub by lia. rewrite !N.mod_small by lia. lia. Qed.
