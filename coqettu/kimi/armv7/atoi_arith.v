From Stdlib Require Import NArith ZArith Lia.
Require Import Picinae_armv7.
Import ARM7Notations.
Open Scope N.

Definition atoi_space_byte (b : N) : Prop :=
  b = 0x20 \/ (0x9 <= b /\ b <= 0xd).

Definition atoi_digit_byte (b : N) : Prop :=
  0x30 <= b /\ b <= 0x39.

Definition atoi_space_prefix (m : memory) (p k : N) : Prop :=
  forall i, i < k -> atoi_space_byte (m Ⓑ[p+i]).

Definition atoi_digit_prefix (m : memory) (p k : N) : Prop :=
  forall i, i < k -> atoi_digit_byte (m Ⓑ[p+i]).

Lemma atoi_space_prefix_succ m p k :
  atoi_space_prefix m p k -> atoi_space_byte (m Ⓑ[p+k]) ->
  atoi_space_prefix m p (k+1).
Proof.
  intros P H i HI. rewrite N.add_1_r in HI.
  apply N.lt_succ_r, N.le_lteq in HI. destruct HI as [LT|EQ].
  - apply P, LT.
  - subst i. exact H.
Qed.

Lemma atoi_digit_prefix_succ m p k :
  atoi_digit_prefix m p k -> atoi_digit_byte (m Ⓑ[p+k]) ->
  atoi_digit_prefix m p (k+1).
Proof.
  intros P H i HI. rewrite N.add_1_r in HI.
  apply N.lt_succ_r, N.le_lteq in HI. destruct HI as [LT|EQ].
  - apply P, LT.
  - subst i. exact H.
Qed.

Lemma atoi_digit_of_test b :
  b < 2^8 -> b ⊖ 0x30 <= 9 -> atoi_digit_byte b.
Proof.
  intros B H. destruct (N.lt_ge_cases b 0x30) as [LT|GE].
  - exfalso. pose proof (msub_add 32 b 0x30) as E.
    rewrite !N.mod_small in E by lia. lia.
  - rewrite msub_sub in H by exact GE.
    rewrite N.mod_small in H by lia.
    unfold atoi_digit_byte. lia.
Qed.

Lemma atoi_test_of_digit b :
  atoi_digit_byte b -> b ⊖ 0x30 <= 9.
Proof.
  intros [LO HI]. rewrite msub_sub by exact LO.
  rewrite N.mod_small by lia. lia.
Qed.

Fixpoint atoi_acc (m : memory) (p : N) (k : nat) : N :=
  match k with
  | O => 0
  | S j => (2 * ((5 * atoi_acc m p j) mod 2^32)) ⊖ (m Ⓑ[p+N.of_nat j] - 0x30)
  end.

Lemma atoi_acc_bound m p k : atoi_acc m p k < 2^32.
Proof. destruct k; cbn [atoi_acc]; [lia|apply msub_lt]. Qed.

Lemma atoi_acc_step m p k :
  atoi_digit_byte (m Ⓑ[p+N.of_nat k]) ->
  atoi_acc m p (S k) =
    (2 * ((5 * atoi_acc m p k) mod 2^32)) ⊖ (m Ⓑ[p+N.of_nat k] ⊖ 0x30).
Proof.
  intros D. cbn [atoi_acc].
  rewrite (msub_sub 32 (m Ⓑ[p+N.of_nat k]) 0x30)
    by (unfold atoi_digit_byte in D; lia).
  rewrite (N.mod_small (m Ⓑ[p+N.of_nat k] - 0x30) (2^32))
    by (unfold atoi_digit_byte in D; lia).
  reflexivity.
Qed.
