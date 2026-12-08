From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import memcpy_stage_arith.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Lemma memcpy_madd_cancel_bounded n1 n2 a b k :
  a < 2^32 -> b < 2^32 ->
  a+n1 <= 2^32 -> b+n2 <= 2^32 -> k <= n1 -> k <= n2 ->
  (a+k) mod 2^32 = (b+k) mod 2^32 -> a = b.
Proof.
  intros HA HB AN BN KN1 KN2 H.
  destruct (N.eq_dec k 0) as [K0|K0].
  { subst k. rewrite !N.add_0_r, !N.mod_small in H by assumption. exact H. }
  assert (AK : a+k <= 2^32) by lia.
  assert (BK : b+k <= 2^32) by lia.
  destruct (N.eq_dec (a+k) (2^32)) as [EA|EA];
    destruct (N.eq_dec (b+k) (2^32)) as [EB|EB].
  - lia.
  - rewrite EA, N.mod_same in H by lia.
    rewrite N.mod_small in H by lia. lia.
  - rewrite EB, N.mod_same in H by lia.
    rewrite N.mod_small in H by lia. lia.
  - rewrite !N.mod_small in H by lia. lia.
Qed.

Lemma memcpy_cf4 r : r < 32 ->
  (if negb (((r << 30 ⊖ 1) mod 2^32 .& 2147483648 =? 0))
   then if negb (30 =? 0) then 1 else 0 else 0) =
  if 4 <=? r mod 8 then 1 else 0.
Proof.
  intro H.
  assert (C : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
    r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/
    r = 12 \/ r = 13 \/ r = 14 \/ r = 15 \/ r = 16 \/ r = 17 \/
    r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/
    r = 24 \/ r = 25 \/ r = 26 \/ r = 27 \/ r = 28 \/ r = 29 \/
    r = 30 \/ r = 31) by lia.
  repeat (destruct C as [E|C]; [subst r; reflexivity|]).
  subst r; reflexivity.
Qed.

Lemma memcpy_nf2 r : r < 32 ->
  (if slt 32 ((r << 30) mod 2^32) 0 then 1 else 0) =
  if 2 <=? r mod 4 then 1 else 0.
Proof.
  intro H.
  assert (C : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
    r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/
    r = 12 \/ r = 13 \/ r = 14 \/ r = 15 \/ r = 16 \/ r = 17 \/
    r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/
    r = 24 \/ r = 25 \/ r = 26 \/ r = 27 \/ r = 28 \/ r = 29 \/
    r = 30 \/ r = 31) by lia.
  repeat (destruct C as [E|C]; [subst r; reflexivity|]).
  subst r; reflexivity.
Qed.

Definition memcpy_stage2_bytes r :=
  (if 4 <=? r mod 8 then 4 else 0) + (if 2 <=? r mod 4 then 2 else 0).

Lemma memcpy_stage2_mod_advance n k k0 : k0 <= k -> k <= n -> n-k0 < 32 ->
  n-k = (n-k0) mod 8 ->
  negb ((if 4 <=? (n-k0) mod 8 then 1 else 0) =? 0 mod 2^1) = true \/
  negb ((if 4 <=? (n-k0) mod 8 then 1 else 0) =? 0 mod 2^1) = false ->
  negb ((if 2 <=? (n-k0) mod 4 then 1 else 0) =? 0 mod 2^1) = true \/
  negb ((if 2 <=? (n-k0) mod 4 then 1 else 0) =? 0 mod 2^1) = false ->
  k+memcpy_stage2_bytes (n-k0) <= n /\
  n-(k+memcpy_stage2_bytes (n-k0)) = (n-k0) mod 2.
Proof.
  intros K0 KN REM0 REM8 [CF|CF] [NF|NF].
  all: assert (C : n-k0 = 0 \/ n-k0 = 1 \/ n-k0 = 2 \/ n-k0 = 3 \/
    n-k0 = 4 \/ n-k0 = 5 \/ n-k0 = 6 \/ n-k0 = 7 \/
    n-k0 = 8 \/ n-k0 = 9 \/ n-k0 = 10 \/ n-k0 = 11 \/
    n-k0 = 12 \/ n-k0 = 13 \/ n-k0 = 14 \/ n-k0 = 15 \/
    n-k0 = 16 \/ n-k0 = 17 \/ n-k0 = 18 \/ n-k0 = 19 \/
    n-k0 = 20 \/ n-k0 = 21 \/ n-k0 = 22 \/ n-k0 = 23 \/
    n-k0 = 24 \/ n-k0 = 25 \/ n-k0 = 26 \/ n-k0 = 27 \/
    n-k0 = 28 \/ n-k0 = 29 \/ n-k0 = 30 \/ n-k0 = 31) by lia.
  all: destruct C as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  all: rewrite E in CF, NF, REM8; simpl in CF, NF, REM8; try discriminate.
  all: unfold memcpy_stage2_bytes; rewrite E; simpl; split; lia.
Qed.

Lemma memcpy_stage2_6_advance n k k0 : k0 <= k -> k <= n -> n-k0 < 32 ->
  n-k = (n-k0) mod 8 ->
  negb ((if 4 <=? (n-k0) mod 8 then 1 else 0) =? 0 mod 2^1) = true ->
  negb ((if 2 <=? (n-k0) mod 4 then 1 else 0) =? 0 mod 2^1) = true ->
  k+6 <= n /\ n-(k+6) = (n-k0) mod 2.
Proof.
  intros K0 KN REM0 REM8 CF NF.
  pose proof (memcpy_stage2_mod_advance _ _ _ K0 KN REM0 REM8
    (or_introl CF) (or_introl NF)) as A.
  unfold memcpy_stage2_bytes in A.
  destruct (4 <=? (n-k0) mod 8) eqn:C4; destruct (2 <=? (n-k0) mod 4) eqn:C2;
    simpl in CF, NF; try discriminate; simpl in A; exact A.
Qed.

Lemma memcpy_stage2_4_advance n k k0 : k0 <= k -> k <= n -> n-k0 < 32 ->
  n-k = (n-k0) mod 8 ->
  negb ((if 4 <=? (n-k0) mod 8 then 1 else 0) =? 0 mod 2^1) = true ->
  negb ((if 2 <=? (n-k0) mod 4 then 1 else 0) =? 0 mod 2^1) = false ->
  k+4 <= n /\ n-(k+4) = (n-k0) mod 2.
Proof.
  intros K0 KN REM0 REM8 CF NF.
  pose proof (memcpy_stage2_mod_advance _ _ _ K0 KN REM0 REM8
    (or_introl CF) (or_intror NF)) as A.
  unfold memcpy_stage2_bytes in A.
  destruct (4 <=? (n-k0) mod 8) eqn:C4; destruct (2 <=? (n-k0) mod 4) eqn:C2;
    simpl in CF, NF; try discriminate; simpl in A; exact A.
Qed.

Lemma memcpy_stage2_2_advance n k k0 : k0 <= k -> k <= n -> n-k0 < 32 ->
  n-k = (n-k0) mod 8 ->
  negb ((if 4 <=? (n-k0) mod 8 then 1 else 0) =? 0 mod 2^1) = false ->
  negb ((if 2 <=? (n-k0) mod 4 then 1 else 0) =? 0 mod 2^1) = true ->
  k+2 <= n /\ n-(k+2) = (n-k0) mod 2.
Proof.
  intros K0 KN REM0 REM8 CF NF.
  pose proof (memcpy_stage2_mod_advance _ _ _ K0 KN REM0 REM8
    (or_intror CF) (or_introl NF)) as A.
  unfold memcpy_stage2_bytes in A.
  destruct (4 <=? (n-k0) mod 8) eqn:C4; destruct (2 <=? (n-k0) mod 4) eqn:C2;
    simpl in CF, NF; try discriminate; simpl in A; exact A.
Qed.

Lemma memcpy_stage2_0_advance n k k0 : k0 <= k -> k <= n -> n-k0 < 32 ->
  n-k = (n-k0) mod 8 ->
  negb ((if 4 <=? (n-k0) mod 8 then 1 else 0) =? 0 mod 2^1) = false ->
  negb ((if 2 <=? (n-k0) mod 4 then 1 else 0) =? 0 mod 2^1) = false ->
  k <= n /\ n-k = (n-k0) mod 2.
Proof.
  intros K0 KN REM0 REM8 CF NF.
  pose proof (memcpy_stage2_mod_advance _ _ _ K0 KN REM0 REM8
    (or_intror CF) (or_intror NF)) as A.
  unfold memcpy_stage2_bytes in A.
  destruct (4 <=? (n-k0) mod 8) eqn:C4; destruct (2 <=? (n-k0) mod 4) eqn:C2;
    simpl in CF, NF; try discriminate; simpl in A; rewrite !N.add_0_r in A; exact A.
Qed.
