From Stdlib Require Import NArith Lia.
Open Scope N.
Open Scope bool.

Ltac memcpy_reflect :=
  repeat match goal with
  | [H : (_ <=? _) = true |- _] => apply N.leb_le in H
  | [H : (_ <=? _) = false |- _] => apply N.leb_gt in H
  | [H : (_ <? _) = true |- _] => apply N.ltb_lt in H
  | [H : (_ <? _) = false |- _] => apply N.ltb_ge in H
  end.

Lemma memcpy_stage24_bound r : r < 32 ->
  negb ((if 16 <=? r then 1 else 0) =? 0 mod 2^1) = true ->
  negb ((if ((8 <=? r) && (r <? 16)) || (24 <=? r)
         then 1 else 0) =? 0 mod 2^1) = true ->
  24 <= r.
Proof.
  intros H CF NF.
  destruct (16 <=? r) eqn:C16; simpl in CF; try discriminate.
  destruct (8 <=? r) eqn:C8; destruct (r <? 16) eqn:C8_16;
    destruct (24 <=? r) eqn:C24; simpl in NF; try discriminate;
    memcpy_reflect; lia.
Qed.

Lemma memcpy_stage16_bound r : r < 32 ->
  negb ((if 16 <=? r then 1 else 0) =? 0 mod 2^1) = true ->
  negb ((if ((8 <=? r) && (r <? 16)) || (24 <=? r)
         then 1 else 0) =? 0 mod 2^1) = false ->
  16 <= r /\ r < 24.
Proof.
  intros H CF NF.
  destruct (16 <=? r) eqn:C16; simpl in CF; try discriminate.
  destruct (8 <=? r) eqn:C8; destruct (r <? 16) eqn:C8_16;
    destruct (24 <=? r) eqn:C24; simpl in NF; try discriminate;
    memcpy_reflect; lia.
Qed.

Lemma memcpy_stage8_bound r : r < 32 ->
  negb ((if 16 <=? r then 1 else 0) =? 0 mod 2^1) = false ->
  negb ((if ((8 <=? r) && (r <? 16)) || (24 <=? r)
         then 1 else 0) =? 0 mod 2^1) = true ->
  8 <= r /\ r < 16.
Proof.
  intros H CF NF.
  destruct (16 <=? r) eqn:C16; simpl in CF; try discriminate.
  destruct (8 <=? r) eqn:C8; destruct (r <? 16) eqn:C8_16;
    destruct (24 <=? r) eqn:C24; simpl in NF; try discriminate;
    memcpy_reflect; lia.
Qed.

Lemma memcpy_stage0_bound r : r < 32 ->
  negb ((if 16 <=? r then 1 else 0) =? 0 mod 2^1) = false ->
  negb ((if ((8 <=? r) && (r <? 16)) || (24 <=? r)
         then 1 else 0) =? 0 mod 2^1) = false ->
  r < 8.
Proof.
  intros H CF NF.
  destruct (16 <=? r) eqn:C16; simpl in CF; try discriminate.
  destruct (8 <=? r) eqn:C8; destruct (r <? 16) eqn:C8_16;
    destruct (24 <=? r) eqn:C24; simpl in NF; try discriminate;
    memcpy_reflect; lia.
Qed.

Lemma memcpy_stage24_advance n k : k <= n -> n-k < 32 ->
  negb ((if 16 <=? n-k then 1 else 0) =? 0 mod 2^1) = true ->
  negb ((if ((8 <=? n-k) && (n-k <? 16)) || (24 <=? n-k)
         then 1 else 0) =? 0 mod 2^1) = true ->
  k+24 <= n /\ n-(k+24) < 16.
Proof.
  intros KN REM CF NF. pose proof (memcpy_stage24_bound _ REM CF NF). lia.
Qed.

Lemma memcpy_stage16_advance n k : k <= n -> n-k < 32 ->
  negb ((if 16 <=? n-k then 1 else 0) =? 0 mod 2^1) = true ->
  negb ((if ((8 <=? n-k) && (n-k <? 16)) || (24 <=? n-k)
         then 1 else 0) =? 0 mod 2^1) = false ->
  k+16 <= n /\ n-(k+16) < 16.
Proof.
  intros KN REM CF NF. pose proof (memcpy_stage16_bound _ REM CF NF). lia.
Qed.

Lemma memcpy_stage8_advance n k : k <= n -> n-k < 32 ->
  negb ((if 16 <=? n-k then 1 else 0) =? 0 mod 2^1) = false ->
  negb ((if ((8 <=? n-k) && (n-k <? 16)) || (24 <=? n-k)
         then 1 else 0) =? 0 mod 2^1) = true ->
  k+8 <= n /\ n-(k+8) < 16.
Proof.
  intros KN REM CF NF. pose proof (memcpy_stage8_bound _ REM CF NF). lia.
Qed.

Lemma memcpy_stage0_advance n k : k <= n -> n-k < 32 ->
  negb ((if 16 <=? n-k then 1 else 0) =? 0 mod 2^1) = false ->
  negb ((if ((8 <=? n-k) && (n-k <? 16)) || (24 <=? n-k)
         then 1 else 0) =? 0 mod 2^1) = false ->
  k <= n /\ n-k < 16.
Proof.
  intros KN REM CF NF. pose proof (memcpy_stage0_bound _ REM CF NF). lia.
Qed.

Lemma memcpy_madd_cancel_strict n1 n2 a b k :
  a+n1 <= 2^32 -> b+n2 <= 2^32 -> k < n1 -> k < n2 ->
  (a+k) mod 2^32 = (b+k) mod 2^32 -> a = b.
Proof.
  intros AN BN KN1 KN2 H. rewrite !N.mod_small in H by lia. lia.
Qed.

Lemma memcpy_nonzero_of_bcc r : r < 32 ->
  negb ((if r mod 32 =? 0 then 1 else 0) =? 0 mod 2^1) = false ->
  0 < r.
Proof.
  intros H BC. rewrite N.mod_small in BC by exact H.
  destruct (r =? 0) eqn:Z; simpl in BC; try discriminate.
  apply N.eqb_neq in Z. lia.
Qed.
