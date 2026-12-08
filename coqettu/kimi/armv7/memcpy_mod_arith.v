From Stdlib Require Import NArith Lia.
From Picinae.coqettu.kimi.armv7 Require Import memcpy_stage_arith.
Open Scope N.
Open Scope bool.

Lemma memcpy_stage24_mod_advance n k : k <= n -> n-k < 32 ->
  negb ((if 16 <=? n-k then 1 else 0) =? 0 mod 2^1) = true ->
  negb ((if ((8 <=? n-k) && (n-k <? 16)) || (24 <=? n-k)
         then 1 else 0) =? 0 mod 2^1) = true ->
  k+24 <= n /\ n-(k+24) = (n-k) mod 8.
Proof.
  intros KN REM CF NF. pose proof (memcpy_stage24_bound _ REM CF NF) as B.
  assert (C : n-k = 24 \/ n-k = 25 \/ n-k = 26 \/ n-k = 27 \/
    n-k = 28 \/ n-k = 29 \/ n-k = 30 \/ n-k = 31) by lia.
  destruct C as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E.
  all: split; [lia|].
  all: replace (n-(k+24)) with (n-k-24) by lia;
  rewrite E; reflexivity.
Qed.

Lemma memcpy_stage16_mod_advance n k : k <= n -> n-k < 32 ->
  negb ((if 16 <=? n-k then 1 else 0) =? 0 mod 2^1) = true ->
  negb ((if ((8 <=? n-k) && (n-k <? 16)) || (24 <=? n-k)
         then 1 else 0) =? 0 mod 2^1) = false ->
  k+16 <= n /\ n-(k+16) = (n-k) mod 8.
Proof.
  intros KN REM CF NF. pose proof (memcpy_stage16_bound _ REM CF NF) as B.
  assert (C : n-k = 16 \/ n-k = 17 \/ n-k = 18 \/ n-k = 19 \/
    n-k = 20 \/ n-k = 21 \/ n-k = 22 \/ n-k = 23) by lia.
  destruct C as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E.
  all: split; [lia|].
  all: replace (n-(k+16)) with (n-k-16) by lia;
  rewrite E; reflexivity.
Qed.

Lemma memcpy_stage8_mod_advance n k : k <= n -> n-k < 32 ->
  negb ((if 16 <=? n-k then 1 else 0) =? 0 mod 2^1) = false ->
  negb ((if ((8 <=? n-k) && (n-k <? 16)) || (24 <=? n-k)
         then 1 else 0) =? 0 mod 2^1) = true ->
  k+8 <= n /\ n-(k+8) = (n-k) mod 8.
Proof.
  intros KN REM CF NF. pose proof (memcpy_stage8_bound _ REM CF NF) as B.
  assert (C : n-k = 8 \/ n-k = 9 \/ n-k = 10 \/ n-k = 11 \/
    n-k = 12 \/ n-k = 13 \/ n-k = 14 \/ n-k = 15) by lia.
  destruct C as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E.
  all: split; [lia|].
  all: replace (n-(k+8)) with (n-k-8) by lia;
  rewrite E; reflexivity.
Qed.

Lemma memcpy_stage0_mod_advance n k : k <= n -> n-k < 32 ->
  negb ((if 16 <=? n-k then 1 else 0) =? 0 mod 2^1) = false ->
  negb ((if ((8 <=? n-k) && (n-k <? 16)) || (24 <=? n-k)
         then 1 else 0) =? 0 mod 2^1) = false ->
  k <= n /\ n-k = (n-k) mod 8.
Proof.
  intros KN REM CF NF. pose proof (memcpy_stage0_bound _ REM CF NF) as B.
  assert (C : n-k = 0 \/ n-k = 1 \/ n-k = 2 \/ n-k = 3 \/
    n-k = 4 \/ n-k = 5 \/ n-k = 6 \/ n-k = 7) by lia.
  destruct C as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E.
  all: split; [lia|reflexivity].
Qed.
