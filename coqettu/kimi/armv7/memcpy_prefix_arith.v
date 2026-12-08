From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Lemma memcpy_prefix_cf a : a < 4 ->
  (if negb (((a << 31 ⊖ 1) mod 2^32 .& 2147483648 =? 0))
   then if negb (31 =? 0) then 1 else 0 else 0) =
  if 2 <=? a then 1 else 0.
Proof.
  intro H. assert (C : a = 0 \/ a = 1 \/ a = 2 \/ a = 3) by lia.
  destruct C as [E|[E|[E|E]]]; subst a; reflexivity.
Qed.

Lemma memcpy_prefix_nf a : a < 4 ->
  (if slt 32 ((a << 31) mod 2^32) 0 then 1 else 0) =
  if 1 <=? a mod 2 then 1 else 0.
Proof.
  intro H. assert (C : a = 0 \/ a = 1 \/ a = 2 \/ a = 3) by lia.
  destruct C as [E|[E|[E|E]]]; subst a; reflexivity.
Qed.
