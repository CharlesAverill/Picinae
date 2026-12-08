(* Agreement of modular parser results with representable signed integers. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_bits.
From Stdlib Require Import NArith ZArith Lia.
Open Scope N.
Lemma decimal_signed_result32:forall v (neg:bool),
 (if neg then v<=2^31 else v<2^31) ->
 toZ 32 (if neg then msub 32 0 v else v mod 2^32)=(if neg then -Z.of_N v else Z.of_N v)%Z.
Proof.
 intros v neg B;destruct neg;cbn beta iota in *.
 - destruct (N.eq_dec v 0) as [ZERO|NZ];[subst v;reflexivity|].
   rewrite msub_0_l,(N.mod_small v (2^32)) by lia.
   rewrite (N.mod_small (2^32-v) (2^32)) by lia.
   pose proof (proj1 (toZ_neg 32 (2^32-v))) as NEG.
   rewrite (N.mod_small (2^32-v) (2^32)) in NEG by (clear - B NZ;lia).
   assert (SIGN:2^31<=2^32-v) by (clear - B NZ;lia).
   specialize (NEG SIGN).
   rewrite NEG.
   rewrite N2Z.inj_sub by (clear - B;lia).
   change (4294967296-Z.of_N v-4294967296=-Z.of_N v)%Z.
   clear;lia.
 - rewrite (N.mod_small v (2^32)) by lia;apply toZ32_small;exact B.
Qed.
Lemma decimal_signed_result64:forall v (neg:bool),
 (if neg then v<=2^63 else v<2^63) ->
 toZ 64 (if neg then msub 64 0 v else v mod 2^64)=(if neg then -Z.of_N v else Z.of_N v)%Z.
Proof.
 intros v neg B;destruct neg;cbn beta iota in *.
 - destruct (N.eq_dec v 0) as [ZERO|NZ];[subst v;reflexivity|].
   rewrite msub_0_l,(N.mod_small v (2^64)) by lia.
   rewrite (N.mod_small (2^64-v) (2^64)) by lia.
   pose proof (proj1 (toZ_neg 64 (2^64-v))) as NEG.
   rewrite (N.mod_small (2^64-v) (2^64)) in NEG by (clear - B NZ;lia).
   assert (SIGN:2^63<=2^64-v) by (clear - B NZ;lia).
   specialize (NEG SIGN).
   rewrite NEG.
   rewrite N2Z.inj_sub by (clear - B;lia).
   change (18446744073709551616-Z.of_N v-18446744073709551616=-Z.of_N v)%Z.
   clear;lia.
 - pose proof (proj1 (toZ_nonneg 64 v)) as POS.
   rewrite (N.mod_small v (2^64)) in POS by (clear - B;lia).
   rewrite (N.mod_small v (2^64)) by (clear - B;lia);apply POS;change (v<2^63);exact B.
Qed.
