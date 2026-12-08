(* Signed i386 division: CDQ reconstruction and mathematical quotient/remainder. *)
Require Import Picinae_i386.
From Stdlib Require Import NArith ZArith Lia.
Open Scope N.
Lemma ofZ64_low32:forall z,ofZ 64 z mod 2^32=ofZ 32 z.
Proof.
  intros z. rewrite <- (ofZ_N2Z 32 (ofZ 64 z)),N2Z_ofZ.
  apply ofZ_mod_pow2;lia.
Qed.
Lemma signed_extend32_value:forall n,toZ 64 (scast 32 64 n)=toZ 32 n.
Proof.
  intros n. unfold scast. apply toZ_ofZ.
  pose proof (toZ_bounds 32 n) as B.
  change (-2147483648<=toZ 32%N n<2147483648)%Z in B.
  change (-9223372036854775808<=toZ 32%N n<9223372036854775808)%Z. lia.
Qed.
Lemma cdq_reassemble32:forall n,n<2^32 ->
  N.lor (N.shiftl (N.shiftr (scast 32 64 n) 32) 32) n=scast 32 64 n.
Proof.
  intros n B. assert (LOW:scast 32 64 n mod 2^32=n).
  { unfold scast. rewrite ofZ64_low32,ofZ_toZ. apply N.mod_small;exact B. }
  change (cbits (N.shiftr (scast 32 64 n) 32) 32 n=scast 32 64 n).
  rewrite cbits_add by exact B. rewrite N.shiftr_div_pow2.
  transitivity ((scast 32 64 n/2^32)*2^32+(scast 32 64 n mod 2^32)).
  - rewrite LOW;reflexivity.
  - rewrite N.mul_comm. symmetry. apply N.div_mod;discriminate.
Qed.
Lemma signed_divide32:forall op n d,n<2^32 ->
  sbop2 op 64 (N.lor (N.shiftl (N.shiftr (scast 32 64 n) 32) 32) n) (scast 32 64 d) mod 2^32=
  ofZ 32 (op (toZ 32 n) (toZ 32 d)).
Proof.
  intros op n d B. rewrite cdq_reassemble32 by exact B.
  unfold sbop2. rewrite !signed_extend32_value. apply ofZ64_low32.
Qed.
Lemma cdq_pcode_reassemble32:forall n,n<2^32 ->
  N.lor ((N.shiftl (N.shiftr (scast 32 64 n) 32 mod 2^32) 32) mod 2^64) n=scast 32 64 n.
Proof.
  intros n NB. pose proof (ofZ_bound 64 (toZ 32 n)) as WB.
  change (scast 32 64 n<2^64) in WB.
  assert (HB:N.shiftr (scast 32 64 n) 32<2^32).
  { rewrite N.shiftr_div_pow2. apply N.div_lt_upper_bound;[discriminate|exact WB]. }
  rewrite (N.mod_small _ _ HB).
  assert (SB:N.shiftl (N.shiftr (scast 32 64 n) 32) 32<2^64).
  { rewrite N.shiftl_mul_pow2. nia. }
  rewrite (N.mod_small _ _ SB). apply cdq_reassemble32;exact NB.
Qed.
Lemma setmem_ofZ64_word32:forall m a z,
  setmem 32 LittleE 4 m a (ofZ 64 z)=setmem 32 LittleE 4 m a (ofZ 32 z).
Proof.
  intros m a z. rewrite <- (setmem_mod_r 32 LittleE 4 m a (ofZ 64 z)) at 1.
  change (setmem 32 LittleE 4 m a (ofZ 64 z mod 2^32)=setmem 32 LittleE 4 m a (ofZ 32 z)).
  rewrite ofZ64_low32;reflexivity.
Qed.
