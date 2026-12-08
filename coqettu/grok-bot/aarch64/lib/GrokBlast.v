(* GrokBlast: bit-blasting equalities of N expressions built from lor, land,
   shiftl, shiftr and constants over byte-sized variables (b < 256), by testbit
   case analysis on the bit index (enumerated below 64, generic above).
   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia Bool Btauto.
Open Scope N.

Lemma tb_byte_hi: ∀ x k, x < 256 -> 8 <= k -> N.testbit x k = false.
Proof.
  intros x k X K. apply N.bits_above_log2.
  destruct (N.eq_dec x 0) as [->|NZ]. simpl. lia.
  apply N.log2_lt_pow2. lia. eapply N.lt_le_trans. exact X.
  change 256 with (2^8). apply N.pow_le_mono_r; lia.
Qed.

Lemma tb_const_hi: ∀ c k, N.size c <= k -> N.testbit c k = false.
Proof.
  intros c k H. destruct c as [|p]. reflexivity.
  apply N.bits_above_log2. rewrite N.size_log2 in H by discriminate. lia.
Qed.

Ltac tb_rw :=
  repeat match goal with
  | |- context [N.testbit (N.lor ?a ?b) ?j] => rewrite (N.lor_spec a b j)
  | |- context [N.testbit (N.land ?a ?b) ?j] => rewrite (N.land_spec a b j)
  | |- context [N.testbit (N.shiftr ?a ?n) ?j] => rewrite (N.shiftr_spec' a n j)
  | |- context [N.testbit (N.shiftl ?a ?n) ?j] =>
      first [ rewrite (N.shiftl_spec_high' a n j) by lia | rewrite (N.shiftl_spec_low a n j) by lia ]
  | H: ?x < 256 |- context [N.testbit ?x ?k] => rewrite (tb_byte_hi x k H) by lia
  | |- context [N.testbit (Npos ?c) ?k] =>
      rewrite (tb_const_hi (Npos c) k) by (vm_compute N.size; lia)
  | |- context [N.testbit 0 ?k] => rewrite (N.bits_0 k)
  end.

(* enumerate j < 64; above that everything must vanish *)
Ltac bb_low :=
  cbn [N.of_nat Pos.of_succ_nat Pos.succ]; tb_rw; simpl; tb_rw; simpl;
  try btauto; try reflexivity.

Lemma bb_enum: forall (P: N -> Prop),
  (forall n:nat, (n < 64)%nat -> P (N.of_nat n)) -> forall j, j < 64 -> P j.
Proof. intros P H j J. rewrite <- (N2Nat.id j). apply H. lia. Qed.

Ltac bitblast :=
  apply N.bits_inj; let j := fresh "j" in intro j;
  let JL := fresh "JL" in
  destruct (N.lt_ge_cases j 64) as [JL|JL];
  [ revert j JL; apply bb_enum;
    let n := fresh "n" in let NL := fresh "NL" in intros n NL;
    do 64 (destruct n as [|n]; [bb_low|]); exfalso; lia
  | tb_rw; reflexivity ].
