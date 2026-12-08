(* Scalar bridges for the actual index, mask and branch instructions. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_byte_set.
From Stdlib Require Import NArith Lia Bool.
Open Scope N.
Lemma byte_set_index_machine:forall c,N.shiftr c 5=byte_set_index c.
Proof. intro c;unfold byte_set_index;rewrite N.shiftr_div_pow2;reflexivity. Qed.
Lemma byte_set_shift_machine:forall c,N.shiftl 1 (c mod 32)=2^byte_set_bit c.
Proof. intro c;rewrite N.shiftl_mul_pow2,N.mul_1_l;reflexivity. Qed.
Lemma byte_set_lookup_zero:forall m table P c,byte_set_rep m table P ->c<256 ->
 N.land (2^byte_set_bit c) (getmem 32 LittleE 4 m (table+4*byte_set_index c))=0 <->~P c.
Proof.
 intros m table P c REP C;rewrite N.land_comm,land_power2_zero.
 change (byte_set_has m table c=false <->~P c);rewrite <-(REP c C).
 destruct (byte_set_has m table c);split;discriminate || contradiction || reflexivity.
Qed.
Lemma byte_set_lookup_nonzero:forall m table P c,byte_set_rep m table P ->c<256 ->
 N.land (2^byte_set_bit c) (getmem 32 LittleE 4 m (table+4*byte_set_index c))<>0 ->P c.
Proof.
 intros m table P c REP C NZ;destruct (byte_set_has m table c) eqn:BIT;[apply (REP c C);exact BIT|].
 exfalso;apply NZ;apply (byte_set_lookup_zero m table P c REP C).
 intro PC;apply (REP c C) in PC;rewrite BIT in PC;discriminate.
Qed.
