(* The32-byte local character set used by musl's string-span scanners. *)
Require Import Picinae_i386.
From Picinae.coqettu.codex.x86 Require Import i386_memory.
From Stdlib Require Import NArith Lia Bool.
Open Scope N.
Definition byte_set_index (c:N):=c/32.
Definition byte_set_bit (c:N):=c mod 32.
Definition byte_set_has (m:memory) (table c:N):=N.testbit (getmem 32 LittleE 4 m (table+4*byte_set_index c)) (byte_set_bit c).
Definition byte_set_insert (m:memory) (table c:N):=setmem 32 LittleE 4 m (table+4*byte_set_index c)
 (N.lor (getmem 32 LittleE 4 m (table+4*byte_set_index c)) (2^byte_set_bit c)).
Lemma byte_set_index_bound:forall c,c<256 ->byte_set_index c<8.
Proof. intros c C;unfold byte_set_index;apply N.div_lt_upper_bound;lia. Qed.
Lemma byte_set_bit_bound:forall c,byte_set_bit c<32.
Proof. intros c;apply N.mod_lt;discriminate. Qed.
Lemma byte_set_parts_injective:forall b c,byte_set_index b=byte_set_index c ->byte_set_bit b=byte_set_bit c ->b=c.
Proof.
 intros b c I B;unfold byte_set_index in I;unfold byte_set_bit in B.
 pose proof (N.div_mod b 32 ltac:(discriminate));pose proof (N.div_mod c 32 ltac:(discriminate));lia.
Qed.
Lemma byte_set_insert_has:forall m table c b,c<256 ->b<256 ->
 byte_set_has (byte_set_insert m table c) table b=(byte_set_has m table b || (c=?b))%bool.
Proof.
 intros m table c b C B;unfold byte_set_has,byte_set_insert.
 destruct (N.eq_dec (byte_set_index c) (byte_set_index b)) as [SAME|DIFFERENT].
 - rewrite SAME,getmem_setmem by (clear;lia).
   rewrite N.mod_pow2_bits_low by apply byte_set_bit_bound.
   rewrite N.lor_spec,N.pow2_bits_eqb.
   assert (EQ:(byte_set_bit c=?byte_set_bit b)=(c=?b)).
   { destruct (N.eq_dec c b) as [E|NE];[subst b;rewrite !N.eqb_refl;reflexivity|].
     rewrite (proj2 (N.eqb_neq c b) NE);apply N.eqb_neq;intro EB;apply NE;apply byte_set_parts_injective;assumption. }
   rewrite EQ;reflexivity.
 - rewrite getmem_noverlap.
   + assert (NE:c<>b) by (intro E;subst b;contradiction).
     rewrite (proj2 (N.eqb_neq c b) NE),Bool.orb_false_r;reflexivity.
   + apply noverlap_symmetry;apply (distinct_wide_cells table 8 (byte_set_index c) (byte_set_index b));first[clear;lia|apply byte_set_index_bound;assumption|exact DIFFERENT].
Qed.
Lemma byte_set_insert_frame:forall m table c,c<256 ->memory_region_frame m (byte_set_insert m table c) table 32.
Proof.
 intros m table c C;unfold byte_set_insert.
 apply (memory_region_frame_step m m table _ 8 (byte_set_index c));[apply byte_set_index_bound;exact C|intros a n NO;reflexivity].
Qed.
Lemma land_power2_zero:forall a j,N.land a (2^j)=0 <->N.testbit a j=false.
Proof.
 intros a j;split.
 - intro E;apply (f_equal (fun x=>N.testbit x j)) in E;rewrite N.land_spec,N.pow2_bits_true,Bool.andb_true_r,N.bits_0 in E;exact E.
 - intro E;apply N.bits_inj_0;intro i;rewrite N.land_spec,N.pow2_bits_eqb.
   destruct (N.eq_dec j i) as [SAME|NE].
   + subst i;rewrite E;reflexivity.
   + rewrite (proj2 (N.eqb_neq j i) NE),Bool.andb_false_r;reflexivity.
Qed.
Definition byte_set_rep (m:memory) table (P:N->Prop):=forall c,c<256 ->(byte_set_has m table c=true <->P c).
Lemma byte_set_rep_insert:forall m table P c,byte_set_rep m table P ->c<256 ->
 byte_set_rep (byte_set_insert m table c) table (fun b=>P b \/c=b).
Proof.
 intros m table P c REP C b B;rewrite byte_set_insert_has by assumption.
 rewrite Bool.orb_true_iff,N.eqb_eq,(REP b B);reflexivity.
Qed.
Lemma getmem_zero_bytes:forall m p n,(forall i,i<n ->getmem 32 LittleE 1 m (p+i)=0) ->getmem 32 LittleE n m p=0.
Proof.
 intros m p n;induction n using N.peano_ind;intro ZERO;[apply getmem_0|].
 replace (N.succ n) with (n+1) in * by (clear;lia);rewrite getmem_split;cbn beta iota.
 rewrite IHn by (intros i I;apply ZERO;clear - I;lia).
 rewrite ZERO by (clear;lia);reflexivity.
Qed.
Lemma byte_set_zero_rep:forall m table,(forall i,i<32 ->getmem 32 LittleE 1 m (table+i)=0) ->byte_set_rep m table (fun _=>False).
Proof.
 intros m table ZERO c C;unfold byte_set_has.
 assert (WORD:getmem 32 LittleE 4 m (table+4*byte_set_index c)=0).
 { apply getmem_zero_bytes;intros i I;replace (table+4*byte_set_index c+i) with (table+(4*byte_set_index c+i)) by (clear;lia).
   apply ZERO;pose proof (byte_set_index_bound c C);clear - H I;lia. }
 rewrite WORD,N.bits_0;split;discriminate || contradiction.
Qed.
