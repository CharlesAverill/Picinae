(* memrchr (both paths): arithmetic lemmas and VC closers for memrchr_proof.v.
   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokLaneW GrokWords GrokNeon.
From Grok.proofs Require Import memrchr_defs memrchr_lib memrchr_full_defs.
Import ARM8Notations.
Open Scope N.
Lemma mf_tail_x2 z p k: z mod 2^64 = k -> 0 < p -> p + k < 2^64 -> msub 64 (z + p) 1 = p + k - 1.
Proof.
  intros Z P PK. unfold msub. rewrite (N.mod_small 1) by lia.
  pose proof (N.div_mod z (2^64) ltac:(discriminate)) as D.
  replace (z + p + (2^64 - 1)) with ((p + k - 1) + (z / 2^64 + 1) * 2^64) by lia.
  rewrite N.mod_add by discriminate. apply N.mod_small. lia.
Qed.

Lemma mf_add16 a b k: a mod 2^64 = k -> b mod 2^64 = 2^64 - 16 -> 16 <= k -> (a + b) mod 2^64 = k - 16.
Proof.
  intros A B K. rewrite N.add_mod by discriminate. rewrite A, B.
  replace (k + (2^64 - 16)) with ((k - 16) + 1 * 2^64) by lia.
  rewrite N.mod_add by discriminate. apply N.mod_small.
  pose proof (N.mod_lt a (2^64) ltac:(discriminate)). lia.
Qed.

Lemma mf_byte m a: m Ⓑ[a] .& 255 = m Ⓑ[a].
Proof.
  change 255 with (N.ones 8). rewrite N.land_ones. apply N.mod_small. apply getmem_bound.
Qed.

Lemma nomatch_block m p c b k n: 16 <= k -> b = p + (k - 16) ->
  (∀ i, i < 16 -> m Ⓑ[b + i] .& 255 ≠ c) ->
  nomatch_above m p c k n -> nomatch_above m p c (k - 16) n.
Proof.
  intros K -> B NM i H1 H2. destruct (N.lt_ge_cases i k) as [LT|GE].
  - specialize (B (i - (k - 16)) ltac:(lia)). rewrite mf_byte in B.
    replace (p + (k - 16) + (i - (k - 16))) with (p + i) in B by lia. exact B.
  - apply NM; lia.
Qed.

Lemma mf_divfacts n: 16 * ((n - 15) / 16) <= n - 15 /\ n - 15 < 16 * N.succ ((n - 15) / 16).
Proof. split. apply N.mul_div_le; discriminate. apply N.mul_succ_div_gt; discriminate. Qed.

(* NEON test 0x15e8e0 reached with X5 = z mod 2^64 = 0 (fmov x5,d31 after umaxp): all 16
   bytes of the block differ from the key (hypotheses NB). *)
Ltac mf_bytes z29 H5 :=
  let L := fresh "L" in let L0 := fresh "L0" in let L1 := fresh "L1" in
  assert (L: ∀ k, k < 2 -> lane 32 z29 k = 0) by
    (intros k K; rewrite <- (lane_0 32 k), <- H5, lane_mod by (try reflexivity; lia);
     destruct (N.ltb_spec k (64/32)); [reflexivity|lia]);
  pose proof (L 0 ltac:(lia)) as L0; pose proof (L 1 ltac:(lia)) as L1; clear L;
  lazymatch goal with Ev: z29 = _ |- _ => rewrite Ev in L0, L1 end; simp_hyp L0; simp_hyp L1;
  apply max0 in L0; [|apply lane_lt..]; apply max0 in L1; [|apply lane_lt..];
  let O0 := fresh "O" in let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in
  destruct L0 as (O0 & O1), L1 as (O2 & O3); clear H5;
  orr_split O0; orr_split O1; orr_split O2; orr_split O3;
  repeat match goal with H: lane 32 ?v _ = 0 |- _ => is_var v; lazymatch goal with Ev: v = N.land (N.lor _ _) _ |- _ => orr_split H end end;
  repeat match goal with H: lane 32 ?v _ = 0 |- _ => cmeq_byte H end.

Ltac mf_bclose MEM := first [ assumption | (rewrite <- MEM; assumption)
  | (rewrite N.add_0_r; first [assumption | (rewrite <- MEM; assumption)]) ].

(* tail loop 0x15e8f8: byte p+k-1 does not match, continue with k-1 *)
Ltac mrf_next k NM BC BC0 :=
  unfold mrf_tail; assert (XP: k <> 0) by (intro; subst k; apply BC; f_equal; lia);
  rewrite c8_small in BC0; exists (k - 1); split; [lia|]; split; [rewrite msub1 by lia; lia|];
  repeat split; try assumption; try reflexivity;
  apply nomatch_step; [lia | apply not_eq_sym; exact BC0 | exact NM].

(* entry: case split on n <= 14 (scalar loop) *)
Ltac mrf_n15 := match goal with BC: (if 14 <=? ?n then _ else _) .| _ = _ |- _ =>
    destruct (14 <=? n) eqn:E1; destruct (n =? 14) eqn:E2; cbn in BC; try discriminate;
    bools_to_props_mr end.

(* The CMEQ key lanes come out of the stepper as shifted copies of the byte key cc
   (e.g. cc<<96>>96 .| (cc<<64>>96 .| ...)); these normalise them back to cc. *)
Lemma mf_sh_id: ∀ a k, N.shiftr (N.shiftl a k) k = a.
Proof. intros. rewrite N.shiftl_mul_pow2, N.shiftr_div_pow2, N.div_mul; [reflexivity | apply N.pow_nonzero; discriminate]. Qed.
Lemma mf_sh_small: ∀ a m k, a < 256 -> 8 + m <= k -> N.shiftr (N.shiftl a m) k = 0.
Proof.
  intros a m k A K. rewrite N.shiftl_mul_pow2, N.shiftr_div_pow2. apply N.div_small.
  apply N.lt_le_trans with (2^8 * 2^m). apply N.mul_lt_mono_pos_r. apply N.neq_0_lt_0, N.pow_nonzero; discriminate. exact A.
  rewrite <- N.pow_add_r. apply N.pow_le_mono_r; [discriminate | exact K].
Qed.
Lemma mf_sh_small0: ∀ a k, a < 256 -> 8 <= k -> N.shiftr a k = 0.
Proof. intros a k A K. rewrite <- (N.shiftl_0_r a). apply mf_sh_small; [exact A | rewrite N.add_0_r; exact K]. Qed.

Ltac mf_ccnorm cc CC :=
  (* only the byte facts (_ ≠ key) are rewritten; side conditions are closed numerically,
     never by lia over the (large) stepped context *)
  repeat match goal with H: _ ≠ ?b |- _ => match b with context [N.shiftr (N.shiftl cc ?k) ?k] =>
    rewrite (mf_sh_id cc k) in H end end;
  repeat match goal with H: _ ≠ ?b |- _ => match b with context [N.shiftr (N.shiftl cc ?m) ?k] =>
    rewrite (mf_sh_small cc m k CC) in H by (apply N.leb_le; reflexivity) end end;
  repeat match goal with H: _ ≠ ?b |- _ => match b with context [N.shiftr cc ?k] =>
    rewrite (mf_sh_small0 cc k CC) in H by (apply N.leb_le; reflexivity) end end;
  repeat match goal with H: _ ≠ ?b |- _ => match b with context [N.lor ?x 0] =>
    rewrite (N.lor_0_r x) in H end end.

(* VBLOCK closer: all 16 bytes of the block, from the NB hypotheses. *)
Ltac mf_block16 X3 cc CC :=
  mf_ccnorm cc CC;
  let i := fresh "i" in let I := fresh "I" in let HI := fresh "HI" in intros i I; rewrite X3;
  assert (HI: i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/
              i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15) by (clear - I; lia);
  repeat (destruct HI as [->|HI]; [assumption|]); subst i; assumption.

(* X3 after the post-indexed load, in either form the simplifier leaves. *)
Lemma mf_mod_wrap: ∀ a t, t < 2^64 -> a = t + 2^64 -> a mod 2^64 = t.
Proof.
  intros a t T ->. replace (t + 2^64) with (t + 1 * 2^64) by lia.
  rewrite N.mod_add by discriminate. apply N.mod_small; exact T.
Qed.

(* The optimised program is well typed (used by memrchr_proof and strrchr_callees). *)
Lemma mf_opt_welltyped: welltyped_prog arm8typctx memrchr_opt.
Proof. Picinae_typecheck. Qed.

(* Split NEON block (0x15e89c -> 0x15e8cc -> 0x15e8e0).
   mf_nb_close: close `x .& 255 ≠ cc` from a byte fact whose address is equal by lia. *)
Ltac mf_nb_close cc DV :=
  match goal with NB: N.land ?x 255 ≠ cc |- N.land ?y 255 ≠ cc =>
    replace y with x; [exact NB | f_equal; clear - DV; lia] end.
(* first half: prove mf_lanes for the four CMEQ results *)
(* name a CMEQ result that genall left as a term (cmeq_byte needs a variable with a defining equation) *)
Ltac mf_name x := first [ is_var x | let v := fresh "zl" in let E := fresh "Ezl" in remember x as v eqn:E ].
Ltac mf_lanes_prove cc CC DV :=
  lazymatch goal with |- mf_lanes _ _ _ ?a ?b ?c ?d => mf_name a; mf_name b; mf_name c; mf_name d end;
  unfold mf_lanes; repeat split;
  let H := fresh "H" in intro H; cmeq_byte H; mf_ccnorm cc CC; mf_nb_close cc DV.
(* second half: a byte of the block, from mf_lanes and the lane facts left by mf_bytes *)
Ltac mf_lane_close := match goal with A: _ -> ?G |- ?G => apply A; assumption end.
Ltac mf_block16_lanes LN :=
  unfold mf_lanes in LN;
  repeat match type of LN with _ /\ _ => let A := fresh "A" in destruct LN as (A & LN) end;
  let i := fresh "i" in let I := fresh "I" in let HI := fresh "HI" in intros i I;
  assert (HI: i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/
              i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15) by (clear - I; lia);
  repeat (destruct HI as [->|HI]; [mf_lane_close|]); subst i; mf_lane_close.

(* ---- split NEON block, 0x15e89c..0x15e8bc (mf_zips) and 0x15e8bc..0x15e8cc (mf_lanes) ---- *)
Lemma mf_eq_of_ne: ∀ x y:N, (∀ k, x ≠ k -> y ≠ k) -> x = y.
Proof. intros x y H. destruct (N.eq_dec x y) as [E|E]; [exact E | exfalso; exact (H y E eq_refl)]. Qed.
(* a memory byte is already below 256 *)
Lemma mf_byte255: ∀ (m:memory) a, N.land (getmem 64 LittleE 1 m a) 255 = getmem 64 LittleE 1 m a.
Proof.
  intros. change 255 with (N.ones 8). rewrite N.land_ones. apply N.mod_small.
  exact (getmem_bound 64 LittleE 1 m a).
Qed.
(* bytes of the TBL result, chased back to memory (the top byte, shifted down from bit 120,
   comes without the .& 255 mask) *)
Ltac mf_tbl_prove DV :=
  lazymatch goal with |- mf_tbl _ _ ?a => mf_name a end;
  unfold mf_tbl; repeat split;
  apply mf_eq_of_ne; let k := fresh "k" in let H := fresh "H" in intros k H;
  lane_chain H;
  first [ mf_nb_close k DV
        | rewrite mf_byte255;
          match goal with NB: ?x ≠ k |- ?y ≠ k => replace y with x; [exact NB | f_equal; clear - DV; lia] end ].
(* lanes of the ZIP results, chased back to the TBL result (facts L : lane 8 v31 k = byte, from mf_tbl) *)
Ltac mf_zips_prove DV :=
  lazymatch goal with |- mf_zips _ _ ?a ?b ?c ?d => mf_name a; mf_name b; mf_name c; mf_name d end;
  unfold mf_zips; repeat split;
  apply mf_eq_of_ne; let k := fresh "k" in let H := fresh "H" in intros k H;
  match type of H with lane 32 ?v ?i ≠ _ => rewrite (lane32_bytes v i) in H; lane_chain H end;
  (* H now names one byte of the TBL result: replace it by its mf_tbl fact *)
  match type of H with context [lane 8 ?w ?i] =>
    lazymatch goal with L: lane 8 w i = _ |- _ => rewrite L in H end end;
  rewrite <- N.land_assoc, N.land_diag in H;
  mf_nb_close k DV.
