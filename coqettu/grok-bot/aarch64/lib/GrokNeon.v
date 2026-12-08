(* GrokNeon: tactics that read 8/32-bit lanes out of lifted NEON register values
   (umaxp/orr/cmeq/zip/tbl results) by pushing lane through lor/land/shift/mod/if and
   folding constants.  Used for the memrchr NEON block.
   Model:   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)
From Stdlib Require Import Utf8 NArith Lia Bool.
Require Import Picinae_armv8.
From Grok.lib Require GrokLanes GrokLanesMem.
From Grok.lib Require Import GrokLaneW GrokWords.
Open Scope N.

Ltac isnum x := lazymatch x with N0 => idtac | N.pos _ => idtac end.
Ltac nfold := repeat (match goal with
  | |- context [?f ?a ?b] => isnum a; isnum b;
      lazymatch f with N.div => idtac | N.sub => idtac | N.add => idtac | N.mul => idtac | N.ltb => idtac
        | N.leb => idtac | N.eqb => idtac | N.pow => idtac | N.shiftr => idtac | N.shiftl => idtac
        | N.land => idtac | N.lor => idtac | N.modulo => idtac end;
      let v := eval vm_compute in (f a b) in change (f a b) with v
  | |- context [lane ?w ?a ?k] => isnum w; isnum a; isnum k;
      let v := eval vm_compute in (lane w a k) in change (lane w a k) with v
  end; cbv beta iota).
Ltac wfold := repeat match goal with
  | |- context [N.shiftr ?z ?s mod 2^32] => isnum s;
      let k := eval vm_compute in (s / 32) in change (N.shiftr z s mod 2^32) with (lane 32 z k)
  | |- context [?z mod 2^32] => is_var z; change (z mod 2^32) with (lane 32 z 0)
  | |- context [N.shiftr ?z ?s mod 4294967296] => isnum s;
      let k := eval vm_compute in (s / 32) in change (N.shiftr z s mod 4294967296) with (lane 32 z k)
  | |- context [?z mod 4294967296] => lazymatch z with N.pos _ => fail | N0 => fail | lane _ _ _ => fail | N.lor _ _ => fail | (if _ then _ else _) => fail | _ => idtac end;
      change (z mod 4294967296) with (lane 32 z 0)
  end.
Ltac wrw := repeat first
  [ rewrite lane_lor | rewrite lane_land | rewrite lane_if
  | rewrite lane_shiftl by (try reflexivity; lia) | rewrite lane_shiftr by (try reflexivity; lia)
  | rewrite lane_mod by (try reflexivity; lia) ].
Ltac wclean := repeat first [ rewrite N.land_0_r | rewrite N.land_0_l | rewrite N.lor_0_r | rewrite N.lor_0_l
  | rewrite lane_0 ].

Lemma land_m32: ∀ x, N.land x 4294967295 = x mod 2^32.
Proof. intros. change 4294967295 with (N.ones 32). apply N.land_ones. Qed.
Lemma land_m32_lane: ∀ x k, N.land (lane 32 x k) 4294967295 = lane 32 x k.
Proof. intros. rewrite land_m32. apply N.mod_small, lane_lt. Qed.
Lemma max0: ∀ a b, a < 2^32 -> b < 2^32 ->
  N.lor (if a <? b then b else 0) (if b <=? a then a else 0) = 0 -> a = 0 /\ b = 0.
Proof. intros a b A B H. destruct (N.ltb_spec a b), (N.leb_spec b a); try lia;
  rewrite ?N.lor_0_l, ?N.lor_0_r in H; lia. Qed.
Lemma lor_m32: ∀ a b, N.lor a b mod 4294967296 = N.lor (a mod 4294967296) (b mod 4294967296).
Proof. intros. change 4294967296 with (2^32). apply w_mod_lor. Qed.
Lemma lane32_m: ∀ x k, lane 32 x k mod 4294967296 = lane 32 x k.
Proof. intros. apply N.mod_small, lane_lt. Qed.
Lemma if_same: ∀ (c:bool) (x:N), (if c then x else x) = x.
Proof. destruct c; reflexivity. Qed.
Lemma lane_lane0: ∀ x k, lane 32 (lane 32 x k) 0 = lane 32 x k.
Proof. intros. unfold lane at 1. rewrite N.mul_0_r, N.shiftr_0_r. apply N.mod_small, lane_lt. Qed.
Lemma lane8_eq: ∀ v k, lane 8 v k = GrokLanes.lane8 v k.
Proof. intros. unfold lane, GrokLanes.lane8. change 255 with (N.ones 8). rewrite N.land_ones. reflexivity. Qed.
Lemma lane8_getmem': ∀ w len m a k,
  lane 8 (getmem w LittleE len m a) k = if k <? len then getmem w LittleE 1 m (a + k) else 0.
Proof. intros. rewrite lane8_eq. apply GrokLanesMem.lane8_getmem. Qed.
Lemma max0m: ∀ a b, a < 2^32 -> b < 2^32 ->
  N.lor (if a <? b then b else 0) (if b <=? a then a else 0) mod 4294967296 = 0 -> a = 0 /\ b = 0.
Proof. intros a b A B H. apply max0; try assumption. rewrite N.mod_small in H; [exact H|].
  destruct (N.ltb_spec a b), (N.leb_spec b a); try lia; rewrite ?N.lor_0_l, ?N.lor_0_r; lia. Qed.
Lemma lor0: ∀ a b, N.lor a b = 0 -> a = 0 /\ b = 0.
Proof. intros a b H. split; [eapply N.lor_eq_0_l; exact H|]. rewrite N.lor_comm in H. eapply N.lor_eq_0_l; exact H. Qed.

Ltac wcond := repeat first [ rewrite w_shiftr_lor | rewrite w_shiftr_land | rewrite w_shiftr_if
  | rewrite <- N.land_assoc ]; nfold; repeat rewrite land_m32; wfold.
Ltac simp_goal1 := wfold; wrw; wcond; wrw; nfold; wclean; repeat rewrite land_m32_lane; wclean; wfold;
  repeat (rewrite N.mod_mod by discriminate); repeat rewrite lor_m32; repeat rewrite w_mod_if; repeat rewrite lane32_m;
  repeat rewrite N.mod_0_l by discriminate; nfold; repeat rewrite if_same; wclean; repeat rewrite lane_lane0.
Ltac simp_goal := simp_goal1; simp_goal1; simp_goal1.
Ltac simp_hyp H := revert H; simp_goal; intro H.


(* ---- Stepping NEON code ----
   genall: after a symbolic step, name every non-trivial register value in the
   store with `remember` (keeping its defining equation), so that later steps
   refer to short variables instead of copying the value terms. *)
Ltac genall := repeat match goal with |- context [update _ ?R ?e] =>
  first [ is_var e; fail 1 | lazymatch e with N.pos _ => fail 2 | N0 => fail 2 | _ => idtac end;
          let z := fresh "z" in let E := fresh "E" in remember e as z eqn:E ] end.

(* lane_chain NE: unfold the remembered variables inside NE (a fact about a lane)
   until it talks about memory bytes. *)
Ltac lane_chain NE := repeat (match type of NE with context [lane _ ?v _] => is_var v;
      lazymatch goal with Ev: v = _ |- _ => rewrite Ev in NE end end; simp_hyp NE);
  revert NE; repeat rewrite lane8_getmem'; nfold; intro NE.
(* orr_split H: H : lane 32 v i = 0 with v an OR: split into the two operands' lanes. *)
Ltac orr_split H := let A := fresh "A" in let B := fresh "B" in
  match type of H with lane 32 ?v ?i = 0 => is_var v;
    lazymatch goal with Ev: v = _ |- _ => rewrite Ev in H end end; simp_hyp H; apply lor0 in H; destruct H as (A & B).
(* cmeq_byte H: H : lane 32 v i = 0 with v a CMEQ result: the compared 32-bit lane differs
   from the key; split it into bytes and chase them back to memory (hypothesis NB). *)
Ltac cmeq_byte H := match type of H with lane 32 ?v ?i = 0 => is_var v;
    lazymatch goal with Ev: v = _ |- _ => rewrite Ev in H end end; simp_hyp H;
  match type of H with (if lane 32 ?w ?i =? ?c then _ else _) = 0 =>
    let NE := fresh "NB" in assert (NE: lane 32 w i <> c) by (let Q := fresh "Q" in intro Q; rewrite Q, N.eqb_refl in H; discriminate);
    clear H; rewrite (lane32_bytes w i) in NE; lane_chain NE end.
