(* Combinatorics on words behind musl's two-way strstr (src/string/strstr.c,
   twoway_strstr), in a form the machine-level proof can use directly.

   A word is a function x : N -> N with length l (x j is meaningful for
   j < l).  The suffix starting at position a is s_a = x[a..l).

   - lexlt lt a b: s_a is lexicographically smaller than s_b for the
     letter order lt (a proper prefix is smaller).  beaten lt a b W: the
     same, decided by a letter strictly before position W.
   - maxsuf lt i: no suffix is larger than s_i.
   - Maximal-suffix computation (musl's two loops): msinv is the loop
     invariant over the state (I, jp, k, p) with I = ip+1, window
     W = jp+k; ms_eq / ms_keep / ms_new are the three branches, ms_init the
     start and ms_exit the result (maximal suffix with period p and no
     smaller period).
   - cft: the critical factorization property of i = max(i1, i2) for the
     two letter orders, in the strong form used by the shifts: every local
     repetition r at i has i < r and is a period of x.

   Everything here was first checked by brute force (scratch Python), and
   then proved below.  Written by Claude Opus 5.5 (claude-opus-5-5) and
   checked by Rocq. *)

From Stdlib Require Import NArith Lia.
Open Scope N.

Section Words.
Variable x : N -> N.
Variable l : N.

Definition agree (a b t:N) := forall j, j < t -> x (a + j) = x (b + j).

Definition lexlt (lt:N -> N -> Prop) (a b:N) :=
  exists t, agree a b t /\ a + t <= l /\ b + t < l /\ (a + t = l \/ lt (x (a + t)) (x (b + t))).

Definition beaten (lt:N -> N -> Prop) (a b W:N) :=
  exists t, agree a b t /\ a + t < W /\ b + t < W /\ lt (x (a + t)) (x (b + t)).

Definition maxsuf (lt:N -> N -> Prop) (i:N) := i < l /\ forall q, q < l -> ~ lexlt lt i q.

Definition periodic_on (p lo hi:N) := forall t, lo <= t -> t + p < hi -> x t = x (t + p).

Definition period (p:N) := periodic_on p 0 l.

(* local repetition of length r at position i *)
Definition LR (i r:N) := forall j, i - r <= j -> j < i -> j + r < l -> x j = x (j + r).

(* ---- letter orders ---- *)

Record order (lt:N -> N -> Prop) := {
  o_irr: forall a, ~ lt a a;
  o_trans: forall a b c, lt a b -> lt b c -> lt a c;
  o_total: forall a b, a <> b -> lt a b \/ lt b a }.

Lemma o_asym: forall lt, order lt -> forall a b, lt a b -> ~ lt b a.
Proof. intros lt O a b H1 H2. apply (o_irr _ O a). exact (o_trans _ O _ _ _ H1 H2). Qed.

Definition ltN (a b:N) := a < b.
Definition gtN (a b:N) := b < a.

Lemma order_ltN: order ltN.
Proof. split; unfold ltN; intros; lia. Qed.

Lemma order_gtN: order gtN.
Proof. split; unfold gtN; intros; lia. Qed.

(* ---- basic facts ---- *)

Lemma agree_le: forall a b t t', agree a b t -> t' <= t -> agree a b t'.
Proof. intros a b t t' A L j J. apply A. lia. Qed.

Lemma lexlt_antisym: forall lt, order lt -> forall a b, lexlt lt a b -> lexlt lt b a -> False.
Proof.
  intros lt O a b [t1 [A1 [B1 [C1 D1]]]] [t2 [A2 [B2 [C2 D2]]]].
  destruct (N.lt_trichotomy t1 t2) as [H|[H|H]].
  - (* first difference of s_a and s_b at t1 *)
    assert (E: x (b + t1) = x (a + t1)) by (apply A2; exact H).
    destruct D1 as [D1|D1]. lia. rewrite E in D1. exact (o_irr _ O _ D1).
  - subst t2. destruct D1 as [D1|D1]; [lia|]. destruct D2 as [D2|D2]; [lia|].
    exact (o_asym _ O _ _ D1 D2).
  - assert (E: x (a + t2) = x (b + t2)) by (apply A1; exact H).
    destruct D2 as [D2|D2]. lia. rewrite E in D2. exact (o_irr _ O _ D2).
Qed.

Lemma beaten_lexlt: forall lt a b W, W <= l -> beaten lt a b W -> lexlt lt a b.
Proof.
  intros lt a b W WL [t [A [B [C D]]]]. exists t. split. exact A. split. lia. split. lia. right. exact D.
Qed.

Lemma beaten_mono: forall lt a b W W', W <= W' -> beaten lt a b W -> beaten lt a b W'.
Proof. intros lt a b W W' L [t [A [B [C D]]]]. exists t. repeat split; try assumption; lia. Qed.

(* s_a < s_b < s_c, each decided strictly *)
Lemma beaten_trans: forall lt, order lt -> forall a b c W,
  beaten lt a b W -> beaten lt b c W -> beaten lt a c W.
Proof.
  intros lt O a b c W [t1 [A1 [B1 [C1 D1]]]] [t2 [A2 [B2 [C2 D2]]]].
  destruct (N.lt_trichotomy t1 t2) as [H|[H|H]].
  - exists t1. split. intros j J. rewrite A1, A2 by lia. reflexivity.
    split. lia. split. lia. rewrite <- (A2 t1 H). exact D1.
  - subst t2. exists t1. split. intros j J. rewrite A1, A2 by lia. reflexivity.
    split. lia. split. lia. exact (o_trans _ O _ _ _ D1 D2).
  - exists t2. split. intros j J. rewrite A1, A2 by lia. reflexivity.
    split. lia. split. lia. rewrite (A1 t2 H). exact D2.
Qed.

Lemma periodic_mul: forall p lo hi, periodic_on p lo hi ->
  forall m t, lo <= t -> t + m * p < hi -> x t = x (t + m * p).
Proof.
  intros p lo hi P m. induction m using N.peano_ind; intros t T H.
  - rewrite N.mul_0_l, N.add_0_r. reflexivity.
  - rewrite N.mul_succ_l in *. rewrite (IHm t T) by lia.
    replace (t + (m * p + p)) with (t + m * p + p) by lia. apply P; lia.
Qed.

Lemma periodic_shrink: forall p lo hi lo' hi', periodic_on p lo hi -> lo <= lo' -> hi' <= hi ->
  periodic_on p lo' hi'.
Proof. intros p lo hi lo' hi' P L H t T1 T2. apply P; lia. Qed.

(* ======================================================================
   Critical factorization
   ====================================================================== *)

Section CFT.
Variable lt : N -> N -> Prop.
Hypothesis O : order lt.
Variables i i2 r : N.
Hypothesis M1: maxsuf lt i.
Hypothesis M2: maxsuf (fun a b => lt b a) i2.
Hypothesis I2: i2 <= i.
Hypothesis R0: 0 < r.
Hypothesis REP: LR i r.

(* the suffix from i has period r *)
Lemma cft_right: forall t, i <= t -> t + r < l -> x t = x (t + r).
Proof.
  intro t. induction t as [t IH] using (well_founded_induction (N.lt_wf_0)). intros T TR.
  destruct (N.eq_dec (x t) (x (t + r))) as [E|NE]; [exact E|exfalso].
  (* every position in [i - r, t) agrees with its r-shift *)
  assert (AG: forall j, i - r <= j -> j < t -> x j = x (j + r)).
  { intros j J1 J2. destruct (N.lt_ge_cases j i) as [JI|JI].
    - apply REP; lia.
    - apply IH; lia. }
  destruct (o_total _ O _ _ NE) as [LT|LT].
  - (* x t < x (t+r): s_{i+r} beats s_i *)
    destruct M1 as [_ MX]. apply (MX (i + r)). lia.
    exists (t - i). split.
    + intros j J. replace (i + r + j) with ((i + j) + r) by lia. apply AG; lia.
    + split. lia. split. lia. right.
      replace (i + (t - i)) with t by lia. replace (i + r + (t - i)) with (t + r) by lia. exact LT.
  - (* x (t+r) < x t *)
    destruct (N.le_gt_cases (i - r) i2) as [Q|Q].
    + (* s_{i2+r} beats s_{i2} for the reverse order *)
      destruct M2 as [_ MX]. apply (MX (i2 + r)). lia.
      exists (t - i2). split.
      * intros j J. replace (i2 + r + j) with ((i2 + j) + r) by lia. apply AG; lia.
      * split. lia. split. lia. right.
        replace (i2 + (t - i2)) with t by lia. replace (i2 + r + (t - i2)) with (t + r) by lia. exact LT.
    + (* r < i: s_{i-r} beats s_i *)
      destruct M1 as [_ MX]. apply (MX (i - r)). lia.
      exists (t + r - i). split.
      * intros j J. replace (i + j) with ((i - r + j) + r) by lia. symmetry. apply AG; lia.
      * split. lia. split. lia. right.
        replace (i + (t + r - i)) with (t + r) by lia. replace (i - r + (t + r - i)) with t by lia. exact LT.
Qed.

Lemma cft_lt: i < r.
Proof.
  destruct (N.lt_ge_cases i r) as [H|H]; [exact H|exfalso].
  destruct M1 as [IL MX]. apply (MX (i - r)). lia.
  exists (l - i). split.
  - intros j J. replace (i + j) with ((i - r + j) + r) by lia. symmetry.
    destruct (N.lt_ge_cases (i - r + j) i) as [K|K].
    + apply REP; lia.
    + apply cft_right; lia.
  - split. lia. split. lia. left. lia.
Qed.

Theorem cft: i < r /\ period r.
Proof.
  split. exact cft_lt. intros t _ TR.
  destruct (N.lt_ge_cases t i) as [T|T].
  - apply REP; [pose proof cft_lt; lia | exact T | exact TR].
  - apply cft_right; assumption.
Qed.
End CFT.

(* ======================================================================
   The maximal-suffix computation
   ====================================================================== *)

Lemma mul_ge: forall a p, 1 <= a -> p <= a * p.
Proof. intros a p A. rewrite <- (N.mul_1_l p) at 1. apply N.mul_le_mono_r. exact A. Qed.

Lemma not_mult: forall I r p a, 0 < r -> r < p -> I + r = I + a * p -> False.
Proof.
  intros I r p a R0 RP E. destruct (N.eq_dec a 0) as [->|A]. lia.
  pose proof (mul_ge a p ltac:(lia)). lia.
Qed.

Section MaxSuf.
Variable lt : N -> N -> Prop.
Hypothesis O : order lt.

(* State of musl's loop: ip = I - 1, jp, k, p; window W = jp + k (the letter
   compared next is x W against x (I + k - 1)). *)
Definition msinv (I jp k p:N) :=
  I <= jp /\ 1 <= k /\ k <= p /\ jp + k <= l /\
  (exists m, 1 <= m /\ jp + 1 = I + m * p) /\
  periodic_on p I (jp + k) /\
  (forall d, 0 < d -> d < p -> ~ periodic_on d I (jp + k)) /\
  (forall q, I < q -> q < jp + 1 -> (exists a, q = I + a * p) \/ beaten lt q I (jp + k)) /\
  (forall q, q < I -> beaten lt q I l).

Lemma ms_init: 0 < l -> msinv 0 0 1 1.
Proof.
  intro L. unfold msinv. split. lia. split. lia. split. lia. split. lia.
  split. exists 1. lia. split. intros t T1 T2. lia.
  split. intros d D1 D2. lia. split. intros q Q1 Q2. lia. intros q Q. lia.
Qed.

Section Step.
Variables I jp k p m : N.
Hypothesis INV: msinv I jp k p.
Hypothesis LOOP: jp + k < l.
Hypothesis M1: 1 <= m.
Hypothesis JM: jp + 1 = I + m * p.

Let W := jp + k.

Lemma st_bounds: I <= jp /\ 1 <= k /\ k <= p /\ 1 <= p.
Proof. destruct INV as (A & B & C & _). lia. Qed.

Lemma st_per: periodic_on p I W.
Proof. apply INV. Qed.

Lemma st_W: W = I + k - 1 + m * p.
Proof. pose proof st_bounds. unfold W. lia. Qed.

(* the letter m periods back from W is the candidate's letter x (I + k - 1) *)
Lemma st_back: forall a, 1 <= a -> a <= m -> x (W - a * p) = x (I + k - 1).
Proof.
  intros a A0' A. pose proof st_bounds. pose proof st_W as EW.
  assert (AP: a * p <= m * p) by (apply N.mul_le_mono_r; exact A).
  replace (W - a * p) with (I + k - 1 + (m - a) * p) by (rewrite N.mul_sub_distr_r; lia).
  symmetry. apply (periodic_mul p I W st_per (m - a)). lia.
  rewrite N.mul_sub_distr_r. pose proof (mul_ge a p A0'). lia.
Qed.

Lemma ms_eq: x (I + k - 1) = x W ->
  (k = p /\ msinv I (jp + p) 1 p) \/ (k < p /\ msinv I jp (k + 1) p).
Proof.
  intro EQ. pose proof st_bounds as B. pose proof st_W as EW. pose proof (mul_ge m p M1) as MP.
  destruct INV as (_ & _ & _ & _ & _ & PER & MIN & V2a & V2b).
  fold W in PER, MIN, V2a.
  (* the period extends to W + 1 *)
  assert (PER1: periodic_on p I (W + 1)).
  { intros t T1 T2. destruct (N.lt_ge_cases (t + p) W) as [H|H]. apply PER; lia.
    replace t with (W - 1 * p) by lia. replace (W - 1 * p + p) with W by lia.
    rewrite st_back by lia. exact EQ. }
  assert (MIN1: forall d, 0 < d -> d < p -> ~ periodic_on d I (W + 1)).
  { intros d D1 D2 P. apply (MIN d D1 D2). apply (periodic_shrink d I (W + 1)); [exact P | lia | lia]. }
  destruct (N.eq_dec k p) as [KP|KP].
  - left. split. exact KP. subst k.
    unfold msinv. split. lia. split. lia. split. lia. split. unfold W in LOOP. lia.
    split. exists (m + 1). split. lia. rewrite N.mul_add_distr_r. lia.
    replace (jp + p + 1) with (W + 1) by (unfold W; lia).
    split. exact PER1. split. exact MIN1.
    split; [|exact V2b].
    intros q Q1 Q2. destruct (N.lt_ge_cases q (jp + 1)) as [QJ|QJ].
    { destruct (V2a q Q1 QJ) as [MU|BT]. left. exact MU. right. apply (beaten_mono _ _ _ W). lia. exact BT. }
    set (r := q - (jp + 1)).
    destruct (N.eq_dec r 0) as [R0|R0].
    { left. exists m. unfold r in R0. lia. }
    set (q' := I + r).
    destruct (V2a q') as [[a MU]|[t (AG & T1 & T2 & LT)]]; [unfold q', r; lia | unfold q', r; lia | |].
    { exfalso. apply (not_mult I r p a); [lia | unfold r; lia | exact MU]. }
    (* periodic transfer from q' to q = q' + m p *)
    assert (SH: forall j, q' + j + m * p < W + 1 -> x (q' + j) = x (q + j)).
    { intros j J. replace (q + j) with (q' + j + m * p) by (unfold q', r; lia).
      apply (periodic_mul p I (W + 1) PER1 m); unfold q'; lia. }
    destruct (N.lt_ge_cases (q + t) (W + 1)) as [QT|QT].
    + right. exists t. split.
      * intros j J. rewrite <- SH by (unfold q', r in *; lia). apply AG. exact J.
      * split. lia. split. lia. rewrite <- SH by (unfold q', r in *; lia). exact LT.
    + (* the block x[I, I+p) would have a border: s_{I+p-r} beats s_I *)
      exfalso.
      set (qs := I + (p - r)). set (t' := t - (p - r)).
      assert (RP: r < p) by (unfold r; lia).
      assert (TB: p - r <= t) by (unfold r, q' in *; lia).
      assert (BI: beaten lt I qs W).
      { exists t'. split.
        - intros j J.
          assert (A1: x (q' + (p - r + j)) = x (I + (p - r + j))) by (apply AG; unfold t' in J; lia).
          replace (q' + (p - r + j)) with (I + j + p) in A1 by (unfold q'; lia).
          replace (I + (p - r + j)) with (qs + j) in A1 by (unfold qs; lia).
          rewrite <- A1. apply PER. lia. unfold q', t' in *; lia.
        - split. unfold t'; lia. split. unfold qs, t', q' in *; lia.
          replace (qs + t') with (I + t) by (unfold qs, t'; lia).
          replace (I + t') with (q' + t - p) by (unfold q', t'; lia).
          replace (x (q' + t - p)) with (x (q' + t)). exact LT.
          replace (q' + t) with ((q' + t - p) + p) at 1 by lia. symmetry. apply PER; unfold q' in *; lia. }
      destruct (V2a qs) as [[a MU]|BT]; [unfold qs; lia | unfold qs; lia | |].
      * apply (not_mult I (p - r) p a); [lia | lia | exact MU].
      * apply (lexlt_antisym lt O I qs); apply (beaten_lexlt lt _ _ W); try (unfold W; lia); assumption.
  - right. split. lia.
    unfold msinv. split. lia. split. lia. split. lia. split. unfold W in LOOP. lia.
    split. exists m. split. exact M1. exact JM.
    replace (jp + (k + 1)) with (W + 1) by (unfold W; lia).
    split. exact PER1. split. exact MIN1.
    split; [|exact V2b].
    intros q Q1 Q2. destruct (V2a q Q1 Q2) as [MU|BT]. left. exact MU. right. apply (beaten_mono _ _ _ W). lia. exact BT.
Qed.

Lemma ms_keep: lt (x W) (x (I + k - 1)) -> msinv I W 1 (W + 1 - I).
Proof.
  intro LT. pose proof st_bounds as B. pose proof st_W as EW. pose proof (mul_ge m p M1) as MP.
  destruct INV as (_ & _ & _ & _ & _ & PER & MIN & V2a & V2b).
  fold W in PER, MIN, V2a.
  (* s_{I + a p} (a <= m, inside the window) is beaten at W *)
  assert (MULT: forall a, 1 <= a -> a <= m -> I + a * p <= W -> beaten lt (I + a * p) I (W + 1)).
  { intros a A1 A2 A3. exists (W - (I + a * p)). split.
    - intros j J. symmetry. replace (I + a * p + j) with (I + j + a * p) by lia.
      apply (periodic_mul p I W PER a); lia.
    - split. lia. split. pose proof (mul_ge a p A1). lia.
      replace (I + a * p + (W - (I + a * p))) with W by lia.
      replace (I + (W - (I + a * p))) with (W - a * p) by lia.
      rewrite st_back by lia. exact LT. }
  unfold msinv. split. unfold W; lia. split. lia. split. lia. split. unfold W in *; lia.
  split. exists 1. split. lia. lia.
  replace (W + 1) with (W + 1) by reflexivity.
  split. intros t T1 T2. lia.
  split.
  { (* the new window has no period below its length *)
    intros d D1 D2 PD.
    destruct (N.lt_trichotomy d p) as [DP|[DP|DP]].
    - apply (MIN d D1 DP). apply (periodic_shrink d I (W + 1)); [exact PD | lia | lia].
    - subst d. assert (E: x (W - 1 * p) = x W).
      { replace W with ((W - 1 * p) + p) at 2 by lia. apply PD; lia. }
      rewrite st_back in E by lia. rewrite <- E in LT. exact (o_irr _ O _ LT).
    - set (q0 := I + (d - p)).
      destruct (V2a q0) as [[a MU]|BT]; [unfold q0; lia | unfold q0; lia | |].
      + (* d = (a + 1) p *)
        assert (DA: d = (a + 1) * p) by (unfold q0 in MU; rewrite N.mul_add_distr_r; lia).
        assert (AM: a + 1 <= m).
        { destruct (N.le_gt_cases (a + 1) m) as [H|H]. exact H. exfalso.
          assert (H2: (m + 1) * p <= (a + 1) * p) by (apply N.mul_le_mono_r; lia).
          rewrite N.mul_add_distr_r in H2. lia. }
        assert (E: x (W - d) = x W).
        { replace W with ((W - d) + d) at 2 by lia. apply PD; lia. }
        rewrite DA, st_back in E by lia. rewrite <- E in LT. exact (o_irr _ O _ LT).
      + assert (BI: beaten lt I q0 W).
        { exists (W - I - d). split.
          - intros j J.
            transitivity (x (I + j + d)). apply PD; lia.
            replace (I + j + d) with ((q0 + j) + p) by (unfold q0; lia). symmetry. apply PER; unfold q0; lia.
          - split. lia. split. unfold q0; lia.
            replace (I + (W - I - d)) with (W - d) by lia.
            replace (q0 + (W - I - d)) with (W - 1 * p) by (unfold q0; lia).
            rewrite st_back by lia.
            replace (x (W - d)) with (x W). exact LT.
            replace W with ((W - d) + d) at 1 by lia. symmetry. apply PD; lia. }
        apply (lexlt_antisym lt O I q0); apply (beaten_lexlt lt _ _ W); try (unfold W; lia); assumption. }
  split; [|exact V2b].
  (* every q in (I, W] is now beaten *)
  intros q Q1 Q2. right.
  destruct (N.lt_ge_cases q (jp + 1)) as [QJ|QJ].
  { destruct (V2a q Q1 QJ) as [[a MU]|BT].
    - rewrite MU. apply MULT.
      + destruct (N.eq_dec a 0) as [->|A0]; lia.
      + destruct (N.le_gt_cases a m) as [H|H]. exact H. exfalso.
        assert (H2: (m + 1) * p <= a * p) by (apply N.mul_le_mono_r; lia). rewrite N.mul_add_distr_r in H2. lia.
      + lia.
    - apply (beaten_mono _ _ _ W). lia. exact BT. }
  set (r := q - (jp + 1)).
  destruct (N.eq_dec r 0) as [R0|R0].
  { replace q with (I + m * p) by (unfold r in R0; lia). apply MULT; lia. }
  set (q' := I + r).
  destruct (V2a q') as [[a MU]|[t (AG & T1 & T2 & LT')]]; [unfold q', r; lia | unfold q', r; lia | |].
  { exfalso. apply (not_mult I r p a); [lia | unfold r; lia | exact MU]. }
  assert (SH: forall j, q' + j + m * p < W -> x (q' + j) = x (q + j)).
  { intros j J. replace (q + j) with (q' + j + m * p) by (unfold q', r; lia).
    apply (periodic_mul p I W PER m); unfold q'; lia. }
  destruct (N.lt_ge_cases (q + t) W) as [QT|QT].
  - exists t. split.
    + intros j J. rewrite <- SH by (unfold q', r in *; lia). apply AG. exact J.
    + split. lia. split. lia. rewrite <- SH by (unfold q', r in *; lia). exact LT'.
  - set (t0 := W - q).
    assert (Q'T0: q' + t0 = I + k - 1) by (unfold q', r, t0; lia).
    exists t0. split.
    + intros j J. rewrite <- SH by (unfold q', r, t0 in *; lia). apply AG. unfold t0 in J; lia.
    + split. unfold t0; lia. split. unfold t0, q', r in *; lia.
      replace (q + t0) with W by (unfold t0; lia).
      destruct (N.lt_ge_cases t0 t) as [TT|TT].
      * rewrite <- (AG t0 TT), Q'T0. exact LT.
      * assert (t0 = t) by (unfold t0, q', r in *; lia). subst t0.
        rewrite <- H, Q'T0 in LT'. exact (o_trans _ O _ _ _ LT LT').
Qed.

Lemma ms_new: lt (x (I + k - 1)) (x W) -> msinv (jp + 1) (jp + 1) 1 1.
Proof.
  intro LT. pose proof st_bounds as B. pose proof st_W as EW. pose proof (mul_ge m p M1) as MP.
  destruct INV as (_ & _ & _ & _ & _ & PER & MIN & V2a & V2b).
  fold W in PER, MIN, V2a.
  (* s_{I + a p} (a < m) is beaten by s_J at J + k - 1 = W *)
  assert (MJ: forall a, a < m -> beaten lt (I + a * p) (jp + 1) l).
  { intros a A. exists (k - 1). split.
    - intros j J. transitivity (x (I + j)).
      + symmetry. replace (I + a * p + j) with (I + j + a * p) by lia. apply (periodic_mul p I W PER a). lia.
        assert (a * p < m * p) by (apply N.mul_lt_mono_pos_r; lia). lia.
      + rewrite JM. replace (I + m * p + j) with (I + j + m * p) by lia. apply (periodic_mul p I W PER m); lia.
    - split. assert (a * p < m * p) by (apply N.mul_lt_mono_pos_r; lia). lia.
      split. unfold W in LOOP; lia.
      replace (jp + 1 + (k - 1)) with W by (unfold W; lia).
      replace (I + a * p + (k - 1)) with (I + k - 1 + a * p) by lia.
      rewrite <- (periodic_mul p I W PER a). exact LT. lia.
      assert (a * p < m * p) by (apply N.mul_lt_mono_pos_r; lia). lia. }
  assert (BI: beaten lt I (jp + 1) l) by (replace I with (I + 0 * p) at 1 by lia; apply MJ; lia).
  unfold msinv. split. lia. split. lia. split. lia. split. unfold W in LOOP; lia.
  split. exists 1. lia. split. intros t T1 T2. lia. split. intros d D1 D2. lia.
  split. intros q Q1 Q2. lia.
  intros q Q.
  destruct (N.lt_trichotomy q I) as [QI|[QI|QI]].
  - apply (beaten_trans lt O _ I). apply V2b, QI. exact BI.
  - subst q. exact BI.
  - destruct (V2a q QI Q) as [[a MU]|BT].
    + rewrite MU. apply MJ. destruct (N.lt_ge_cases a m) as [H|H]. exact H. exfalso.
      assert (m * p <= a * p) by (apply N.mul_le_mono_r; exact H). lia.
    + apply (beaten_trans lt O _ I). apply (beaten_mono _ _ _ W). unfold W in LOOP; lia. exact BT. exact BI.
Qed.
End Step.

Theorem ms_exit: forall I jp k p, msinv I jp k p -> jp + k = l ->
  maxsuf lt I /\ periodic_on p I l /\ (forall d, 0 < d -> d < p -> ~ periodic_on d I l).
Proof.
  intros I jp k p INV EX.
  destruct INV as (B1 & B2 & B3 & B4 & [m [M1 JM]] & PER & MIN & V2a & V2b).
  rewrite EX in PER, MIN, V2a. pose proof (mul_ge m p M1) as MP.
  assert (LQ: forall q, q < l -> q <> I -> lexlt lt q I).
  { intros q Q QI.
    destruct (N.lt_ge_cases q I) as [H|H]. apply (beaten_lexlt lt _ _ l). lia. apply V2b, H.
    assert (PFX: forall a, q = I + a * p -> lexlt lt q I).
    { intros a MU. exists (l - q). split.
      - intros j J. rewrite MU. symmetry. replace (I + a * p + j) with (I + j + a * p) by lia.
        apply (periodic_mul p I l PER a); lia.
      - split. lia. split. lia. left. lia. }
    destruct (N.lt_ge_cases q (jp + 1)) as [QJ|QJ].
    - destruct (V2a q ltac:(lia) QJ) as [[a MU]|BT]. exact (PFX a MU). apply (beaten_lexlt lt _ _ l). lia. exact BT.
    - set (q' := q - m * p).
      assert (SH: forall j, q + j < l -> x (q' + j) = x (q + j)).
      { intros j J. replace (q + j) with (q' + j + m * p) by (unfold q'; lia).
        apply (periodic_mul p I l PER m); unfold q'; lia. }
      destruct (N.eq_dec q' I) as [E|E].
      + exists (l - q). split.
        * intros j J. rewrite <- SH by lia. rewrite E. reflexivity.
        * split. lia. split. lia. left. lia.
      + destruct (V2a q') as [[a MU]|[t (AG & T1 & T2 & LT)]]; [unfold q'; lia | unfold q'; lia | |].
        * exfalso. apply (not_mult I (q' - I) p a); [lia | unfold q'; lia | unfold q' in *; lia].
        * destruct (N.lt_ge_cases (q + t) l) as [QT|QT].
          -- exists t. split. intros j J. rewrite <- SH by lia. apply AG, J.
             split. lia. split. lia. right. rewrite <- SH by lia. exact LT.
          -- exists (l - q). split. intros j J. rewrite <- SH by lia. apply AG. lia.
             split. lia. split. unfold q' in *; lia. left. lia. }
  split; [|split; [exact PER | exact MIN]].
  split. lia. intros q Q LT.
  destruct (N.eq_dec q I) as [->|QI].
  - exact (lexlt_antisym lt O I I LT LT).
  - exact (lexlt_antisym lt O I q LT (LQ q Q QI)).
Qed.
End MaxSuf.

(* ======================================================================
   The search: which shifts skip no occurrence
   ====================================================================== *)

Definition critical (i:N) := forall r, 0 < r -> LR i r -> i < r /\ period r.

Lemma critical_of: forall lt, order lt -> forall i i2,
  maxsuf lt i -> maxsuf (fun a b => lt b a) i2 -> i2 <= i -> critical i.
Proof. intros lt O i i2 M1 M2 I2 r R REP. exact (cft lt O i i2 r M1 M2 I2 R REP). Qed.

Lemma flip_flip: forall lt:N -> N -> Prop, (fun a b => (fun a b => lt b a) b a) = lt.
Proof. reflexivity. Qed.

Lemma order_flip: forall lt, order lt -> order (fun a b => lt b a).
Proof.
  intros lt O. split.
  - intro a. apply (o_irr _ O).
  - intros a b c H1 H2. exact (o_trans _ O _ _ _ H2 H1).
  - intros a b NE. destruct (o_total _ O a b NE); [right|left]; assumption.
Qed.

Section Search.
Variable y : N -> N.          (* the haystack, from its start *)
Variable i : N.               (* ms + 1 *)
Hypothesis CR: critical i.
Hypothesis IL: i < l.

Definition occ (a:N) := forall j, j < l -> y (a + j) = x j.

(* the right half x[i..l) matches at a *)
Definition rmatch (a:N) := forall j, i <= j -> j < l -> y (a + j) = x j.

(* an occurrence d after a window whose right half matched *)
Lemma left_core: forall a d, rmatch a -> 0 < d -> occ (a + d) -> i < d /\ period d.
Proof.
  intros a d RM D OC. apply CR. exact D.
  intros j J1 J2 J3. rewrite <- (OC j) by lia. rewrite <- RM by lia.
  replace (a + d + j) with (a + (j + d)) by lia. reflexivity.
Qed.

(* right-half mismatch at k: shift k - ms = k - i + 1 *)
Lemma shift_right: forall a k, i <= k -> k < l ->
  (forall j, i <= j -> j < k -> y (a + j) = x j) -> y (a + k) <> x k ->
  forall d, 0 < d -> d <= k - i -> ~ occ (a + d).
Proof.
  intros a k IK KL RM NE d D0 DK OC.
  destruct (CR d D0) as [ID PD].
  { intros j J1 J2 J3. rewrite <- (OC j) by lia. rewrite <- RM by lia.
    replace (a + d + j) with (a + (j + d)) by lia. reflexivity. }
  apply NE. replace (a + k) with (a + d + (k - d)) by lia. rewrite OC by lia.
  replace k with ((k - d) + d) at 2 by lia. apply PD; lia.
Qed.

(* periodic needle: shift by p after a left mismatch *)
Lemma shift_periodic: forall a p, 0 < p -> p + i <= l -> (forall d, 0 < d -> d < p -> ~ periodic_on d i l) ->
  rmatch a -> forall d, 0 < d -> d < p -> ~ occ (a + d).
Proof.
  intros a p P0 PL MIN RM d D0 DP OC. destruct (left_core a d RM D0 OC) as [ID PD].
  apply (MIN d D0 DP). intros t T1 T2. apply PD; lia.
Qed.

(* memcmp(x, x + p0, i) succeeded *)
Definition prefix_per (p0:N) := p0 + i <= l /\ forall j, j < i -> x j = x (j + p0).

Lemma nonper_noperiod: forall p0, 0 < p0 -> periodic_on p0 i l -> (forall d, 0 < d -> d < p0 -> ~ periodic_on d i l) ->
  ~ prefix_per p0 -> forall d, period d -> i < d -> d <= l - i -> False.
Proof.
  intros p0 P0 PV MIN NP d. induction d as [d IH] using (well_founded_induction N.lt_wf_0).
  intros PD ID DL.
  destruct (N.lt_trichotomy d p0) as [H|[H|H]].
  - apply (MIN d ltac:(lia) H). intros t T1 T2. apply PD; lia.
  - subst d. apply NP. split. lia. intros j J. apply PD; lia.
  - destruct (CR (d - p0)) as [IR PR]. lia.
    + intros j J1 J2 J3. transitivity (x (j + d)). apply PD; lia.
      replace (j + d) with ((j + (d - p0)) + p0) by lia. symmetry. apply PV; lia.
    + apply (IH (d - p0)); try lia; assumption.
Qed.

(* non-periodic needle: shift by max(ms, l - ms - 1) + 1 after a left mismatch *)
Lemma shift_nonperiodic: forall a p0, 0 < p0 -> periodic_on p0 i l ->
  (forall d, 0 < d -> d < p0 -> ~ periodic_on d i l) -> ~ prefix_per p0 ->
  rmatch a -> forall d, 0 < d -> d <= i - 1 \/ d <= l - i -> ~ occ (a + d).
Proof.
  intros a p0 P0 PV MIN NP RM d D0 DB OC. destruct (left_core a d RM D0 OC) as [ID PD].
  apply (nonper_noperiod p0 P0 PV MIN NP d PD ID). lia.
Qed.

(* bad character: the last window letter c does not occur in x[s..l) *)
Lemma shift_badchar: forall a s, s <= l -> (forall j, s <= j -> j < l -> x j <> y (a + l - 1)) ->
  forall d, d < l - s -> ~ occ (a + d).
Proof.
  intros a s SL NC d D OC. apply (NC (l - 1 - d)). lia. lia.
  rewrite <- (OC (l - 1 - d)) by lia. f_equal. lia.
Qed.

(* musl's "if (k < mem) k = mem": after a periodic shift by p (window a, the
   previous one a - p matched its right half), a last letter c <> x (l-1)
   rules out every d < mem = l - p *)
Lemma shift_mem: forall a p, p <= a -> period p -> 0 < p -> p < l -> rmatch (a - p) ->
  y (a + l - 1) <> x (l - 1) -> forall d, 0 < d -> d < l - p -> ~ occ (a + d).
Proof.
  intros a p PA PP P0 PL RM NE d D0 DL OC.
  assert (OC': occ ((a - p) + (p + d))) by (replace (a - p + (p + d)) with (a + d) by lia; exact OC).
  destruct (left_core (a - p) (p + d) RM ltac:(lia) OC') as [ID PD].
  apply NE. replace (a + l - 1) with (a + d + (l - 1 - d)) by lia. rewrite OC by lia.
  transitivity (x (l - 1 - d - p)). replace (l - 1 - d) with ((l - 1 - d - p) + p) at 1 by lia.
  symmetry. apply PP; lia.
  replace (l - 1) with ((l - 1 - d - p) + (p + d)) at 2 by lia. apply PD; lia.
Qed.

(* the remembered prefix after a periodic shift *)
Lemma mem_after_shift: forall a p, period p -> 0 < p -> p <= l -> rmatch a ->
  forall j, j < l - p -> y (a + p + j) = x j.
Proof.
  intros a p PP P0 PL RM j J.
  assert (IP: i < p).
  { destruct (CR p P0) as [H _]. intros j' J1 J2 J3. apply PP; lia. exact H. }
  replace (a + p + j) with (a + (j + p)) by lia. rewrite RM by lia.
  symmetry. apply PP; lia.
Qed.

Lemma crit_lt_period: forall p, period p -> 0 < p -> i < p.
Proof. intros p PP P0. destruct (CR p P0) as [H _]. intros j J1 J2 J3. apply PP; lia. exact H. Qed.
End Search.

End Words.
