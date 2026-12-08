(* twoway_strstr -- the search loop (cases of twoway_proof.v).  Written by Claude Opus 5.5
   (claude-opus-5-5) and checked by Rocq. *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.twoway_strstr_amd64 CoqEtTu.programs.memcmp_amd64 CoqEtTu.programs.memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail
               CoqEtTu.lib.x64_callback CoqEtTu.lib.twoway_words.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.memcmp_proof CoqEtTu.proofs.memchr_proof
               CoqEtTu.proofs.twoway_inv.
Open Scope N.


(* ---- helpers ---- *)

Lemma bit_test: forall W c, negb ((W >> (c .& 63)) .& 1 =? 0) = N.testbit W (c mod 64).
Proof.
  intros. rewrite shiftr_land1. change 63 with (N.ones 6). rewrite N.land_ones. change (2^6) with 64.
  destruct (N.testbit W (c mod 64)); reflexivity.
Qed.

Lemma tbl_bit: forall m M n B L c, tbl m M n B L -> c < 256 ->
  (N.testbit (M Ⓠ[32 + B + (c >> 6) * 8]) (c mod 64) = true <-> exists j, j < L /\ X m n j = c).
Proof.
  intros m M n B L c TB C. rewrite <- (proj1 TB c C). rewrite N.shiftr_div_pow2.
  replace (M Ⓠ[32 + B + c / 2^6 * 8]) with (M Ⓠ[B ⊕ (32 + 8 * (c / 64))]). reflexivity.
  rewrite <- (getmem_mod_l 64 LittleE 8 M (32 + B + c / 2 ^ 6 * 8)). f_equal. f_equal. change (2^6) with 64. lia.
Qed.

Lemma tbl_shift: forall m M n B L j, tbl m M n B L -> j < L ->
  exists s, M Ⓠ[64 + B + X m n j * 8] = s /\ 0 < s /\ s <= L /\ X m n (s - 1) = X m n j /\
            forall j', s <= j' -> j' < L -> X m n j' <> X m n j.
Proof.
  intros m M n B L j TB J. destruct (proj2 TB j J) as [s (S1 & S2)]. exists s. split; [|exact S2].
  rewrite <- S1, <- (getmem_mod_l 64 LittleE 8 M (64 + B + X m n j * 8)). f_equal. f_equal. lia.
Qed.

Lemma srch_upd: forall s0 m h n Lh Ln i p mem0 a zo mem st a' zo' mem' (st':store),
  srch s0 m h n Lh Ln i p mem0 a zo mem st ->
  a' <= zo' -> zo' <= Lh -> (forall a'', a'' < a' -> ~ occ_at m h n Ln a'') -> memok m h n Ln i p mem0 a' mem' ->
  st' V_MEM64 = st V_MEM64 -> st' R_RSP = BASE (s0 R_RSP) -> st' R_R12 = h ⊕ zo' -> st' R_R14 = h ⊕ a' ->
  st' R_R13 = mem' -> st' R_RBX = n -> st' R_RBP = i -> st' R_R15 = Ln ->
  srch s0 m h n Lh Ln i p mem0 a' zo' mem' st'.
Proof.
  intros s0 m h n Lh Ln i p mem0 a zo mem st a' zo' mem' st'
    ((SF & SL & RSP & OK) & ST & _ & _ & _ & _ & TB & LNH & QI & QG & QP & QM & _) A1 A2 A3 A4 E1 E2 E3 E4 E5 E6 E7 E8.
  unfold srch, twf. rewrite E1.
  exact (conj (conj SF (conj SL (conj E2 OK))) (conj ST (conj A1 (conj A2 (conj A3 (conj A4 (conj TB (conj LNH
          (conj QI (conj QG (conj QP (conj QM (conj E3 (conj E4 (conj E5 (conj E6 (conj E7 E8))))))))))))))))).
Qed.

Lemma y_byte: forall s0 m h n Lh Ln (M:memory) j a, stack_frame m M (s0 R_RSP) FR -> s0 R_RSP < 2^64 ->
  tw_ok m h n Lh Ln (s0 R_RSP) -> j <= Lh + (Ln .| 63) -> a mod 2^64 = (h + j) mod 2^64 -> M Ⓑ[a] = Y m h j.
Proof.
  intros s0 m h n Lh Ln M j a SF RB OK J A. rewrite <- getmem_mod_l, A, getmem_mod_l.
  destruct OK as (_ & _ & _ & _ & _ & _ & _ & OVh & _). exact (frame_byte m M _ h _ j SF RB OVh ltac:(lia)).
Qed.

Lemma x_byte: forall s0 m h n Lh Ln (M:memory) j a, stack_frame m M (s0 R_RSP) FR -> s0 R_RSP < 2^64 ->
  tw_ok m h n Lh Ln (s0 R_RSP) -> j <= Ln -> a mod 2^64 = (n + j) mod 2^64 -> M Ⓑ[a] = X m n j.
Proof.
  intros s0 m h n Lh Ln M j a SF RB OK J A. rewrite <- getmem_mod_l, A, getmem_mod_l.
  destruct OK as (_ & _ & _ & _ & _ & _ & _ & _ & OVn). exact (frame_byte m M _ n _ j SF RB OVn ltac:(lia)).
Qed.

Lemma tw_head: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  PRE_AT s0 m h n Lh Ln 0x124806 s2 ->
  nextinv twoway_code (tw_invs s0 m h n Lh Ln) tw_exit false ((Addr 0x124806, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 PRE. unfold PRE_AT, tw_invs in PRE.
  destruct PRE as (i & p & mem0 & a & zo & mem & SR).
  pose proof SR as ((SF & SL & RSP & OK) & ST & AZ & ZL & NO & MO & TB & LNH & QI & QG & QP & QM & R12 & R14 & R13 & RBX & RBP & R15).
  pose proof OK as (NH & ZH & NN & ZN & LN0 & LB & LnB & OVh & OVn).
  assert (QG': s2 V_MEM64 Ⓠ[8 + BASE (s0 R_RSP)] = Ln .| 63) by (rewrite <- QG, <- getmem_mod_l; f_equal; unfold BASE; mlia).
  repeat x64_step.
  all: rewrite ?QG' in *.
  - (* z - h < l: refresh z with memchr *)
    apply N.ltb_lt in BC.
    exists i, p, mem0, a, zo, mem. split. eapply srch_upd; try exact SR; cb_reg; first [reflexivity | assumption | lia].
    split. mlia. split. reflexivity. split. reflexivity. first [reflexivity | exact QG'].
  - (* the window lies inside the haystack string *)
    apply N.ltb_ge in BC.
    exists i, p, mem0, a, zo, mem. split. eapply srch_upd; try exact SR; cb_reg; first [reflexivity | assumption | lia].
    mlia.
Qed.

Lemma tw_bad: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  PRE_AT s0 m h n Lh Ln 0x124811 s2 ->
  nextinv twoway_code (tw_invs s0 m h n Lh Ln) tw_exit false ((Addr 0x124811, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 PRE. unfold PRE_AT, tw_invs in PRE.
  destruct PRE as (i & p & mem0 & a & zo & mem & SR & AL).
  pose proof SR as ((SF & SL & RSP & OK) & ST & AZ & ZL & NO & MO & TB & LNH & QI & QG & QP & QM & R12 & R14 & R13 & RBX & RBP & R15).
  pose proof OK as (NH & ZH & NN & ZN & LN0 & LB & LnB & OVh & OVn).
  pose proof ST as (IL & CR & P0 & PL & _).
  assert (YC: s2 V_MEM64 Ⓑ[h ⊖ 1 + a + Ln] = Y m h (a + Ln - 1)) by (apply (y_byte s0 m h n Lh Ln); try assumption; mlia).
  set (c := Y m h (a + Ln - 1)) in *.
  assert (CB: c < 256) by apply getmem_bound.
  assert (QS: forall j, j < Ln -> X m n j = c -> exists s, s2 V_MEM64 Ⓠ[64 + BASE (s0 R_RSP) + c * 8] = s /\ 0 < s /\ s <= Ln /\
                X m n (s - 1) = c /\ forall j', s <= j' -> j' < Ln -> X m n j' <> c)
    by (intros j J E; rewrite <- E; exact (tbl_shift m _ n _ Ln j TB J)).
  repeat x64_step.
  all: rewrite ?YC in *.
  all: rewrite ?bit_test in *.
  all: clear MDL1.
  - (* the letter occurs and its last occurrence is l - 1; mem < i: compare from i *)
    apply N.ltb_lt in BC1. apply N.eqb_eq in BC0.
    exists i, p, mem0, a, zo, mem, i. split. eapply srch_upd; try exact SR; cb_reg; first [reflexivity | assumption | lia].
    split. exact AL. split. lia. split. lia. split. lia. split. reflexivity. intros j J1 J2. lia.
  - (* the same, mem >= i: compare from mem *)
    apply N.ltb_ge in BC1. apply N.eqb_eq in BC0.
    exists i, p, mem0, a, zo, mem, mem. split. eapply srch_upd; try exact SR; cb_reg; first [reflexivity | assumption | lia].
    split. exact AL. split. lia. split. lia.
    destruct MO as [M0|(M1 & M2 & M3 & M4 & M5)].
    + subst mem. split. lia. split. reflexivity. intros j J1 J2. lia.
    + assert (PLn: p < Ln) by (destruct ST as (_ & _ & _ & _ & [(_ & _ & _ & E)|(_ & _ & _ & _ & _ & _ & _ & E)]); lia).
      split. destruct ST as (_ & _ & _ & _ & [(_ & _ & _ & E)|(_ & _ & _ & _ & _ & _ & _ & E)]); lia.
      split. reflexivity. intros j J1 J2.
      assert (MP: mem = Ln - p) by (destruct ST as (_ & _ & _ & _ & [(_ & _ & _ & E)|(_ & _ & _ & _ & _ & _ & _ & E)]); lia).
      pose proof (mem_after_shift (X m n) Ln (Y m h) i CR IL (a - p) p M5 ltac:(lia) ltac:(lia) M4 j ltac:(lia)) as E.
      replace (a - p + p + j) with (a + j) in E by lia. exact E.
  - (* shift by k = l - shift[c] > mem *)
    apply N.ltb_lt in BC1. apply N.eqb_neq in BC0.
    destruct (proj1 (tbl_bit m _ n _ Ln c TB CB) BC) as [j0 [J0 XJ0]].
    destruct (QS j0 J0 XJ0) as [s (QS1 & S0 & SL' & SX & SN)]. rewrite QS1 in *.
    exists i, p, mem0, (a + (Ln - s)), zo, 0. eapply srch_upd; try exact SR.
    + lia.
    + exact ZL.
    + intros a'' A''. destruct (N.lt_ge_cases a'' a) as [H|H]. apply NO, H.
      replace a'' with (a + (a'' - a)) by lia.
      apply (shift_badchar (X m n) Ln (Y m h) i IL a s SL'). intros j' J1 J2 E. apply (SN j' J1 J2). exact E. lia.
    + left. reflexivity.
    + cb_reg. reflexivity.
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. mlia.
    + cb_reg. reflexivity.
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. first [reflexivity | assumption].
  - (* shift by mem >= k = l - shift[c] > 0 *)
    apply N.ltb_ge in BC1. apply N.eqb_neq in BC0.
    destruct (proj1 (tbl_bit m _ n _ Ln c TB CB) BC) as [j0 [J0 XJ0]].
    destruct (QS j0 J0 XJ0) as [s (QS1 & S0 & SL' & SX & SN)]. rewrite QS1 in *.
    destruct MO as [M0|(M1 & M2 & M3 & M4 & M5)]. lia.
    assert (MP: mem = Ln - p /\ p < Ln)
      by (destruct ST as (_ & _ & _ & _ & [(_ & _ & _ & E)|(_ & _ & _ & _ & _ & _ & _ & E)]); lia).
    exists i, p, mem0, (a + mem), zo, 0. eapply srch_upd; try exact SR.
    + lia.
    + exact ZL.
    + intros a'' A''. destruct (N.lt_ge_cases a'' a) as [H|H]. apply NO, H.
      replace a'' with (a + (a'' - a)) by lia.
      destruct (N.lt_ge_cases (a'' - a) (Ln - s)) as [D|D].
      * apply (shift_badchar (X m n) Ln (Y m h) i IL a s SL'). intros j' J1 J2 E. apply (SN j' J1 J2). exact E. exact D.
      * apply (shift_mem (X m n) Ln (Y m h) i CR IL a p M3 M5 ltac:(lia) ltac:(lia) M4); [|lia|lia].
        intro E. apply (SN (Ln - 1)). lia. lia. fold c in E. symmetry. exact E.
    + left. reflexivity.
    + cb_reg. reflexivity.
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. mlia.
    + cb_reg. reflexivity.
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. first [reflexivity | assumption].
  - (* the letter does not occur: shift by l *)
    assert (NC: forall j, 0 <= j -> j < Ln -> X m n j <> c).
    { intros j _ J E. assert (T: exists j', j' < Ln /\ X m n j' = c) by (exists j; split; assumption).
      rewrite <- (tbl_bit m _ n _ Ln c TB CB) in T. rewrite T in BC. discriminate. }
    exists i, p, mem0, (a + Ln), zo, 0. eapply srch_upd; try exact SR.
    + exact AL.
    + exact ZL.
    + intros a'' A''. destruct (N.lt_ge_cases a'' a) as [H|H]. apply NO, H.
      replace a'' with (a + (a'' - a)) by lia.
      apply (shift_badchar (X m n) Ln (Y m h) i IL a 0 ltac:(lia)). exact NC. lia.
    + left. reflexivity.
    + cb_reg. reflexivity.
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. mlia.
    + cb_reg. reflexivity.
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. first [reflexivity | assumption].
    + cb_reg. first [reflexivity | assumption].
Qed.

