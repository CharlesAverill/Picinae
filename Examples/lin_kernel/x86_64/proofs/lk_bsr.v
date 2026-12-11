(* BSR as lifted by Ghidra: if the source is zero, the destination gets 63 (Ghidra's choice;
   the hardware leaves it undefined); otherwise a 65-iteration Rep loop runs
   t := if (src >> t) <> 0 then t else t - 1 from t = 63.  bsr_iter shows that this computes
   N.log2 src, the index of the highest set bit; bsr64_rcx_exec gives the store for BSR RCX,RCX.
   Model: written by Claude Opus 5.5 (claude-opus-5-5), an AI model by Anthropic,
   and machine-checked by Rocq. *)
Require Import Picinae_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common.
Open Scope N.

Definition bsr_step (x t:N) := if N.shiftr x t =? 0 then msub 64 t 1 else t.

Lemma bsr_fix: forall x, x <> 0 -> bsr_step x (N.log2 x) = N.log2 x.
Proof.
  intros x X. unfold bsr_step. destruct (N.eqb_spec (N.shiftr x (N.log2 x)) 0) as [E|E]; [|reflexivity].
  exfalso. assert (B: N.testbit (N.shiftr x (N.log2 x)) 0 = true)
    by (rewrite N.shiftr_spec'; apply N.bit_log2; exact X).
  rewrite E in B. discriminate.
Qed.

Lemma bsr_dec: forall x t, N.log2 x < t -> t <= 63 -> bsr_step x t = t - 1.
Proof.
  intros x t L T. unfold bsr_step. rewrite N.shiftr_eq_0 by exact L. simpl.
  mlia.
Qed.

Lemma bsr_iter_gen: forall x, x <> 0 -> forall n t, N.log2 x <= t <= 63 -> t - N.log2 x <= n ->
  N.iter n (bsr_step x) t = N.log2 x.
Proof.
  intros x X n. induction n as [|n IH] using N.peano_ind; intros t T D.
  - cbn. lia.
  - rewrite N.iter_succ_r. destruct (N.eq_dec t (N.log2 x)) as [->|NE].
    + rewrite bsr_fix by exact X. apply IH; lia.
    + rewrite bsr_dec by lia. apply IH; lia.
Qed.

Lemma bsr_iter: forall x, x <> 0 -> x < 2^64 -> N.iter 65 (bsr_step x) 63 = N.log2 x.
Proof.
  intros x X B. assert (L: N.log2 x < 64) by (apply N.log2_lt_pow2; lia).
  apply bsr_iter_gen; lia.
Qed.

Lemma bsr_log2_spec: forall x, x <> 0 -> x < 2^64 ->
  N.log2 x < 64 /\ N.testbit x (N.log2 x) = true /\ forall j, N.log2 x < j -> N.testbit x j = false.
Proof.
  intros x X B. split. apply N.log2_lt_pow2; lia. split. apply N.bit_log2. exact X.
  intros j J. apply N.bits_above_log2. exact J.
Qed.

(* BSR RCX,RCX as lifted (temporaries 0x69c00, 0x69e00) *)
Definition bsr64_rcx_stmt : stmt :=
	Move (V_TEMP 0x69c00) (Word 0x3f 64) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x69e00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x69e00))) (
		Move R_RCX (Var (V_TEMP 0x69c00))
	) (* else *) (
		Rep (Word 65 64) (
				Move (V_TEMP 0x69c00) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_RSHIFT (Var R_RCX) (Var (V_TEMP 0x69c00)))) (Word 0x0 64))))) (Var (V_TEMP 0x69c00)) (BinOp OP_MINUS (Var (V_TEMP 0x69c00)) (Word 0x1 64)))
			) $;
		Move R_RCX (Var (V_TEMP 0x69c00))
	).

Definition bsr_G (s0:store) := update s0 (V_TEMP 0x69c00) (bsr_step (s0 R_RCX) (s0 (V_TEMP 0x69c00))).

Lemma bsr_G_iter: forall n s,
  N.iter n bsr_G s (V_TEMP 0x69c00) = N.iter n (bsr_step (s R_RCX)) (s (V_TEMP 0x69c00)) /\
  forall v, v <> V_TEMP 0x69c00 -> N.iter n bsr_G s v = s v.
Proof.
  intros n s. induction n as [|n [IH1 IH2]] using N.peano_ind. split; reflexivity.
  rewrite !N.iter_succ. unfold bsr_G at 1 3. split.
  - rewrite update_updated, IH1, IH2 by discriminate. reflexivity.
  - intros v V. rewrite update_frame by exact V. apply IH2. exact V.
Qed.

Lemma bsr64_rcx_exec: forall s c' s' x,
  exec_stmt archtyps s bsr64_rcx_stmt c' s' x ->
  s R_RCX <> 0 -> s R_RCX < 2^64 ->
  x = None /\ reset_temps s s' = update (update s R_ZF 0) R_RCX (N.log2 (s R_RCX)).
Proof.
  intros s c' s' x XS NZ RB. unfold bsr64_rcx_stmt in XS.
  do 3 (apply seq_move_inv in XS; destruct XS as [?n [?w [?E XS]]]).
  inv_exp E. inv_exp E0. inv_exp E1.
  typs regs_not_temp. ev_in XS. upd_in regs_not_temp XS.
  rewrite (proj2 (N.eqb_neq _ _) NZ) in XS. cbn [N.b2n] in XS.
  change (0 mod 2^1) with 0 in XS. change (0 =? 1) with false in XS. cbn [N.b2n] in XS.
  inversion XS; subst. clear XS. inv_exp E. ev_in XS0. upd_in regs_not_temp XS0.
  change (0 mod 2^1) with 0 in XS0. cbv iota in XS0.
  set (c3 := update (update (update archtyps (V_TEMP 0x69c00) (Some 64)) R_ZF (Some 1)) (V_TEMP 0x69e00) (Some 8)) in XS0.
  assert (BODY: forall s0 c1 s1 x1, exec_stmt c3 s0 (Move (V_TEMP 0x69c00) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_RSHIFT (Var R_RCX) (Var (V_TEMP 0x69c00)))) (Word 0x0 64))))) (Var (V_TEMP 0x69c00)) (BinOp OP_MINUS (Var (V_TEMP 0x69c00)) (Word 0x1 64)))) c1 s1 x1 ->
                       x1 = None /\ c1 = c3 /\ s1 = bsr_G s0).
    intros s0 c1 s1 x1 XB. apply move_inv in XB. destruct XB as [n1 [w1 [E1 [-> [-> ->]]]]].
    inv_exp E1. subst c3. typs regs_not_temp. ev.
    split. reflexivity. split.
      extensionality z. unfold update. destruct (z == V_TEMP 0x69c00) as [->|NE]; [now vm_compute|reflexivity].
      unfold bsr_G. f_equal. unfold bsr_step.
      destruct (N.shiftr (s0 R_RCX) (s0 (V_TEMP 0x69c00)) =? 0); reflexivity.
  inversion XS0; subst.
  - match goal with H: exec_stmt _ _ (Rep _ _) _ _ (Some _) |- _ =>
      apply (rep_iter_gen _ _ _ _ _ bsr_G) in H; [destruct H as [H _]; discriminate|exact BODY] end.
  - match goal with H: exec_stmt _ _ (Rep _ _) _ _ None, H2: exec_stmt _ _ (Move _ _) _ _ _ |- _ =>
      apply (rep_iter_gen _ _ _ _ _ bsr_G) in H; [destruct H as [_ [-> ->]]|exact BODY]; rename H2 into XM end.
    apply move_inv in XM. destruct XM as [n2 [w2 [E2 [-> [-> ->]]]]]. inv_exp E2.
    destruct (bsr_G_iter 65 (update (update (update s (V_TEMP 0x69c00) 63) R_ZF 0) (V_TEMP 0x69e00) 0)) as [I1 I2].
    rewrite I1. upd regs_not_temp. rewrite bsr_iter by assumption.
    split. reflexivity. apply reset_eq.
    + intros v V. destruct (v == R_RCX) as [->|NR]. rewrite !update_updated. reflexivity.
      rewrite !(update_frame _ R_RCX) by exact NR.
      rewrite I2 by (intro; subst; apply V; reflexivity).
      destruct (v == R_ZF) as [->|NZ'].
        rewrite (update_frame _ (V_TEMP 0x69e00)) by discriminate. rewrite !update_updated. reflexivity.
      rewrite !update_frame by (first [exact NZ' | intro; subst; apply V; reflexivity]). reflexivity.
    + intros v V. unfold update. destruct (v == R_RCX) as [->|]. discriminate. destruct (v == R_ZF) as [->|]. discriminate.
      reflexivity.
Qed.

(** 32-bit form: BSR ESI,EAX (reciprocal_value).  The zero case is modelled by Ghidra as
    destination := 31, unlike hardware, which leaves it unchanged; callers must exclude it. *)
Definition bsr32_step (x t:N) := if N.shiftr x t =? 0 then msub 32 t 1 else t.

Lemma bsr32_fix: forall x, x <> 0 -> bsr32_step x (N.log2 x) = N.log2 x.
Proof.
  intros x X. unfold bsr32_step. destruct (N.eqb_spec (N.shiftr x (N.log2 x)) 0) as [E|E]; [|reflexivity].
  exfalso. assert (B: N.testbit (N.shiftr x (N.log2 x)) 0 = true)
    by (rewrite N.shiftr_spec'; apply N.bit_log2; exact X).
  rewrite E in B. discriminate.
Qed.

Lemma bsr32_dec: forall x t, N.log2 x < t -> t <= 31 -> bsr32_step x t = t - 1.
Proof.
  intros x t L T. unfold bsr32_step. rewrite N.shiftr_eq_0 by exact L. simpl.
  unfold msub. change (2^32) with 4294967296. rewrite (N.mod_small 1) by lia.
  symmetry. apply N.mod_unique with 1; lia.
Qed.

Lemma bsr32_iter_gen: forall x, x <> 0 -> forall n t, N.log2 x <= t <= 31 -> t - N.log2 x <= n ->
  N.iter n (bsr32_step x) t = N.log2 x.
Proof.
  intros x X n. induction n as [|n IH] using N.peano_ind; intros t T D.
  - cbn. lia.
  - rewrite N.iter_succ_r. destruct (N.eq_dec t (N.log2 x)) as [->|NE].
    + rewrite bsr32_fix by exact X. apply IH; lia.
    + rewrite bsr32_dec by lia. apply IH; lia.
Qed.

Lemma bsr32_iter: forall x, x <> 0 -> x < 2^32 -> N.iter 33 (bsr32_step x) 31 = N.log2 x.
Proof.
  intros x X B. assert (L: N.log2 x < 32) by (apply N.log2_lt_pow2; lia).
  apply bsr32_iter_gen; lia.
Qed.

Definition bsr32_eax_esi_stmt : stmt :=
	Move (V_TEMP 0x69600) (Word 0x1f 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x69800) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x69800))) (
		Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Var (V_TEMP 0x69600))) $;
		Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x69600) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x69600)))) (Word 0x0 32))))) (Var (V_TEMP 0x69600)) (BinOp OP_MINUS (Var (V_TEMP 0x69600)) (Word 0x1 32)))
			) $;
		Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Var (V_TEMP 0x69600))) $;
		Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
	).

Definition bsr32_G (s0:store) :=
  update s0 (V_TEMP 0x69600) (bsr32_step (xbits (s0 R_RAX) 0 32) (s0 (V_TEMP 0x69600))).

Lemma bsr32_G_iter: forall n s,
  N.iter n bsr32_G s (V_TEMP 0x69600) = N.iter n (bsr32_step (xbits (s R_RAX) 0 32)) (s (V_TEMP 0x69600)) /\
  forall v, v <> V_TEMP 0x69600 -> N.iter n bsr32_G s v = s v.
Proof.
  intros n s. induction n as [|n [IH1 IH2]] using N.peano_ind. split; reflexivity.
  rewrite !N.iter_succ. unfold bsr32_G at 1 3. split.
  - rewrite update_updated, IH1, IH2 by discriminate. reflexivity.
  - intros v V. rewrite update_frame by exact V. apply IH2. exact V.
Qed.

Lemma bsr32_eax_esi_exec: forall s c' s' x,
  exec_stmt archtyps s bsr32_eax_esi_stmt c' s' x ->
  s R_RAX mod 2^32 <> 0 ->
  x = None /\ reset_temps s s' = update (update s R_ZF 0) R_RSI (N.log2 (s R_RAX mod 2^32)).
Proof.
  intros s c' s' x XS NZ. unfold bsr32_eax_esi_stmt in XS.
  do 3 (apply seq_move_inv in XS; destruct XS as [?n [?w [?E XS]]]).
  inv_exp E. inv_exp E0. inv_exp E1.
  typs regs_not_temp. ev_in XS. upd_in regs_not_temp XS.
  change (N.succ 31) with 32 in XS. rewrite xbits_0_i in XS.
  rewrite (proj2 (N.eqb_neq _ _) NZ) in XS. cbn [N.b2n] in XS.
  change (0 mod 2^1) with 0 in XS. change (0 =? 1) with false in XS. cbn [N.b2n] in XS.
  inversion XS; subst. clear XS. inv_exp E. ev_in XS0. upd_in regs_not_temp XS0.
  change (0 mod 2^1) with 0 in XS0. cbv iota in XS0.
  set (c3 := update (update (update archtyps (V_TEMP 0x69600) (Some 32)) R_ZF (Some 1)) (V_TEMP 0x69800) (Some 8)) in XS0.
  assert (BODY: forall s0 c1 s1 x1, exec_stmt c3 s0 (Move (V_TEMP 0x69600) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Var (V_TEMP 0x69600)))) (Word 0x0 32))))) (Var (V_TEMP 0x69600)) (BinOp OP_MINUS (Var (V_TEMP 0x69600)) (Word 0x1 32)))) c1 s1 x1 ->
                       x1 = None /\ c1 = c3 /\ s1 = bsr32_G s0).
    intros s0 c1 s1 x1 XB. apply move_inv in XB. destruct XB as [n1 [w1 [E1 [-> [-> ->]]]]].
    inv_exp E1. subst c3. typs regs_not_temp. ev.
    change (N.succ 31 - 0) with 32 in *. change (N.succ 31) with 32 in *.
    split. reflexivity. split.
      extensionality z. unfold update. destruct (z == V_TEMP 0x69600) as [->|NE]; [now vm_compute|reflexivity].
      unfold bsr32_G. f_equal. unfold bsr32_step.
      destruct (N.shiftr (xbits (s0 R_RAX) 0 32) (s0 (V_TEMP 0x69600)) =? 0); reflexivity.
  inversion XS0; subst.
  - match goal with H: exec_stmt _ _ (Rep _ _) _ _ (Some _) |- _ =>
      apply (rep_iter_gen _ _ _ _ _ bsr32_G) in H; [destruct H as [H _]; discriminate|exact BODY] end.
  - match goal with H: exec_stmt _ _ (Rep _ _) _ _ None, H2: exec_stmt _ _ (Seq _ _) _ _ _ |- _ =>
      apply (rep_iter_gen _ _ _ _ _ bsr32_G) in H; [destruct H as [_ [-> ->]]|exact BODY]; rename H2 into XM end.
    apply seq_move_inv in XM. destruct XM as [n2 [w2 [E2 XM]]].
    apply move_inv in XM. destruct XM as [n3 [w3 [E3 [-> [-> ->]]]]]. inv_exp E2. inv_exp E3.
    destruct (bsr32_G_iter 33 (update (update (update s (V_TEMP 0x69600) 31) R_ZF 0) (V_TEMP 0x69800) 0)) as [I1 I2].
    typs regs_not_temp. ev. change (N.succ 31) with 32 in *. change (N.succ 63) with 64 in *.
    rewrite update_updated, update_cancel, I1, I2 by discriminate. upd regs_not_temp.
    rewrite xbits_0_i, bsr32_iter by (try apply N.mod_lt; try exact NZ; discriminate).
    assert (L32: N.log2 (s R_RAX mod 2^32) < 32)
      by (apply N.log2_lt_pow2; [lia|apply N.mod_lt; discriminate]).
    rewrite ?xbits_0_i. rewrite cbits_mod by (eapply N.lt_trans; [exact L32|reflexivity]).
    split. reflexivity. apply reset_eq.
    + intros v V. destruct (v == R_RSI) as [->|NR]. rewrite !update_updated. reflexivity.
      rewrite !(update_frame _ R_RSI) by exact NR.
      rewrite I2 by (intro; subst; apply V; reflexivity).
      destruct (v == R_ZF) as [->|NZ'].
        rewrite (update_frame _ (V_TEMP 0x69800)) by discriminate. rewrite !update_updated. reflexivity.
      rewrite !update_frame by (first [exact NZ' | intro; subst; apply V; reflexivity]). reflexivity.
    + intros v V. unfold update. destruct (v == R_RSI) as [->|]. discriminate. destruct (v == R_ZF) as [->|]. discriminate.
      reflexivity.
Qed.

Definition bsr32_edi_edx_stmt : stmt :=
	Move (V_TEMP 0x69600) (Word 0x1f 32) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x69800) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 0x1 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x69800))) (
		Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Var (V_TEMP 0x69600))) $;
		Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
	) (* else *) (
		Rep (Word 33 32) (
				Move (V_TEMP 0x69600) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Var (V_TEMP 0x69600)))) (Word 0x0 32))))) (Var (V_TEMP 0x69600)) (BinOp OP_MINUS (Var (V_TEMP 0x69600)) (Word 0x1 32)))
			) $;
		Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Var (V_TEMP 0x69600))) $;
		Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
	).

Definition bsr32_Gd (s0:store) :=
  update s0 (V_TEMP 0x69600) (bsr32_step (xbits (s0 R_RDI) 0 32) (s0 (V_TEMP 0x69600))).

Lemma bsr32_Gd_iter: forall n s,
  N.iter n bsr32_Gd s (V_TEMP 0x69600) = N.iter n (bsr32_step (xbits (s R_RDI) 0 32)) (s (V_TEMP 0x69600)) /\
  forall v, v <> V_TEMP 0x69600 -> N.iter n bsr32_Gd s v = s v.
Proof.
  intros n s. induction n as [|n [IH1 IH2]] using N.peano_ind. split; reflexivity.
  rewrite !N.iter_succ. unfold bsr32_Gd at 1 3. split.
  - rewrite update_updated, IH1, IH2 by discriminate. reflexivity.
  - intros v V. rewrite update_frame by exact V. apply IH2. exact V.
Qed.

Lemma bsr32_edi_edx_exec: forall s c' s' x,
  exec_stmt archtyps s bsr32_edi_edx_stmt c' s' x ->
  s R_RDI mod 2^32 <> 0 ->
  x = None /\ reset_temps s s' = update (update s R_ZF 0) R_RDX (N.log2 (s R_RDI mod 2^32)).
Proof.
  intros s c' s' x XS NZ. unfold bsr32_edi_edx_stmt in XS.
  do 3 (apply seq_move_inv in XS; destruct XS as [?n [?w [?E XS]]]).
  inv_exp E. inv_exp E0. inv_exp E1.
  typs regs_not_temp. ev_in XS. upd_in regs_not_temp XS.
  change (N.succ 31) with 32 in XS. rewrite xbits_0_i in XS.
  rewrite (proj2 (N.eqb_neq _ _) NZ) in XS. cbn [N.b2n] in XS.
  change (0 mod 2^1) with 0 in XS. change (0 =? 1) with false in XS. cbn [N.b2n] in XS.
  inversion XS; subst. clear XS. inv_exp E. ev_in XS0. upd_in regs_not_temp XS0.
  change (0 mod 2^1) with 0 in XS0. cbv iota in XS0.
  set (c3 := update (update (update archtyps (V_TEMP 0x69600) (Some 32)) R_ZF (Some 1)) (V_TEMP 0x69800) (Some 8)) in XS0.
  assert (BODY: forall s0 c1 s1 x1, exec_stmt c3 s0 (Move (V_TEMP 0x69600) (Ite (Cast CAST_LOW 1 ((Cast CAST_UNSIGNED 8 (BinOp OP_NEQ ((BinOp OP_RSHIFT (Extract 31 0 (Var R_RDI)) (Var (V_TEMP 0x69600)))) (Word 0x0 32))))) (Var (V_TEMP 0x69600)) (BinOp OP_MINUS (Var (V_TEMP 0x69600)) (Word 0x1 32)))) c1 s1 x1 ->
                       x1 = None /\ c1 = c3 /\ s1 = bsr32_Gd s0).
    intros s0 c1 s1 x1 XB. apply move_inv in XB. destruct XB as [n1 [w1 [E1 [-> [-> ->]]]]].
    inv_exp E1. subst c3. typs regs_not_temp. ev.
    change (N.succ 31 - 0) with 32 in *. change (N.succ 31) with 32 in *.
    split. reflexivity. split.
      extensionality z. unfold update. destruct (z == V_TEMP 0x69600) as [->|NE]; [now vm_compute|reflexivity].
      unfold bsr32_Gd. f_equal. unfold bsr32_step.
      destruct (N.shiftr (xbits (s0 R_RDI) 0 32) (s0 (V_TEMP 0x69600)) =? 0); reflexivity.
  inversion XS0; subst.
  - match goal with H: exec_stmt _ _ (Rep _ _) _ _ (Some _) |- _ =>
      apply (rep_iter_gen _ _ _ _ _ bsr32_Gd) in H; [destruct H as [H _]; discriminate|exact BODY] end.
  - match goal with H: exec_stmt _ _ (Rep _ _) _ _ None, H2: exec_stmt _ _ (Seq _ _) _ _ _ |- _ =>
      apply (rep_iter_gen _ _ _ _ _ bsr32_Gd) in H; [destruct H as [_ [-> ->]]|exact BODY]; rename H2 into XM end.
    apply seq_move_inv in XM. destruct XM as [n2 [w2 [E2 XM]]].
    apply move_inv in XM. destruct XM as [n3 [w3 [E3 [-> [-> ->]]]]]. inv_exp E2. inv_exp E3.
    destruct (bsr32_Gd_iter 33 (update (update (update s (V_TEMP 0x69600) 31) R_ZF 0) (V_TEMP 0x69800) 0)) as [I1 I2].
    typs regs_not_temp. ev. change (N.succ 31) with 32 in *. change (N.succ 63) with 64 in *.
    rewrite update_updated, update_cancel, I1, I2 by discriminate. upd regs_not_temp.
    rewrite xbits_0_i, bsr32_iter by (try apply N.mod_lt; try exact NZ; discriminate).
    assert (L32: N.log2 (s R_RDI mod 2^32) < 32)
      by (apply N.log2_lt_pow2; [lia|apply N.mod_lt; discriminate]).
    rewrite ?xbits_0_i. rewrite cbits_mod by (eapply N.lt_trans; [exact L32|reflexivity]).
    split. reflexivity. apply reset_eq.
    + intros v V. destruct (v == R_RDX) as [->|NR]. rewrite !update_updated. reflexivity.
      rewrite !(update_frame _ R_RDX) by exact NR.
      rewrite I2 by (intro; subst; apply V; reflexivity).
      destruct (v == R_ZF) as [->|NZ'].
        rewrite (update_frame _ (V_TEMP 0x69800)) by discriminate. rewrite !update_updated. reflexivity.
      rewrite !update_frame by (first [exact NZ' | intro; subst; apply V; reflexivity]). reflexivity.
    + intros v V. unfold update. destruct (v == R_RDX) as [->|]. discriminate. destruct (v == R_ZF) as [->|]. discriminate.
      reflexivity.
Qed.

