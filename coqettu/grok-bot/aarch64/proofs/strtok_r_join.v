(* strtok_r: the join case (two calls and the three return paths).
   Full header is in strtok_r_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith ZArith Lia List.
From Stdlib Require Import FunctionalExtensionality.
Require Import Picinae_armv8.
From Grok.lifted Require strtok_r_armv8 strspn_armv8 strcspn_armv8 memset_armv8.
From Grok.lib Require Import GrokCommon GrokBits GrokStep GrokStr GrokFrame GrokFill GrokMem GrokCall GrokKeep GrokDisj.
From Grok.proofs Require Import strtok_r_defs strtok_r_callees.
From Grok.proofs Require strcspn_defs strcspn_proof strspn_defs strspn_proof memset_proof.
Import ARM8Notations.
Open Scope N.

Lemma setmem_agree_B: ∀ en len m1 m2 a v x, m1 Ⓑ[x] = m2 Ⓑ[x] ->
  (setmem 64 en len m1 a v) Ⓑ[x] = (setmem 64 en len m2 a v) Ⓑ[x].
Proof.
  intros en len m1 m2 a v x H. rewrite !getmem_1 in *. unfold getbyte in *.
  rewrite !setmem_anybyte_anylen. destruct (_ && _)%bool; [reflexivity | exact H].
Qed.

Lemma agree_cs_in: ∀ M1 M2 c Lc b x, (∀ a, a < b -> M1 Ⓑ[a] = M2 Ⓑ[a]) -> c + Lc <= b ->
  (strcspn_defs.cs_in M1 c Lc x <-> strcspn_defs.cs_in M2 c Lc x).
Proof.
  intros M1 M2 c Lc b x AG B. unfold strcspn_defs.cs_in.
  split; intros (i & I & E); exists i; split; try exact I; rewrite <- E; [symmetry|]; apply AG; lia.
Qed.

Lemma agree_nilfree: ∀ M1 M2 p K b, (∀ a, a < b -> M1 Ⓑ[a] = M2 Ⓑ[a]) -> p + K <= b ->
  nilfree M1 p K -> nilfree M2 p K.
Proof. intros M1 M2 p K b AG B NF i I. rewrite <- AG by lia. apply NF, I. Qed.

Lemma agree_X: ∀ M1 M2 a b, (∀ a, a < b -> M1 Ⓑ[a] = M2 Ⓑ[a]) -> a + 16 <= b -> M1 Ⓧ[a] = M2 Ⓧ[a].
Proof. intros M1 M2 a b AG B. apply getmem_ext. intros i I. apply AG. lia. Qed.

Lemma tr_FR_Q: ∀ sp mem raddr x19 x20 x21 x22 x29 M, 48 <= sp -> sp < 2^64 ->
  raddr < 2^64 -> x19 < 2^64 -> x20 < 2^64 -> x21 < 2^64 -> x22 < 2^64 -> x29 < 2^64 ->
  (∀ a, sp - 48 <= a -> a < sp -> M Ⓑ[a] = tr_frame sp mem raddr x19 x20 x21 x22 x29 Ⓑ[a]) ->
  M Ⓠ[sp ⊖ 48] = x29 /\ M Ⓠ[sp ⊖ 40] = raddr /\ M Ⓠ[sp ⊖ 32] = x19 /\ M Ⓠ[sp ⊖ 24] = x20 /\
  M Ⓠ[sp ⊖ 16] = x21 /\ M Ⓠ[sp ⊖ 8] = x22.
Proof.
  intros sp mem raddr x19 x20 x21 x22 x29 M S1 S2 W30 W19 W20 W21 W22 W29 AG.
  assert (E: ∀ a, sp - 48 <= a -> a + 8 <= sp -> M Ⓠ[a] = tr_frame sp mem raddr x19 x20 x21 x22 x29 Ⓠ[a]).
  { intros a A1 A2. apply getmem_ext. intros i I. apply AG; lia. }
  rewrite !(msub_small 64 sp) by L64. rewrite !E by L64. unfold tr_frame. rewrite !(msub_small 64 sp) by L64.
  memsimp. rewrite !N.mod_small by L64. repeat split.
Qed.

(* a byte of the frame region is not hit by the final stores to *sv and to the token end *)
Lemma tr_fin_B: ∀ sp sv M a v, (sv + 8 + 128 <= sp \/ sp <= sv) -> sv + 8 <= 2^64 -> sp < 2^64 ->
  sp - 48 <= a -> a < sp -> (M [Ⓠ sv := v]) Ⓑ[a] = M Ⓑ[a].
Proof. intros. apply getmem_setmem_disj; L64. Qed.

Lemma tr_post_A: ∀ sp mem raddr sv p c Ks Lc x19 x20 x21 x22 x29 K (s:store),
  s R_SP = sp -> s R_X19 = x19 -> s R_X20 = x20 -> s R_X21 = x21 -> s R_X22 = x22 -> s R_X29 = x29 -> s R_X30 = raddr ->
  s R_X0 = 0 -> p <> 0 -> K = Ks -> (∀ i, i < K -> strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + i])) ->
  tr_out sp s (mem [Ⓠ sv := 0]) -> tr_post sp mem raddr sv p c Ks Lc x19 x20 x21 x22 x29 s.
Proof.
  intros. unfold tr_post. repeat (split; [assumption|]). right. split; [assumption|].
  exists K. split; [lia|]. split; [assumption|]. left. split; [assumption|]. split; assumption.
Qed.

Lemma tr_post_B1: ∀ sp mem raddr sv p c Ks Lc x19 x20 x21 x22 x29 K K2 (s:store),
  s R_SP = sp -> s R_X19 = x19 -> s R_X20 = x20 -> s R_X21 = x21 -> s R_X22 = x22 -> s R_X29 = x29 -> s R_X30 = raddr ->
  s R_X0 = p + K -> p <> 0 -> K < Ks -> (∀ i, i < K -> strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + i])) ->
  ~ strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + K]) -> K + K2 = Ks ->
  (∀ i, i < K2 -> ~ strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + K + i])) ->
  tr_out sp s (mem [Ⓠ sv := 0]) -> tr_post sp mem raddr sv p c Ks Lc x19 x20 x21 x22 x29 s.
Proof.
  intros. unfold tr_post. repeat (split; [assumption|]). right. split; [assumption|].
  exists K. split; [lia|]. split; [assumption|]. right. split; [assumption|]. split; [assumption|]. split; [assumption|].
  exists K2. split; [lia|]. split; [assumption|]. left. split; assumption.
Qed.

Lemma tr_post_B2: ∀ sp mem raddr sv p c Ks Lc x19 x20 x21 x22 x29 K K2 (s:store),
  s R_SP = sp -> s R_X19 = x19 -> s R_X20 = x20 -> s R_X21 = x21 -> s R_X22 = x22 -> s R_X29 = x29 -> s R_X30 = raddr ->
  s R_X0 = p + K -> p <> 0 -> K < Ks -> (∀ i, i < K -> strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + i])) ->
  ~ strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + K]) -> K + K2 < Ks ->
  (∀ i, i < K2 -> ~ strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + K + i])) ->
  strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + K + K2]) ->
  tr_out sp s (mem [Ⓑ p + K + K2 := 0] [Ⓠ sv := p + K + K2 + 1]) -> tr_post sp mem raddr sv p c Ks Lc x19 x20 x21 x22 x29 s.
Proof.
  intros. unfold tr_post. repeat (split; [assumption|]). right. split; [assumption|].
  exists K. split; [lia|]. split; [assumption|]. right. split; [assumption|]. split; [assumption|]. split; [assumption|].
  exists K2. split; [lia|]. split; [assumption|]. right. split; [assumption|]. split; assumption.
Qed.

Lemma tr_case_join: ∀ sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 (s1:store) (t:list (exit*store)),
  tr_pre sp mem s0 sv p c Ks Lc ->
  x19 < 2^64 -> x20 < 2^64 -> x21 < 2^64 -> x22 < 2^64 -> x29 < 2^64 -> raddr < 2^64 -> s0 < 2^64 -> c < 2^64 ->
  sv < 2^64 -> models arm8typctx s1 ->
  tr_invs sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 mem 0 Prop (fun _ P => P) (fun _ P => P) True s1 0x15f874 ->
  nextinv tr_prog (tr_invs2 sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 mem 0)
                  (tr_exits2 sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 mem 0) false ((Addr 0x15f874, s1) :: t).
Proof.
  intros sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 s1 t PRE0 W19 W20 W21 W22 W29 W30 W0 W1 W2 MDL1 PRE. hnf in PRE.
  destruct PRE as (NZ & X19 & X1 & X21 & SP & X29 & MEM).
  destruct PRE0 as (SEL & SVD & SV8 & GB & S2 & [PZ|(NFp & Zp & NFc & Zc & L2 & R1 & R2 & BP & BCl)]); [exfalso; exact (NZ PZ)|].
  clear SEL.
  do 3 arm8_step.
  assert (FRA: ∀ a, a < sp - 128 -> tr_FR sp mem raddr x19 x20 x21 x22 x29 Ⓑ[a] = mem Ⓑ[a]).
  { intros a A. unfold tr_FR. apply tr_FR_out; clear - A GB S2; L64. }
  assert (MRA: ∀ a, a < sp - 128 -> mem Ⓑ[a] = tr_FR sp mem raddr x19 x20 x21 x22 x29 Ⓑ[a]).
  { intros a A. symmetry. apply FRA, A. }
  match goal with |- nextinv _ _ _ _ ((_, ?st) :: _) => set (s2 := st) end.
  eapply models_after_steps. eassumption. apply tr_prog_welltyped. intro MDL2.
  set (TI := tr_invs sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 mem 0).
  apply (perform_call 0 2 eq_refl TI TI).
  { intros tt xx EE.
    refine (strspn_correct_in_strtok_r sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 mem 0 s2 tt xx EE MDL2 _ _ _ _ _ _ _).
    { unfold strspn_defs.ss_pre. rewrite (msub_small 64 sp 48) by (clear - GB S2; L64).
      split. { apply (agree_nilfree mem _ p Ks (sp - 128) MRA); [clear - BP; L64 | exact NFp]. }
      split. { rewrite FRA by (clear - BP; L64). exact Zp. }
      split. { apply (agree_nilfree mem _ c Lc (sp - 128) MRA); [clear - BCl; L64 | exact NFc]. }
      split. { rewrite FRA by (clear - BCl; L64). exact Zc. }
      split. { rewrite (agree_X _ _ _ (sp - 128) FRA) by (clear - GB; L64). exact R1. }
      split. { rewrite (agree_X _ _ _ (sp - 128) FRA) by (clear - GB; L64). exact R2. }
      clear - GB S2 BP BCl. L64. }
    all: unfold s2; simpl_stores.
    exact SP. exact MEM. reflexivity. reflexivity. reflexivity.
    unfold keepl_st, tr_L. simpl fold_right. cbn [fst snd].
    exact (conj eq_refl (conj eq_refl (conj X21 (conj X29 I)))). }
  { reflexivity. }
  intros a' s' t2 ENTRY XP UT PRE.
  destruct_inv 64 PRE.
  destruct PRE as (((K & KK & R0 & CI & KE) & RSP & R30 & MO) & KL).
  unfold keepl_st, tr_L in KL. simpl fold_right in KL. cbn [fst snd] in KL.
  destruct KL as (K19 & K20 & K21 & K29 & _).
  clearbody s2. clear MDL2 X19 X1 X21 X29 SP MEM.
  rewrite app_assoc. eapply models_after_steps. exact MDL1. apply tr_prog_welltyped. intro MDL3. rewrite <- app_assoc.
  clear MDL1.
  assert (BY: s' V_MEM64 Ⓑ[p + K] = mem Ⓑ[p + K]).
  { rewrite MO; [apply FRA|..]; rewrite ?(msub_small 64 sp 48) by (clear - GB S2; L64); clear - BP KK S2 GB; L64. }
  assert (OUT3: ∀ a, a < 2^64 -> (a < sp - 128 \/ sp <= a) -> s' V_MEM64 Ⓑ[a] = mem Ⓑ[a]).
  { intros a A O. rewrite MO by (rewrite ?(msub_small 64 sp 48) by (clear - GB S2; L64); clear - A O GB S2; L64).
    unfold tr_FR. apply tr_FR_out; clear - A O GB S2; L64. }
  assert (FRM: ∀ a, sp - 48 <= a -> a < sp -> s' V_MEM64 Ⓑ[a] = tr_frame sp mem raddr x19 x20 x21 x22 x29 Ⓑ[a]).
  { intros a A1 A2. apply MO; rewrite ?(msub_small 64 sp 48) by (clear - GB S2; L64); clear - A1 A2 GB S2; L64. }
  assert (PK: p ⊕ K = p + K) by (apply N.mod_small; clear - BP KK S2; L64). do 4 arm8_step.
  all: rewrite ?BY in BC.
  { repeat arm8_step.
  match goal with |- context [tr_out _ ?st _] =>
       assert (QA := tr_FR_Q sp mem raddr x19 x20 x21 x22 x29 (st V_MEM64) ltac:(clear - GB; L64) S2 W30 W19 W20 W21 W22 W29);
       apply (tr_post_A sp mem raddr sv p c Ks Lc x19 x20 x21 x22 x29 K st) end.
  all: simpl_stores in QA.
  all: destruct QA as (Q48 & Q40 & Q32 & Q24 & Q16 & Q8);
       [intros a A1 A2; rewrite (tr_fin_B sp sv) by (clear - A1 A2 SVD SV8 S2; L64); apply FRM; clear - A1 A2; lia|].
  all: simpl_stores.
  all: first
    [ reflexivity | exact Q48 | exact Q40 | exact Q32 | exact Q24 | exact Q16 | exact Q8 | exact NZ
    | (apply N.eqb_eq in BC; destruct (N.lt_ge_cases K Ks) as [LT|GE]; [exfalso; exact (NFp K LT BC)|clear - KK GE; lia])
    | (intros i I; specialize (CI i I); rewrite FRA in CI by (clear - I KK BP; L64);
       apply (agree_cs_in _ _ c Lc (sp - 128) _ FRA) in CI; [exact CI | clear - BCl; L64])
    | (unfold tr_out; intros a A O; simpl_stores; apply setmem_agree_B; apply OUT3; assumption) ]. }
  apply N.eqb_neq in BC.
  assert (LT: K < Ks) by (destruct (N.eqb_spec K Ks) as [E|E]; [rewrite E in BC; exfalso; exact (BC Zp)|clear - KK E; lia]).
  do 3 arm8_step.
  set (M1 := s' V_MEM64).
  assert (AG1: ∀ a, a < sp - 128 -> M1 Ⓑ[a] = mem Ⓑ[a]).
  { intros a A. subst M1. apply OUT3; clear - A S2; L64. }
  match goal with |- nextinv _ _ _ _ ((_, ?st) :: _) => set (s4 := st) end.
  eapply models_after_steps. eassumption. apply tr_prog_welltyped. intro MDL4.
  set (TJ := tr_invs sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 M1 K).
  apply (perform_call 1 2 eq_refl TI TJ).
  { intros tt xx EE.
    refine (strcspn_correct_in_strtok_r sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 M1 K s4 tt xx EE MDL4 _ _ _ _ _ _ _ _ _).
    { unfold strcspn_defs.cs_pre. rewrite (msub_small 64 sp 48) by (clear - GB S2; L64).
      split. { intros i I. rewrite AG1 by (clear - I LT BP; L64). replace (p + K + i) with (p + (K + i)) by (clear; lia). apply NFp. clear - I LT; lia. }
      split. { rewrite AG1 by (clear - LT BP; L64). replace (p + K + (Ks - K)) with (p + Ks) by (clear - LT; lia). exact Zp. }
      split. { apply (agree_nilfree mem _ c Lc (sp - 128)); [intros a A; symmetry; apply AG1, A | clear - BCl; L64 | exact NFc]. }
      split. { rewrite AG1 by (clear - BCl; L64). exact Zc. }
      split. { exact L2. }
      clear - GB S2 BP BCl LT. L64. }
    all: unfold s4; simpl_stores.
    all: lazymatch goal with
         | |- keepl_st _ _ => unfold keepl_st, tr_LC; cbn [fold_right fst snd]
         | _ => idtac end.
    all: repeat split.
    all: first [assumption | exact PK | reflexivity]. }
  { reflexivity. }
  intros a5 s5 t5 ENTRY5 XP5 UT5 PRE5.
  destruct_inv 64 PRE5.
  destruct PRE5 as (((K2 & KK2 & R02 & NI2 & KE2) & RSP5 & R195 & R295 & R305 & MO5) & KL5).
  unfold keepl_st, tr_LC in KL5. simpl fold_right in KL5. cbn [fst snd] in KL5.
  destruct KL5 as (K215 & K225 & _).
  rewrite (msub_small 64 sp 48) in MO5 by (clear - GB S2; L64).
  assert (OUT5: ∀ a, a < 2^64 -> (a < sp - 128 \/ sp <= a) -> s5 V_MEM64 Ⓑ[a] = mem Ⓑ[a]).
  { intros a A O. rewrite MO5 by (clear - A O GB S2; L64). subst M1. apply OUT3; assumption. }
  assert (FR5: ∀ a, sp - 48 <= a -> a < sp -> s5 V_MEM64 Ⓑ[a] = tr_frame sp mem raddr x19 x20 x21 x22 x29 Ⓑ[a]).
  { intros a A1 A2. rewrite MO5 by (clear - A1 A2 GB S2; L64). subst M1. apply FRM; assumption. }
  assert (BY5: s5 V_MEM64 Ⓑ[p + K + K2] = mem Ⓑ[p + K + K2]) by (apply OUT5; clear - KK2 LT BP S2; L64).
  clear MO5 FRM OUT3.
  (* facts about the strspn/strcspn results, transported to the caller's memory *)
  assert (CIm: ∀ i, i < K -> strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + i])).
  { intros i I. specialize (CI i I). rewrite FRA in CI by (clear - I KK BP; L64).
    apply (agree_cs_in _ _ c Lc (sp - 128) _ FRA) in CI; [exact CI | clear - BCl; L64]. }
  assert (NCK: ~ strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + K])).
  { destruct KE as [E|C]; [exfalso; clear - E LT; lia|]. intro C'. apply C.
    rewrite FRA by (clear - LT BP; L64). apply (agree_cs_in _ _ c Lc (sp - 128) _ FRA); [clear - BCl; L64 | exact C']. }
  assert (AG1': ∀ a, a < sp - 128 -> mem Ⓑ[a] = M1 Ⓑ[a]) by (intros a A; symmetry; apply AG1, A).
  assert (NI2m: ∀ i, i < K2 -> ~ strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + K + i])).
  { intros i I C. apply (NI2 i I). rewrite AG1 by (clear - I KK2 LT BP; L64).
    apply (agree_cs_in _ _ c Lc (sp - 128) _ AG1'); [clear - BCl; L64 | exact C]. }
  assert (PK2: (p + K) ⊕ K2 = p + K + K2) by (apply N.mod_small; clear - KK2 LT BP S2; L64).
  assert (PK3: (p + K + K2) ⊕ 1 = p + K + K2 + 1) by (apply N.mod_small; clear - KK2 LT BP S2; L64).
  clear CI KE NI2 FRA MRA.
  do 4 arm8_step.
  all: rewrite ?K225 in *.
  all: rewrite ?PK2 in *.
  all: rewrite ?BY5 in *.
  all: repeat arm8_step.
  { (* token runs to end of string: *sv := 0 *)
    apply N.eqb_eq in BC0.
    assert (E: K + K2 = Ks).
    { destruct (N.lt_ge_cases (K + K2) Ks) as [L|G]; [exfalso; apply (NFp (K + K2) L); rewrite N.add_assoc; exact BC0 | clear - G KK2 LT; lia]. }
    match goal with |- context [tr_out _ ?st _] =>
      assert (QA := tr_FR_Q sp mem raddr x19 x20 x21 x22 x29 (st V_MEM64) ltac:(clear - GB; L64) S2 W30 W19 W20 W21 W22 W29);
      apply (tr_post_B1 sp mem raddr sv p c Ks Lc x19 x20 x21 x22 x29 K K2 st) end.
    all: simpl_stores in QA.
    all: destruct QA as (Q48 & Q40 & Q32 & Q24 & Q16 & Q8);
         [intros a A1 A2; rewrite (tr_fin_B sp sv) by (clear - A1 A2 SVD SV8 S2; L64); apply FR5; clear - A1 A2; lia|].
    all: simpl_stores.
    all: first
      [ reflexivity | exact Q48 | exact Q40 | exact Q32 | exact Q24 | exact Q16 | exact Q8 | exact NZ
      | exact LT | exact CIm | exact NCK | exact E | exact NI2m | exact PK
      | (unfold tr_out; intros a A O; simpl_stores; apply setmem_agree_B; apply OUT5; assumption) ]. }
  { (* separator found: terminate token, *sv := end+1 *)
    apply N.eqb_neq in BC0.
    assert (L': K + K2 < Ks).
    { destruct (N.lt_ge_cases (K + K2) Ks) as [L|G]; [exact L | exfalso; apply BC0].
      replace (p + K + K2) with (p + Ks) by (clear - G KK2 LT; lia). exact Zp. }
    assert (CK2: strcspn_defs.cs_in mem c Lc (mem Ⓑ[p + K + K2])).
    { destruct KE2 as [E2|C]; [exfalso; clear - E2 L'; lia|].
      rewrite AG1 in C by (clear - L' BP; L64). apply (agree_cs_in _ _ c Lc (sp - 128) _ AG1) in C; [exact C | clear - BCl; L64]. }
    rewrite ?PK3 in *.
    try replace (1 + p + K + K2) with (p + K + K2 + 1) in * by (clear; lia).
    match goal with |- context [tr_out _ ?st _] =>
      assert (QA := tr_FR_Q sp mem raddr x19 x20 x21 x22 x29 (st V_MEM64) ltac:(clear - GB; L64) S2 W30 W19 W20 W21 W22 W29);
      apply (tr_post_B2 sp mem raddr sv p c Ks Lc x19 x20 x21 x22 x29 K K2 st) end.
    all: simpl_stores in QA.
    all: destruct QA as (Q48 & Q40 & Q32 & Q24 & Q16 & Q8);
         [intros a A1 A2; rewrite (tr_fin_B sp sv) by (clear - A1 A2 SVD SV8 S2; L64);
          rewrite getmem_setmem_below by (clear - A1 A2 GB S2 BP L' KK2; L64); apply FR5; clear - A1 A2; lia|].
    all: simpl_stores.
    all: first
      [ reflexivity | exact Q48 | exact Q40 | exact Q32 | exact Q24 | exact Q16 | exact Q8 | exact NZ
      | exact LT | exact CIm | exact NCK | exact L' | exact NI2m | exact CK2 | exact PK
      | (unfold tr_out; intros a A O; simpl_stores; apply setmem_agree_B; apply setmem_agree_B; apply OUT5; assumption) ]. }
Qed.
