From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  memcpy_armv7 memcpy_family memcpy_blocks memcpy_proof memcpy_aligned_proof
  memcpy_stage_arith memcpy_mod_arith memcpy_mod_window memcpy_done_window.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Definition memcpy_byte_count_bound cs k bytes := k + bytes <= cs R_R2.
Definition memcpy_ptrs_cond cs s k := k < cs R_R2 -> memcpy_ptrs cs s k.
Definition memcpy_remainder_count cs s k := s R_R2 = cs R_R2 - k.
Definition memcpy_modptrs cs s k :=
  s R_R0 = cs R_R0 ⊕ k /\ s R_R1 = cs R_R1 ⊕ k.

Lemma memcpy_cf16 r : r < 32 ->
  (if negb (((r << 28 ⊖ 1) mod 2^32 .& 2147483648 =? 0))
   then if negb (28 =? 0) then 1 else 0 else 0) =
  if 16 <=? r then 1 else 0.
Proof.
  intro H.
  assert (C : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
    r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/
    r = 12 \/ r = 13 \/ r = 14 \/ r = 15 \/ r = 16 \/ r = 17 \/
    r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/
    r = 24 \/ r = 25 \/ r = 26 \/ r = 27 \/ r = 28 \/ r = 29 \/
    r = 30 \/ r = 31) by lia.
  repeat (destruct C as [E|C]; [subst r; reflexivity|]).
  subst r; reflexivity.
Qed.

Lemma memcpy_nf8 r : r < 32 ->
  (if slt 32 ((r << 28) mod 2^32) 0 then 1 else 0) =
  if ((8 <=? r) && (r <? 16)) || (24 <=? r) then 1 else 0.
Proof.
  intro H.
  assert (C : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
    r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/
    r = 12 \/ r = 13 \/ r = 14 \/ r = 15 \/ r = 16 \/ r = 17 \/
    r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/
    r = 24 \/ r = 25 \/ r = 26 \/ r = 27 \/ r = 28 \/ r = 29 \/
    r = 30 \/ r = 31) by lia.
  repeat (destruct C as [E|C]; [subst r; reflexivity|]).
  subst r; reflexivity.
Qed.

Lemma memcpy_bulk_frame_byte_block cs s s' k bytes :
  memcpy_valid cs ->
  k + bytes <= cs R_R2 ->
  memcpy_bulk_frame cs s ->
  s' R_SP = s R_SP ->
  s' V_MEM32 = memcpy_byte_block (s V_MEM32)
    (cs R_R0+k) (cs R_R1+k) bytes ->
  memcpy_bulk_frame cs s'.
Proof.
  intros (DN & SN & SPL & SPH & NO & NOD & NOS) KN FRAME SP MEM.
  unfold memcpy_bulk_frame, memcpy_outer_frame in *.
  destruct FRAME as ((SP0 & O0 & O4 & OLR) & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  assert (SAVED : memcpy_saved_raw (cs R_SP) (s V_MEM32)
    (cs R_R0) (cs R_R4) (cs R_LR) (cs R_R5) (cs R_R6) (cs R_R7)
    (cs R_R8) (cs R_R9) (cs R_R10) (cs R_R11)).
  { unfold memcpy_saved_raw. repeat split; assumption. }
  pose proof (memcpy_byte_block_saved_raw (cs R_SP) (s V_MEM32)
    (cs R_R0) (cs R_R1) (cs R_R2) k bytes
    (cs R_R0) (cs R_R4) (cs R_LR) (cs R_R5) (cs R_R6) (cs R_R7)
    (cs R_R8) (cs R_R9) (cs R_R10) (cs R_R11)
    SPL SPH NOD KN SAVED) as SAVEB.
  destruct SAVEB as (Q0 & Q4 & QLR & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
  rewrite MEM. unfold memcpy_outer_saved, memcpy_bulk_saved.
  repeat split; try assumption. rewrite SP. exact SP0.
Qed.

Lemma memcpy_window_byte_block cs s s' k0 k bytes bound :
  memcpy_valid cs ->
  k0 <= k ->
  k + bytes <= cs R_R2 ->
  cs R_R2 - k0 < 32 ->
  memcpy_source_p cs s ->
  memcpy_copied_p cs s k ->
  memcpy_bulk_frame cs s ->
  s' R_SP = s R_SP ->
  s' R_R0 = cs R_R0 ⊕ (k+bytes) ->
  s' R_R1 = cs R_R1 ⊕ (k+bytes) ->
  s' R_R2 = cs R_R2 - k0 ->
  s' V_MEM32 = memcpy_byte_block (s V_MEM32)
    (cs R_R0+k) (cs R_R1+k) bytes ->
  cs R_R2 - (k+bytes) = (cs R_R2-k0) mod bound ->
  memcpy_aligned_mod_window bound cs s'.
Proof.
  intros V K0 KN REM0 SRC COPY FRAME SP R0 R1 R2 MEM REM.
  destruct V as (DN & SN & SPL & SPH & NO & NOD & NOS).
  pose proof (memcpy_byte_block_correct (cs V_MEM32) (s V_MEM32)
    (cs R_R0) (cs R_R1) (cs R_R2) k bytes NO DN KN SRC COPY)
    as [SRCB COPYB].
  unfold memcpy_aligned_mod_window. exists k0, (k+bytes).
  split; [lia|]. split; [exact KN|]. split; [exact REM0|]. split; [exact REM|].
  split; [exact R0|]. split; [exact R1|]. split; [exact R2|].
  rewrite MEM. split; [exact SRCB|].
  split; [exact COPYB|].
  eapply memcpy_bulk_frame_byte_block; try eassumption.
  unfold memcpy_valid. repeat split; assumption.
Qed.

Lemma memcpy_window_word_block cs s s' k0 k words bound :
  memcpy_valid cs ->
  k0 <= k ->
  k + 4*words <= cs R_R2 ->
  cs R_R2 - k0 < 32 ->
  memcpy_source_p cs s ->
  memcpy_copied_p cs s k ->
  memcpy_bulk_frame cs s ->
  s' R_SP = s R_SP ->
  s' R_R0 = cs R_R0 ⊕ (k+4*words) ->
  s' R_R1 = cs R_R1 ⊕ (k+4*words) ->
  s' R_R2 = cs R_R2 - k0 ->
  s' V_MEM32 = memcpy_word_block (s V_MEM32)
    (cs R_R0+k) (cs R_R1+k) words ->
  cs R_R2 - (k+4*words) = (cs R_R2-k0) mod bound ->
  memcpy_aligned_mod_window bound cs s'.
Proof.
  intros V K0 KN REM0 SRC COPY FRAME SP R0 R1 R2 MEM REM.
  destruct V as (DN & SN & SPL & SPH & NO & NOD & NOS).
  pose proof (memcpy_word_block_correct (cs V_MEM32) (s V_MEM32)
    (cs R_R0) (cs R_R1) (cs R_R2) k words NO DN KN SRC COPY)
    as [SRCB COPYB].
  unfold memcpy_aligned_mod_window. exists k0, (k+4*words).
  split; [lia|]. split; [exact KN|]. split; [exact REM0|]. split; [exact REM|].
  split; [exact R0|]. split; [exact R1|]. split; [exact R2|].
  rewrite MEM. split; [exact SRCB|].
  split; [exact COPYB|].
  eapply memcpy_bulk_frame_block; try eassumption.
  unfold memcpy_valid. repeat split; assumption.
Qed.

Opaque memcpy_aligned_mod_window.

Ltac arm7_step_cond_rw CF NF :=
  let c2 := fresh "c2" in let s2 := fresh "s2" in
  let x2 := fresh "x2" in let XS2 := fresh "XS2" in
  eapply NIStep; [reflexivity|reflexivity|];
  intros c2 s2 x2 XS2; step_stmt XS2;
  abstract_ignored_vars XS2; psimpl_hyp XS2;
  simpl_memaccs XS2; destruct_memaccs XS2; try generalize_trace;
  try rewrite CF, NF in XS2;
  repeat match goal with
  | [H : negb _ = _ |- _] => try rewrite H in XS2
  | [H : (_ <=? _) = _ |- _] => try rewrite H in XS2
  | [H : (_ <? _) = _ |- _] => try rewrite H in XS2
  end;
  psimpl_hyp XS2;
  lazymatch type of XS2 with
  | exec_stmt _ _ (Seq (Seq (if ?c then _ else _) _) _) _ _ _ =>
      let BC := fresh "BC" in destruct c eqn:BC
  | exec_stmt _ _ (Seq (if ?c then _ else _) _) _ _ _ =>
      let BC := fresh "BC" in destruct c eqn:BC
  | exec_stmt _ _ (if ?c then _ else _) _ _ _ =>
      let BC := fresh "BC" in destruct c eqn:BC
  | _ => idtac
  end;
  repeat ISA_step_and_simplify XS2;
  destruct XS2 as [XS2 X2]; subst x2;
  try (let rt := fresh in set (rt := reset_temps _ _) at 1;
    psimpl_hyp rt; subst rt; rewrite XS2; clear XS2; try clear s2);
  try rewrite exitof_none; try rewrite exitof_some;
  try lazymatch goal with |- context [Addr (?a+?sz)] => simpl (a+sz) end;
  try ISA_invhere.

Ltac memcpy_stage16_arith cs k :=
  destruct (16 <=? cs R_R2-k) eqn:C16;
  repeat match goal with [H : negb _ = _ |- _] => psimpl in H end;
  try discriminate;
  destruct (8 <=? cs R_R2-k) eqn:C8;
  destruct (cs R_R2-k <? 16) eqn:C8_16;
  destruct (24 <=? cs R_R2-k) eqn:C24;
  repeat match goal with [H : negb _ = _ |- _] => psimpl in H end;
  try discriminate;
  repeat match goal with
  | [H : (_ <=? _) = true |- _] => apply N.leb_le in H
  | [H : (_ <=? _) = false |- _] => apply N.leb_gt in H
  | [H : (_ <? _) = true |- _] => apply N.ltb_lt in H
  | [H : (_ <? _) = false |- _] => apply N.ltb_ge in H
  end; lia.

Ltac memcpy_window_word_finish s k w A NE E0 E1 REM0 :=
  eapply memcpy_window_word_block with (s := s) (k0 := k) (k := k) (words := w);
  [assumption|clear; lia|rewrite NE; try rewrite N.add_0_r; exact (proj1 A)|
   rewrite NE; exact REM0|
   assumption|assumption|assumption|
   psimpl; reflexivity|psimpl; rewrite E0; f_equal; clear; lia|
   psimpl; rewrite E1; f_equal; clear; lia|psimpl; rewrite NE; reflexivity|
   unfold memcpy_word_block; cbn; psimpl; try rewrite E0; try rewrite E1; reflexivity|
   rewrite NE; try rewrite N.add_0_r; exact (proj2 A)].

Lemma memcpy_aligned_remainder_next cs s t :
  models arm7typctx cs ->
  memcpy_valid cs ->
  memcpy_aligned_remainder cs s ->
  nextinv memcpy_armv7 (memcpy_invs cs) memcpy_exit false
    ((Addr memcpy_aligned_remainder_address, s) :: t).
Proof.
  intros MDL VALID PRE.
  unfold memcpy_aligned_remainder, memcpy_bulk_frame, memcpy_outer_frame,
    memcpy_outer_saved, memcpy_bulk_saved in PRE.
  destruct PRE as (k & KN & REM & R0 & R1 & R2 & SRC & COPY &
    (SP & O0 & O4 & OLR) & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  assert (V := VALID).
  assert (PTR : memcpy_ptrs_cond cs s k).
  { intro HK. destruct VALID as (DN & SN & SPL & SPH & NO & NOD & NOS).
    unfold memcpy_ptrs. split; [rewrite R0|rewrite R1]; psimpl;
      rewrite N.mod_small by lia; reflexivity. }
  assert (COUNT : memcpy_remainder_count cs s k) by exact R2.
  assert (MODPTR : memcpy_modptrs cs s k) by (split; assumption).
  assert (SRCP : memcpy_source_p cs s) by exact SRC.
  assert (COPYP : memcpy_copied_p cs s k) by exact COPY.
  assert (FRAME : memcpy_bulk_frame cs s).
  { unfold memcpy_bulk_frame, memcpy_outer_frame,
      memcpy_outer_saved, memcpy_bulk_saved. repeat split; assumption. }
  assert (BOUND : memcpy_byte_count_bound cs k (cs R_R2-k)).
  { unfold memcpy_byte_count_bound. rewrite N.add_comm, N.sub_add by exact KN. lia. }
  destruct VALID as (DN & SN & SPL & SPH & NO & NOD & NOS).
  do 2 arm7_step.
  - psimpl in BC. rewrite N.mod_small in BC by exact REM.
    destruct (cs R_R2-k =? 0) eqn:Z; simpl in BC; try discriminate.
    apply N.eqb_eq in Z.
    unfold memcpy_remainder_count in COUNT. rewrite R2 in COUNT.
    unfold memcpy_aligned_done_window. exists k, k, k.
    split; [clear; lia|]. split; [clear; lia|]. split; [exact KN|].
    split; [exact REM|]. split; [rewrite Z; reflexivity|].
    destruct MODPTR as [M0 M1].
    split; [exact M0|]. split; [exact M1|]. split; [exact COUNT|].
    split; [exact SRCP|]. split; [exact COPYP|]. exact FRAME.
  - assert (CF := memcpy_cf16 (cs R_R2-k) REM).
    assert (NF := memcpy_nf8 (cs R_R2-k) REM).
    do 2 arm7_step.
    do 7 arm7_step_cond_rw CF NF.
    all: elimstore; psimpl.
    all: try (exfalso; clear - BC0 BC1 BC2; congruence).
    all: assert (NE : cs R_R2 = vR_R2) by
      (clear - COUNT R2 KN BOUND;
       unfold memcpy_remainder_count in COUNT;
       unfold memcpy_byte_count_bound in BOUND; lia).
    all: pose proof V as V0; unfold memcpy_valid in V0;
      destruct V0 as (DN0 & SN0 & SPL0 & SPH0 & NO0 & NOD0 & NOS0).
    all: pose proof MODPTR as MP; unfold memcpy_modptrs in MP;
      destruct MP as [M0 M1]; rewrite R0 in M0; rewrite R1 in M1;
      psimpl in M0; psimpl in M1.
    all: pose proof (memcpy_nonzero_of_bcc _ REM BC) as NZ;
      assert (KLT : k < vR_R2) by (clear - k NZ; lia).
    all: assert (E0 : cs R_R0 = vR_R0) by
      (symmetry; eapply (memcpy_madd_cancel_strict vR_R2 (cs R_R2) vR_R0 (cs R_R0) k);
       [exact DN|exact DN0|exact KLT|rewrite NE; exact KLT|exact M0]).
    all: assert (E1 : cs R_R1 = vR_R1) by
      (symmetry; eapply (memcpy_madd_cancel_strict vR_R2 (cs R_R2) vR_R1 (cs R_R1) k);
       [exact SN|exact SN0|exact KLT|rewrite NE; exact KLT|exact M1]).
    * pose proof (memcpy_stage24_mod_advance _ _ KN REM BC2 BC1) as A.
      memcpy_window_word_finish s k 6 A NE E0 E1 REM.
    * pose proof (memcpy_stage16_mod_advance _ _ KN REM BC2 BC1) as A.
      memcpy_window_word_finish s k 4 A NE E0 E1 REM.
    * pose proof (memcpy_stage8_mod_advance _ _ KN REM BC2 BC1) as A.
      memcpy_window_word_finish s k 2 A NE E0 E1 REM.
    * pose proof (memcpy_stage0_mod_advance _ _ KN REM BC2 BC1) as A.
      memcpy_window_word_finish s k 0 A NE E0 E1 REM.
Qed.
