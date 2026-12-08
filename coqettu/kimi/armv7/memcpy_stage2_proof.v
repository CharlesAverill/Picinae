From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  memcpy_armv7 memcpy_family memcpy_blocks memcpy_chunks memcpy_proof
  memcpy_aligned_proof memcpy_mod_window memcpy_remainder_proof
  memcpy_stage_arith memcpy_stage2_arith.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Lemma memcpy_bulk_frame_chunk2 cs s s' k len1 len2 :
  memcpy_valid cs ->
  k + (len1+len2) <= cs R_R2 ->
  memcpy_bulk_frame cs s ->
  s' R_SP = s R_SP ->
  s' V_MEM32 = memcpy_chunk2 (s V_MEM32)
    (cs R_R0+k) (cs R_R1+k) len1 len2 ->
  memcpy_bulk_frame cs s'.
Proof.
  intros (DN & SN & SPL & SPH & NO & NOD & NOS) KN FRAME SP MEM.
  unfold memcpy_bulk_frame, memcpy_outer_frame in *.
  destruct FRAME as ((SP0 & O0 & O4 & OLR) & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  assert (SAVED : memcpy_saved_raw (cs R_SP) (s V_MEM32)
    (cs R_R0) (cs R_R4) (cs R_LR) (cs R_R5) (cs R_R6) (cs R_R7)
    (cs R_R8) (cs R_R9) (cs R_R10) (cs R_R11)).
  { unfold memcpy_saved_raw. repeat split; assumption. }
  pose proof (memcpy_chunk2_saved_raw (cs R_SP) (s V_MEM32)
    (cs R_R0) (cs R_R1) (cs R_R2) k len1 len2
    (cs R_R0) (cs R_R4) (cs R_LR) (cs R_R5) (cs R_R6) (cs R_R7)
    (cs R_R8) (cs R_R9) (cs R_R10) (cs R_R11)
    SPL SPH NOD KN SAVED) as SAVEB.
  destruct SAVEB as (Q0 & Q4 & QLR & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
  rewrite MEM. unfold memcpy_outer_saved, memcpy_bulk_saved.
  repeat split; try assumption. rewrite SP. exact SP0.
Qed.

Lemma memcpy_mod_window_chunk2 cs s s' k0 k len1 len2 modulus :
  memcpy_valid cs ->
  k0 <= k ->
  k + (len1+len2) <= cs R_R2 ->
  cs R_R2 - k0 < 32 ->
  memcpy_source_p cs s ->
  memcpy_copied_p cs s k ->
  memcpy_bulk_frame cs s ->
  s' R_SP = s R_SP ->
  s' R_R0 = cs R_R0 ⊕ (k+(len1+len2)) ->
  s' R_R1 = cs R_R1 ⊕ (k+(len1+len2)) ->
  s' R_R2 = cs R_R2 - k0 ->
  s' V_MEM32 = memcpy_chunk2 (s V_MEM32)
    (cs R_R0+k) (cs R_R1+k) len1 len2 ->
  cs R_R2 - (k+(len1+len2)) = (cs R_R2-k0) mod modulus ->
  memcpy_aligned_mod_window modulus cs s'.
Proof.
  intros V K0 KN REM0 SRC COPY FRAME SP R0 R1 R2 MEM REM.
  destruct V as (DN & SN & SPL & SPH & NO & NOD & NOS).
  pose proof (memcpy_chunk2_correct (cs V_MEM32) (s V_MEM32)
    (cs R_R0) (cs R_R1) (cs R_R2) k len1 len2 NO DN KN SRC COPY)
    as [SRCB COPYB].
  unfold memcpy_aligned_mod_window. exists k0, (k+(len1+len2)).
  split; [lia|]. split; [exact KN|]. split; [exact REM0|]. split; [exact REM|].
  split; [exact R0|]. split; [exact R1|]. split; [exact R2|].
  rewrite MEM. split; [exact SRCB|].
  split; [exact COPYB|].
  eapply memcpy_bulk_frame_chunk2; try eassumption.
  unfold memcpy_valid. repeat split; assumption.
Qed.

Lemma memcpy_mod_window_unpack modulus cs s :
  memcpy_aligned_mod_window modulus cs s ->
  exists k0 k, k0 <= k /\ k <= cs R_R2 /\ cs R_R2 - k0 < 32 /\
    cs R_R2 - k = (cs R_R2 - k0) mod modulus /\
    s R_R0 = cs R_R0 ⊕ k /\ s R_R1 = cs R_R1 ⊕ k /\
    s R_R2 = cs R_R2 - k0 /\
    memcpy_source (cs V_MEM32) (s V_MEM32) (cs R_R1) (cs R_R2) /\
    memcpy_copied (cs V_MEM32) (s V_MEM32) (cs R_R0) (cs R_R1) k /\
    memcpy_bulk_frame cs s.
Proof. unfold memcpy_aligned_mod_window. auto. Qed.

Opaque memcpy_aligned_mod_window.

Definition memcpy_stage2_word_bytes r := if 4 <=? r mod 8 then 4 else 0.
Definition memcpy_stage2_half_bytes r := if 2 <=? r mod 4 then 2 else 0.

Ltac memcpy_stage2_finish s k0 k l1 l2 A NE E0 E1 REM0 :=
  eapply memcpy_mod_window_chunk2 with
    (s := s) (k0 := k0) (k := k) (len1 := l1) (len2 := l2);
  [assumption|assumption|rewrite NE; try rewrite N.add_0_r; exact (proj1 A)|
   rewrite NE; exact REM0|assumption|assumption|assumption|
   psimpl; reflexivity|psimpl; rewrite E0; f_equal; clear; lia|
   psimpl; rewrite E1; f_equal; clear; lia|psimpl; rewrite NE; reflexivity|
   unfold memcpy_chunk2; cbn; psimpl; try rewrite E0; try rewrite E1; reflexivity|
   rewrite NE; try rewrite N.add_0_r; exact (proj2 A)].

Lemma memcpy_aligned_stage2_next cs s t :
  models arm7typctx cs ->
  memcpy_valid cs ->
  memcpy_aligned_mod_window 8 cs s ->
  nextinv memcpy_armv7 (memcpy_invs cs) memcpy_exit false
    ((Addr memcpy_aligned_stage16_address, s) :: t).
Proof.
  intros MDL VALID PRE.
  pose proof (memcpy_mod_window_unpack _ _ _ PRE) as PRE'.
  clear PRE. rename PRE' into PRE.
  unfold memcpy_bulk_frame, memcpy_outer_frame,
    memcpy_outer_saved, memcpy_bulk_saved in PRE.
  destruct PRE as (k0 & k & K0 & KN & REM0 & MOD & R0 & R1 & R2 & SRC & COPY &
    (SP & O0 & O4 & OLR) & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  assert (V := VALID).
  assert (COUNT : memcpy_remainder_count cs s k0) by exact R2.
  assert (MODPTR : memcpy_modptrs cs s k) by (split; assumption).
  assert (SRCP : memcpy_source_p cs s) by exact SRC.
  assert (COPYP : memcpy_copied_p cs s k) by exact COPY.
  assert (FRAME : memcpy_bulk_frame cs s).
  { unfold memcpy_bulk_frame, memcpy_outer_frame,
      memcpy_outer_saved, memcpy_bulk_saved. repeat split; assumption. }
  assert (K0N : k0 <= cs R_R2) by (clear - K0 KN; lia).
  assert (BOUND : memcpy_byte_count_bound cs k0 (cs R_R2-k0)).
  { unfold memcpy_byte_count_bound. rewrite N.add_comm, N.sub_add by exact K0N. lia. }
  pose proof (MDL R_R0 32 eq_refl) as CB0.
  pose proof (MDL R_R1 32 eq_refl) as CB1.
  assert (CF := memcpy_cf4 (cs R_R2-k0) REM0).
  assert (NF := memcpy_nf2 (cs R_R2-k0) REM0).
  destruct VALID as (DN & SN & SPL & SPH & NO & NOD & NOS).
  do 2 arm7_step.
  do 7 arm7_step_cond_rw CF NF.
  all: elimstore; psimpl.
  all: try discriminate BC.
  all: try (exfalso; clear - BC0 BC1 BC2; congruence).
  all: assert (NE : cs R_R2 = vR_R2) by
    (clear - COUNT R2 K0 KN BOUND;
     unfold memcpy_remainder_count in COUNT;
     unfold memcpy_byte_count_bound in BOUND; lia).
  all: pose proof V as V0; unfold memcpy_valid in V0;
    destruct V0 as (DN0 & SN0 & SPL0 & SPH0 & NO0 & NOD0 & NOS0).
  all: pose proof MODPTR as MP; unfold memcpy_modptrs in MP;
    destruct MP as [M0 M1]; rewrite R0 in M0; rewrite R1 in M1;
    psimpl in M0; psimpl in M1.
  * pose proof (memcpy_stage2_6_advance _ _ _ K0 KN REM0 MOD BC1 BC0) as A.
    assert (KLT : k < vR_R2) by (clear - k A; destruct A as [A1 A2]; lia).
    assert (E0 : cs R_R0 = vR_R0) by
      (symmetry; eapply (memcpy_madd_cancel_strict vR_R2 (cs R_R2) vR_R0 (cs R_R0) k);
       [exact DN|exact DN0|exact KLT|rewrite NE; exact KLT|exact M0]).
    assert (E1 : cs R_R1 = vR_R1) by
      (symmetry; eapply (memcpy_madd_cancel_strict vR_R2 (cs R_R2) vR_R1 (cs R_R1) k);
       [exact SN|exact SN0|exact KLT|rewrite NE; exact KLT|exact M1]).
    memcpy_stage2_finish s k0 k 4 2 A NE E0 E1 REM0.
  * pose proof (memcpy_stage2_4_advance _ _ _ K0 KN REM0 MOD BC1 BC0) as A.
    assert (KLT : k < vR_R2) by (clear - k A; destruct A as [A1 A2]; lia).
    assert (E0 : cs R_R0 = vR_R0) by
      (symmetry; eapply (memcpy_madd_cancel_strict vR_R2 (cs R_R2) vR_R0 (cs R_R0) k);
       [exact DN|exact DN0|exact KLT|rewrite NE; exact KLT|exact M0]).
    assert (E1 : cs R_R1 = vR_R1) by
      (symmetry; eapply (memcpy_madd_cancel_strict vR_R2 (cs R_R2) vR_R1 (cs R_R1) k);
       [exact SN|exact SN0|exact KLT|rewrite NE; exact KLT|exact M1]).
    memcpy_stage2_finish s k0 k 4 0 A NE E0 E1 REM0.
  * pose proof (memcpy_stage2_2_advance _ _ _ K0 KN REM0 MOD BC1 BC0) as A.
    assert (KLT : k < vR_R2) by (clear - k A; destruct A as [A1 A2]; lia).
    assert (E0 : cs R_R0 = vR_R0) by
      (symmetry; eapply (memcpy_madd_cancel_strict vR_R2 (cs R_R2) vR_R0 (cs R_R0) k);
       [exact DN|exact DN0|exact KLT|rewrite NE; exact KLT|exact M0]).
    assert (E1 : cs R_R1 = vR_R1) by
      (symmetry; eapply (memcpy_madd_cancel_strict vR_R2 (cs R_R2) vR_R1 (cs R_R1) k);
       [exact SN|exact SN0|exact KLT|rewrite NE; exact KLT|exact M1]).
    memcpy_stage2_finish s k0 k 0 2 A NE E0 E1 REM0.
  * pose proof (memcpy_stage2_0_advance _ _ _ K0 KN REM0 MOD BC1 BC0) as A.
    memcpy_stage2_finish s k0 k 0 0 A NE M0 M1 REM0.
Qed.
