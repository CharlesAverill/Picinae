From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  memcpy_armv7 memcpy_family memcpy_blocks memcpy_chunks memcpy_proof
  memcpy_aligned_proof memcpy_mod_window memcpy_remainder_proof
  memcpy_stage_arith memcpy_stage2_arith memcpy_stage2_proof memcpy_done_window
  memcpy_addr_math.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Opaque memcpy_aligned_mod_window.

Lemma memcpy_done_chunk2 cs s s' k0 k len1 len2 :
  memcpy_valid cs ->
  k0 <= k ->
  k + (len1+len2) <= cs R_R2 ->
  cs R_R2 - k0 < 32 ->
  memcpy_source_p cs s ->
  memcpy_copied_p cs s k ->
  memcpy_bulk_frame cs s ->
  s' R_SP = s R_SP ->
  s' R_R0 = cs R_R0 ⊕ k ->
  s' R_R1 = cs R_R1 ⊕ k ->
  s' R_R2 = cs R_R2 - k0 ->
  s' V_MEM32 = memcpy_chunk2 (s V_MEM32)
    (cs R_R0+k) (cs R_R1+k) len1 len2 ->
  cs R_R2 - (k+(len1+len2)) = (cs R_R2-k0) mod 1 ->
  memcpy_aligned_done_window cs s'.
Proof.
  intros V K0 KN REM0 SRC COPY FRAME SP R0 R1 R2 MEM REM.
  destruct V as (DN & SN & SPL & SPH & NO & NOD & NOS).
  pose proof (memcpy_chunk2_correct (cs V_MEM32) (s V_MEM32)
    (cs R_R0) (cs R_R1) (cs R_R2) k len1 len2 NO DN KN SRC COPY)
    as [SRCB COPYB].
  unfold memcpy_aligned_done_window. exists k0, k, (k+(len1+len2)).
  split; [exact K0|]. split; [lia|]. split; [exact KN|].
  split; [exact REM0|]. split; [exact REM|].
  split; [exact R0|]. split; [exact R1|]. split; [exact R2|].
  rewrite MEM. split; [exact SRCB|].
  split; [exact COPYB|].
  eapply memcpy_bulk_frame_chunk2; try eassumption.
  unfold memcpy_valid. repeat split; assumption.
Qed.

Lemma memcpy_done_window_unpack cs s :
  memcpy_aligned_done_window cs s ->
  exists k0 kp kc, k0 <= kp /\ kp <= kc /\ kc <= cs R_R2 /\
    cs R_R2 - k0 < 32 /\ cs R_R2 - kc = (cs R_R2 - k0) mod 1 /\
    s R_R0 = cs R_R0 ⊕ kp /\ s R_R1 = cs R_R1 ⊕ kp /\
    s R_R2 = cs R_R2 - k0 /\
    memcpy_source (cs V_MEM32) (s V_MEM32) (cs R_R1) (cs R_R2) /\
    memcpy_copied (cs V_MEM32) (s V_MEM32) (cs R_R0) (cs R_R1) kc /\
    memcpy_bulk_frame cs s.
Proof. unfold memcpy_aligned_done_window. auto. Qed.

Opaque memcpy_aligned_done_window.

Ltac memcpy_final_finish s k0 k l A NE M0 M1 E0 E1 REM0 :=
  eapply memcpy_done_chunk2 with
    (s := s) (k0 := k0) (k := k) (len1 := l) (len2 := 0);
  [assumption|assumption|rewrite NE; try rewrite N.add_0_r; exact (proj1 A)|
   rewrite NE; exact REM0|assumption|assumption|assumption|
   psimpl; reflexivity|psimpl; exact M0|psimpl; exact M1|
   psimpl; rewrite NE; reflexivity|
   unfold memcpy_chunk2; cbn; psimpl; try rewrite E0; try rewrite E1;
   rewrite setmem_0; reflexivity|
   rewrite NE; try rewrite N.add_0_r; exact (proj2 A)].

Lemma memcpy_aligned_final_next cs s t :
  models arm7typctx cs ->
  memcpy_valid cs ->
  memcpy_aligned_mod_window 2 cs s ->
  nextinv memcpy_armv7 (memcpy_invs cs) memcpy_exit false
    ((Addr memcpy_aligned_stage2_address, s) :: t).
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
  assert (BOUND : memcpy_byte_count_bound cs k0 (cs R_R2-k0)).
  { unfold memcpy_byte_count_bound. rewrite N.add_comm, N.sub_add by lia. lia. }
  assert (MB : (cs R_R2-k0) mod 2 < 2) by (apply N.mod_lt; lia).
  assert (CASES : cs R_R2-k = 0 \/ cs R_R2-k = 1) by lia.
  assert (CF : cs R_R2 = cs R_R2) by reflexivity.
  assert (NF : cs R_R2 = cs R_R2) by reflexivity.
  destruct VALID as (DN & SN & SPL & SPH & NO & NOD & NOS).
  destruct CASES as [E|E]; rewrite E in MOD;
    do 4 arm7_step_cond_rw CF NF.
  all: elimstore; psimpl.
  all: try (exfalso; clear - BC BC0; congruence).
  all: assert (NE : cs R_R2 = vR_R2) by
    (clear - COUNT R2 K0 KN BOUND;
     unfold memcpy_remainder_count in COUNT;
     unfold memcpy_byte_count_bound in BOUND; lia).
  all: pose proof V as V0; unfold memcpy_valid in V0;
    destruct V0 as (DN0 & SN0 & SPL0 & SPH0 & NO0 & NOD0 & NOS0).
  all: pose proof MODPTR as MP; unfold memcpy_modptrs in MP;
    destruct MP as [M0 M1]; rewrite R0 in M0; rewrite R1 in M1;
    psimpl in M0; psimpl in M1.
    all: assert (MOD1 : (vR_R2-k0) mod 1 < 1) by (apply N.mod_lt; discriminate).
  - assert (A : k <= vR_R2 /\ vR_R2-k = (vR_R2-k0) mod 1).
    { split; [exact KN|clear - MOD1 E; lia]. }
    memcpy_final_finish s k0 k 0 A NE M0 M1 M0 M1 REM0.
  - exfalso. rewrite <- MOD in BC. discriminate.
  - exfalso. rewrite <- MOD in BC. discriminate.
  - assert (KLT : k < vR_R2) by (clear - k E; lia).
    assert (E0 : cs R_R0 = vR_R0) by
      (symmetry; eapply (memcpy_madd_cancel_strict vR_R2 (cs R_R2) vR_R0 (cs R_R0) k);
       [exact DN|exact DN0|exact KLT|rewrite NE; exact KLT|exact M0]).
    assert (E1 : cs R_R1 = vR_R1) by
      (symmetry; eapply (memcpy_madd_cancel_strict vR_R2 (cs R_R2) vR_R1 (cs R_R1) k);
       [exact SN|exact SN0|exact KLT|rewrite NE; exact KLT|exact M1]).
    assert (A : k+1 <= vR_R2 /\ vR_R2-(k+1) = (vR_R2-k0) mod 1).
    { split; [clear - k E; lia|clear - MOD1 E; lia]. }
    memcpy_final_finish s k0 k 1 A NE M0 M1 E0 E1 REM0.
Qed.

Lemma memcpy_aligned_done_next cs s t :
  models arm7typctx cs ->
  memcpy_valid cs ->
  memcpy_aligned_done_window cs s ->
  nextinv memcpy_armv7 (memcpy_invs cs) memcpy_exit false
    ((Addr memcpy_aligned_done_address, s) :: t).
Proof.
  intros MDL VALID PRE.
  pose proof (memcpy_done_window_unpack _ _ PRE) as PRE'.
  clear PRE. rename PRE' into PRE.
  unfold memcpy_bulk_frame, memcpy_outer_frame,
    memcpy_outer_saved, memcpy_bulk_saved in PRE.
  destruct PRE as (k0 & kp & kc & K0 & KP & KN & REM0 & MOD & R0 & R1 & R2 & SRC & COPY &
    (SP & O0 & O4 & OLR) & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  destruct VALID as (DN & SN & SPL & SPH & NO & NOD & NOS).
  assert (MOD1 : (cs R_R2-k0) mod 1 < 1) by (apply N.mod_lt; discriminate).
  do 2 arm7_step.
  elimstore; psimpl.
  split.
  - intros i HI. apply COPY. lia.
  - repeat split; try assumption; try reflexivity.
    + rewrite (memcpy_sp40_add vR_SP 4 SPL SPH) in B6 by lia. exact B6.
    + rewrite (memcpy_sp40_add vR_SP 8 SPL SPH) in B7 by lia. exact B7.
    + rewrite (memcpy_sp40_add vR_SP 12 SPL SPH) in B8 by lia. exact B8.
    + rewrite (memcpy_sp40_add vR_SP 16 SPL SPH) in B9 by lia. exact B9.
    + rewrite (memcpy_sp40_add vR_SP 20 SPL SPH) in B10 by lia. exact B10.
    + rewrite (memcpy_sp40_add vR_SP 24 SPL SPH) in B11 by lia. exact B11.
Qed.
