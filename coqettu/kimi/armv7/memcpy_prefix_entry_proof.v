From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  memcpy_armv7 memcpy_family memcpy_proof memcpy_prefix memcpy_small_proof
  memcpy_prologue memcpy_remainder_proof memcpy_prefix_arith.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Lemma memcpy_prefix_entry_zero_next cs s t :
  models arm7typctx cs ->
  memcpy_valid cs ->
  s = cs ->
  4 <= cs R_R2 ->
  (0-cs R_R1) .& 3 = 0 ->
  nextinv memcpy_armv7 (memcpy_invs cs) memcpy_exit false
    ((Addr memcpy_entry, s) :: t).
Proof.
  intros MDL VALID SSMALL LARGE ALIGN.
  assert (E0 : cs R_R0 = s R_R0) by (rewrite SSMALL; reflexivity).
  assert (E1 : cs R_R1 = s R_R1) by (rewrite SSMALL; reflexivity).
  assert (E2 : cs R_R2 = s R_R2) by (rewrite SSMALL; reflexivity).
  assert (ESP : cs R_SP = s R_SP) by (rewrite SSMALL; reflexivity).
  assert (ELR : cs R_LR = s R_LR) by (rewrite SSMALL; reflexivity).
  assert (E4 : cs R_R4 = s R_R4) by (rewrite SSMALL; reflexivity).
  assert (E5 : cs R_R5 = s R_R5) by (rewrite SSMALL; reflexivity).
  assert (E6 : cs R_R6 = s R_R6) by (rewrite SSMALL; reflexivity).
  assert (E7 : cs R_R7 = s R_R7) by (rewrite SSMALL; reflexivity).
  assert (E8 : cs R_R8 = s R_R8) by (rewrite SSMALL; reflexivity).
  assert (E9 : cs R_R9 = s R_R9) by (rewrite SSMALL; reflexivity).
  assert (E10 : cs R_R10 = s R_R10) by (rewrite SSMALL; reflexivity).
  assert (E11 : cs R_R11 = s R_R11) by (rewrite SSMALL; reflexivity).
  assert (EM : cs V_MEM32 = s V_MEM32) by (rewrite SSMALL; reflexivity).
  assert (B0 : s R_R0 < 2^32).
  { pose proof (MDL R_R0 32 eq_refl) as B. rewrite <- SSMALL in B. exact B. }
  assert (B1 : s R_R1 < 2^32).
  { pose proof (MDL R_R1 32 eq_refl) as B. rewrite <- SSMALL in B. exact B. }
  destruct VALID as (DN & SN & SPL & SPH & NO & NOD & NOS).
  do 7 (try arm7_step).
  all: repeat match goal with [H : negb _ = _ |- _] => psimpl in H end.
  all: try (destruct (4 <=? s R_R2) eqn:C; simpl in BC; try discriminate;
    apply N.leb_gt in C; lia).
  all: try (exfalso; rewrite ALIGN in BC; simpl in BC; discriminate).
  all: try rewrite <- E0 in *; try rewrite <- E1 in *; try rewrite <- E2 in *;
    try rewrite <- ESP in *; try rewrite <- ELR in *; try rewrite <- E4 in *;
    try rewrite <- E5 in *; try rewrite <- E6 in *; try rewrite <- E7 in *;
    try rewrite <- E8 in *; try rewrite <- E9 in *; try rewrite <- E10 in *;
    try rewrite <- E11 in *; try rewrite <- EM in *.
    rewrite <- SSMALL in *. psimpl.
    unfold memcpy_prefix, memcpy_outer_frame, memcpy_outer_saved.
    exists 0. split; [lia|]. split; [lia|].
    split; [rewrite N.add_0_r, N.mod_small by exact B0; reflexivity|].
    split; [rewrite N.add_0_r, N.mod_small by exact B1; reflexivity|].
    split; [psimpl; reflexivity|].
    split; [apply (memcpy_prologue_source (s V_MEM32) (s R_SP) (s R_R1) (s R_R2)
      (s R_LR) (s R_R4) (s R_R0) SPL SPH NOS)|].
    split; [apply memcpy_copied_zero|].
    repeat split; try reflexivity; elimstore; psimpl; try reflexivity.
Qed.

Lemma memcpy_prefix_entry_nonzero_next cs s t a :
  models arm7typctx cs ->
  memcpy_valid cs ->
  s = cs ->
  4 <= cs R_R2 ->
  1 <= a < 4 ->
  (0-cs R_R1) .& 3 = a ->
  nextinv memcpy_armv7 (memcpy_invs cs) memcpy_exit false
    ((Addr memcpy_entry, s) :: t).
Proof.
  intros MDL VALID SSMALL LARGE ALO AHI ALIGN.
  assert (E0 : cs R_R0 = s R_R0) by (rewrite SSMALL; reflexivity).
  assert (E1 : cs R_R1 = s R_R1) by (rewrite SSMALL; reflexivity).
  assert (E2 : cs R_R2 = s R_R2) by (rewrite SSMALL; reflexivity).
  assert (ESP : cs R_SP = s R_SP) by (rewrite SSMALL; reflexivity).
  assert (ELR : cs R_LR = s R_LR) by (rewrite SSMALL; reflexivity).
  assert (E4 : cs R_R4 = s R_R4) by (rewrite SSMALL; reflexivity).
  assert (E5 : cs R_R5 = s R_R5) by (rewrite SSMALL; reflexivity).
  assert (E6 : cs R_R6 = s R_R6) by (rewrite SSMALL; reflexivity).
  assert (E7 : cs R_R7 = s R_R7) by (rewrite SSMALL; reflexivity).
  assert (E8 : cs R_R8 = s R_R8) by (rewrite SSMALL; reflexivity).
  assert (E9 : cs R_R9 = s R_R9) by (rewrite SSMALL; reflexivity).
  assert (E10 : cs R_R10 = s R_R10) by (rewrite SSMALL; reflexivity).
  assert (E11 : cs R_R11 = s R_R11) by (rewrite SSMALL; reflexivity).
  assert (EM : cs V_MEM32 = s V_MEM32) by (rewrite SSMALL; reflexivity).
  assert (B0 : s R_R0 < 2^32).
  { pose proof (MDL R_R0 32 eq_refl) as B. rewrite <- SSMALL in B. exact B. }
  assert (B1 : s R_R1 < 2^32).
  { pose proof (MDL R_R1 32 eq_refl) as B. rewrite <- SSMALL in B. exact B. }
  assert (CASES : a = 1 \/ a = 2 \/ a = 3) by lia.
  assert (V := VALID).
  destruct VALID as (DN & SN & SPL & SPH & NO & NOD & NOS).
  destruct CASES as [E|[E|E]]; subst a;
  assert (CF := memcpy_prefix_cf ((0-s R_R1) .& 3) AHI);
  assert (NF := memcpy_prefix_nf ((0-s R_R1) .& 3) AHI);
  rewrite ALIGN in CF, NF;
  do 9 arm7_step_na;
  try (destruct (4 <=? s R_R2) eqn:C; simpl in BC; try discriminate;
    apply N.leb_gt in C; lia);
  try (exfalso; rewrite ALIGN in BC; simpl in BC; discriminate);
  do 11 arm7_step_cond_rw CF NF;
  try rewrite <- E0 in *; try rewrite <- E1 in *; try rewrite <- E2 in *;
  try rewrite <- ESP in *; try rewrite <- ELR in *; try rewrite <- E4 in *;
  try rewrite <- E5 in *; try rewrite <- E6 in *; try rewrite <- E7 in *;
  try rewrite <- E8 in *; try rewrite <- E9 in *; try rewrite <- E10 in *;
  try rewrite <- E11 in *; try rewrite <- EM in *;
  rewrite <- SSMALL in *; psimpl;
  eapply memcpy_prefix_byte_block with (s := s) (k := 0) (bytes := (0-s R_R1) .& 3);
  [exact V|try rewrite N.add_0_r; lia|try rewrite N.add_0_r; lia|
   apply (memcpy_prologue_source (s V_MEM32) (s R_SP) (s R_R1) (s R_R2)
      (s R_LR) (s R_R4) (s R_R0) SPL SPH NOS)|apply memcpy_copied_zero|
   repeat split; try reflexivity; elimstore; psimpl; try reflexivity|
   repeat split; try reflexivity|psimpl; reflexivity|
   psimpl; try rewrite <- E0; f_equal; clear; lia|
   psimpl; try rewrite <- E1; f_equal; clear; lia|psimpl; clear - LARGE AHI; lia|
   cbn [memcpy_byte_block]; psimpl; reflexivity|
   repeat split; try reflexivity|repeat split; try reflexivity|
   repeat split; try reflexivity|repeat split; try reflexivity|
   repeat split; try reflexivity|repeat split; try reflexivity|].
Qed.
