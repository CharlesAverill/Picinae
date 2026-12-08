From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  memcpy_armv7 memcpy_family memcpy_proof memcpy_addr_math.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Ltac arm7_na_simplify XS :=
  step_stmt XS; simpl_memaccs XS; destruct_memaccs XS;
  try generalize_trace.

Ltac arm7_step_na :=
  let c2 := fresh "c2" in let s2 := fresh "s2" in
  let x2 := fresh "x2" in let XS2 := fresh "XS2" in
  eapply NIStep; [reflexivity|reflexivity|];
  intros c2 s2 x2 XS2; arm7_na_simplify XS2;
  repeat lazymatch type of XS2 with
  | reset_temps _ s2 = _ /\ x2 = _ =>
      try clear c2; destruct XS2 as [XS2 ?]; subst x2;
      try (let rt := fresh in set (rt := reset_temps _ _) at 1;
        psimpl_hyp rt; subst rt; rewrite XS2; clear XS2; try clear s2)
  | exec_stmt _ _ (if ?c then _ else _) _ _ _ =>
      let BC := fresh "BC" in destruct c eqn:BC; arm7_na_simplify XS2
  | exec_stmt _ _ (Seq (if ?c then _ else _) _) _ _ _ =>
      let BC := fresh "BC" in destruct c eqn:BC; arm7_na_simplify XS2
  | _ => arm7_na_simplify XS2
  end;
  try rewrite exitof_none; try rewrite exitof_some;
  try lazymatch goal with |- context [Addr (?a+?sz)] => simpl (a+sz) end;
  try ISA_invhere.

Lemma memcpy_small_stack_noverlap sp src n i off :
  40 <= sp -> sp < 2^32 -> i < n -> off+4 <= 40 ->
  ~ overlap 32 src n (sp ⊖ 40) 40 ->
  ~ overlap 32 (src+i) 1 (sp⊖40+off) 4.
Proof.
  intros SPL SPH HI OFF NO. apply noverlap_symmetry.
  eapply noverlap_index_index with
    (a1 := sp⊖40) (len1 := 40) (a2 := src) (len2 := n)
    (index1 := off) (size1 := 4) (index2 := i) (size2 := 1);
  [apply noverlap_symmetry; exact NO|lia|lia].
Qed.

Lemma memcpy_small_entry_next cs s t :
  models arm7typctx cs ->
  memcpy_valid cs ->
  s = cs ->
  cs R_R2 < 4 ->
  nextinv memcpy_armv7 (memcpy_invs cs) memcpy_exit false
    ((Addr memcpy_entry, s) :: t).
Proof.
  intros MDL VALID SSMALL SMALL.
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
  do 4 arm7_step_na.
  all: repeat match goal with [H : negb _ = _ |- _] => psimpl in H end.
  - destruct (4 <=? s R_R2) eqn:C; simpl in BC; try discriminate.
    apply N.leb_le in C. rewrite <- SSMALL in SMALL. lia.
  - try rewrite <- E0 in *; try rewrite <- E1 in *; try rewrite <- E2 in *;
    try rewrite <- ESP in *; try rewrite <- ELR in *; try rewrite <- E4 in *;
    try rewrite <- E5 in *; try rewrite <- E6 in *; try rewrite <- E7 in *;
    try rewrite <- E8 in *; try rewrite <- E9 in *; try rewrite <- E10 in *;
    try rewrite <- E11 in *; try rewrite <- EM in *.
    rewrite <- SSMALL in *. psimpl.
    unfold memcpy_tail, memcpy_outer_frame, memcpy_outer_saved.
    exists 0. split; [lia|]. split; [rewrite N.sub_0_r; exact SMALL|].
    split; [rewrite N.add_0_r, N.mod_small by exact B0; reflexivity|].
    split; [rewrite N.add_0_r, N.mod_small by exact B1; reflexivity|].
    split; [psimpl; reflexivity|].
    split; [unfold memcpy_source, mem_region_unchanged; intros i HI;
      pose proof (memcpy_sp4 (s R_SP) SPL SPH) as F4;
      pose proof (memcpy_sp8 (s R_SP) SPL SPH) as F8;
      pose proof (memcpy_sp12 (s R_SP) SPL SPH) as F12;
      repeat rewrite getmem_noverlap; try reflexivity;
      lazymatch goal with
      | |- ~ overlap 32 _ _ (s R_SP⊖4) 4 =>
          rewrite F4; apply memcpy_small_stack_noverlap with (off := 36) (n := s R_R2);
          try assumption; lia
      | |- ~ overlap 32 _ _ (s R_SP⊖8) 4 =>
          rewrite F8; apply memcpy_small_stack_noverlap with (off := 32) (n := s R_R2);
          try assumption; lia
      | |- ~ overlap 32 _ _ (s R_SP⊖12) 4 =>
          rewrite F12; apply memcpy_small_stack_noverlap with (off := 28) (n := s R_R2);
          try assumption; lia
      end|].
    split; [apply memcpy_copied_zero|].
    repeat split; try reflexivity; elimstore; psimpl; try reflexivity.
Qed.
