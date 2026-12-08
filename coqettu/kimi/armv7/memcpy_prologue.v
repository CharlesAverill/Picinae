From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  memcpy_family memcpy_small_proof memcpy_addr_math.
Import ARM7Notations.
Open Scope N.

Lemma memcpy_prologue_source m sp src n lr r4 r0 :
  40 <= sp -> sp < 2^32 ->
  ~ overlap 32 src n (sp⊖40) 40 ->
  memcpy_source m
    (setmem 32 LittleE 4
      (setmem 32 LittleE 4
        (setmem 32 LittleE 4 m (sp⊖4) lr)
        (sp⊖8) r4)
      (sp⊖12) r0) src n.
Proof.
  intros SPL SPH NOS. unfold memcpy_source, mem_region_unchanged. intros i HI.
  pose proof (memcpy_sp4 sp SPL SPH) as F4.
  pose proof (memcpy_sp8 sp SPL SPH) as F8.
  pose proof (memcpy_sp12 sp SPL SPH) as F12.
  repeat rewrite getmem_noverlap; try reflexivity;
  lazymatch goal with
  | |- ~ overlap 32 _ _ (sp⊖4) 4 =>
      rewrite F4; apply memcpy_small_stack_noverlap with (off := 36) (n := n);
      try assumption; lia
  | |- ~ overlap 32 _ _ (sp⊖8) 4 =>
      rewrite F8; apply memcpy_small_stack_noverlap with (off := 32) (n := n);
      try assumption; lia
  | |- ~ overlap 32 _ _ (sp⊖12) 4 =>
      rewrite F12; apply memcpy_small_stack_noverlap with (off := 28) (n := n);
      try assumption; lia
  end.
Qed.
