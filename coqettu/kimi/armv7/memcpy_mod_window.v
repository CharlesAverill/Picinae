From Stdlib Require Import NArith.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import memcpy_armv7 memcpy_family.
Import ARM7Notations.
Open Scope N.

Definition memcpy_aligned_mod_window (modulus : N) (cs s : store) : Prop :=
  exists k0 k, k0 <= k /\ k <= cs R_R2 /\ cs R_R2 - k0 < 32 /\
    cs R_R2 - k = (cs R_R2 - k0) mod modulus /\
    s R_R0 = cs R_R0 ⊕ k /\ s R_R1 = cs R_R1 ⊕ k /\
    s R_R2 = cs R_R2 - k0 /\
    memcpy_source (cs V_MEM32) (s V_MEM32) (cs R_R1) (cs R_R2) /\
    memcpy_copied (cs V_MEM32) (s V_MEM32) (cs R_R0) (cs R_R1) k /\
    memcpy_bulk_frame cs s.
