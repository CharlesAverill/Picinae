From Stdlib Require Import NArith.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import memcpy_armv7 memcpy_family.
Import ARM7Notations.
Open Scope N.

Definition memcpy_aligned_done_window (cs s : store) : Prop :=
  exists k0 kp kc, k0 <= kp /\ kp <= kc /\ kc <= cs R_R2 /\
    cs R_R2 - k0 < 32 /\ cs R_R2 - kc = (cs R_R2 - k0) mod 1 /\
    s R_R0 = cs R_R0 ⊕ kp /\ s R_R1 = cs R_R1 ⊕ kp /\
    s R_R2 = cs R_R2 - k0 /\
    memcpy_source (cs V_MEM32) (s V_MEM32) (cs R_R1) (cs R_R2) /\
    memcpy_copied (cs V_MEM32) (s V_MEM32) (cs R_R0) (cs R_R1) kc /\
    memcpy_bulk_frame cs s.
