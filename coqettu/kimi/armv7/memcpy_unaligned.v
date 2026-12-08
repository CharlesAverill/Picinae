From Stdlib Require Import NArith.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import memcpy_armv7 memcpy_family.
Import ARM7Notations.
Open Scope N.

Definition memcpy_unaligned_tail_address : addr := 0x5af3a.

Definition memcpy_unaligned_tail (cs s : store) : Prop :=
  exists k, k <= cs R_R2 /\ cs R_R2 - k < 4 /\
    s R_R0 = cs R_R0 ⊕ k /\ s R_R1 = cs R_R1 ⊕ k /\
    s R_R2 = cs R_R2 - k /\
    s R_R3 = getmem 32 LittleE 4 (s V_MEM32) (cs R_R1+k) /\
    memcpy_source (cs V_MEM32) (s V_MEM32) (cs R_R1) (cs R_R2) /\
    memcpy_copied (cs V_MEM32) (s V_MEM32) (cs R_R0) (cs R_R1) k /\
    memcpy_bulk_frame cs s.
