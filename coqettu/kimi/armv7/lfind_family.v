From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import armv7_search lfind_armv7.
Import ARM7Notations.
Open Scope N.

Definition lfind_entry : addr := 0x56d10.
Definition lfind_return : addr := 0x56d3c.

Definition lfind_pushmem (s0 : store) : memory :=
  setmem 32 LittleE 4
    (setmem 32 LittleE 4
      (setmem 32 LittleE 4
        (setmem 32 LittleE 4
          (setmem 32 LittleE 4
            (setmem 32 LittleE 4
              (setmem 32 LittleE 4
                (setmem 32 LittleE 4 (s0 V_MEM32) ((s0 R_SP) ⊖ 4) (s0 R_LR))
                ((s0 R_SP) ⊖ 8) (s0 R_R10))
              ((s0 R_SP) ⊖ 12) (s0 R_R9))
            ((s0 R_SP) ⊖ 16) (s0 R_R8))
          ((s0 R_SP) ⊖ 20) (s0 R_R7))
        ((s0 R_SP) ⊖ 24) (s0 R_R6))
      ((s0 R_SP) ⊖ 28) (s0 R_R5))
    ((s0 R_SP) ⊖ 32) (s0 R_R4).

Definition lfind_frame (s0 s : store) : Prop :=
  s V_MEM32 = lfind_pushmem s0 /\ s R_SP = (s0 R_SP) ⊖ 32.

Definition lfind_nmemb (s0 : store) : N := (lfind_pushmem s0) Ⓓ[s0 R_R2].
Definition lfind_comparator (s0 : store) : N := (s0 V_MEM32) Ⓓ[s0 R_SP].
Definition lfind_comparator_entry (s0 : store) : addr :=
  (lfind_comparator s0) .& 0xfffffffe.

Definition lfind_loop (same : N -> N -> Prop) (s0 s : store) : Prop :=
  exists i, i <= lfind_nmemb s0 /\
    s R_R5 = i /\
    s R_R4 = search_element (s0 R_R1) (s0 R_R3) i /\
    s R_R8 = s0 R_R0 /\ s R_R9 = s0 R_R3 /\
    s R_R10 = lfind_nmemb s0 /\ s R_R7 = lfind_comparator s0 /\
    search_prefix same (s0 R_R0) (s0 R_R1) (s0 R_R3) i /\
    lfind_nmemb s0 < 2^32 /\ lfind_frame s0 s.

Definition lfind_post (same : N -> N -> Prop) (s0 s : store) : Prop :=
  exists i, i <= lfind_nmemb s0 /\
    search_prefix same (s0 R_R0) (s0 R_R1) (s0 R_R3) i /\
    ((i = lfind_nmemb s0 /\ s R_R0 = 0) \/
     (i < lfind_nmemb s0 /\
      s R_R0 = search_element (s0 R_R1) (s0 R_R3) i /\
      same (s0 R_R0) (search_element (s0 R_R1) (s0 R_R3) i))) /\
    lfind_frame s0 s.

Definition lfind_comparator_post (same : N -> N -> Prop) (cs s : store) : Prop :=
  (s R_R0 = 0 <-> same (cs R_R0) (cs R_R1)) /\
  s V_MEM32 = cs V_MEM32 /\ s R_SP = cs R_SP /\
  s R_R4 = cs R_R4 /\ s R_R5 = cs R_R5 /\ s R_R6 = cs R_R6 /\
  s R_R7 = cs R_R7 /\ s R_R8 = cs R_R8 /\ s R_R9 = cs R_R9 /\
  s R_R10 = cs R_R10.

Definition lfind_family (cmp : addr) (same : N -> N -> Prop)
    (cs ps : store) : invariant_set :=
  fun T Inv Post NoInv s a =>
  if a =? 0x56d10 then Inv 1 (s = ps)
  else if a =? 0x56d22 then Inv 1 (lfind_loop same ps s)
  else if a =? 0x56d3c then Post 1 (lfind_post same ps s)
  else if a =? 0x56d2c then Post 0 (lfind_comparator_post same cs s)
  else if a =? cmp then Inv 0 (s = cs)
  else NoInv.

