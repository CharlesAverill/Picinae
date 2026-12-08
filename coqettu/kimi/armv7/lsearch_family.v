From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import armv7_search lsearch_armv7 memcpy_family.
Import ARM7Notations.
Open Scope N.

Definition lsearch_entry : addr := 0x56cc8.
Definition lsearch_loop_entry : addr := 0x56ce6.
Definition lsearch_comparator_return : addr := 0x56cf0.
Definition lsearch_found_return : addr := 0x56cf6.
Definition lsearch_memcpy_entry : addr := 0x5aca6.

Definition lsearch_pushmem (s0 : store) : memory :=
  setmem 32 LittleE 4
    (setmem 32 LittleE 4
      (setmem 32 LittleE 4
        (setmem 32 LittleE 4
          (setmem 32 LittleE 4
            (setmem 32 LittleE 4
              (setmem 32 LittleE 4
                (setmem 32 LittleE 4
                  (setmem 32 LittleE 4
                    (setmem 32 LittleE 4 (s0 V_MEM32) ((s0 R_SP) ⊖ 4) (s0 R_LR))
                    ((s0 R_SP) ⊖ 8) (s0 R_R11))
                  ((s0 R_SP) ⊖ 12) (s0 R_R10))
                ((s0 R_SP) ⊖ 16) (s0 R_R9))
              ((s0 R_SP) ⊖ 20) (s0 R_R8))
            ((s0 R_SP) ⊖ 24) (s0 R_R7))
          ((s0 R_SP) ⊖ 28) (s0 R_R6))
        ((s0 R_SP) ⊖ 32) (s0 R_R5))
      ((s0 R_SP) ⊖ 36) (s0 R_R4))
    ((s0 R_SP) ⊖ 40) (s0 R_R3).

Definition lsearch_frame (s0 s : store) : Prop :=
  s V_MEM32 = lsearch_pushmem s0 /\ s R_SP = (s0 R_SP) ⊖ 40.

Definition lsearch_nmemb (s0 : store) : N := (lsearch_pushmem s0) Ⓓ[s0 R_R2].
Definition lsearch_comparator (s0 : store) : N := (s0 V_MEM32) Ⓓ[s0 R_SP].
Definition lsearch_comparator_entry (s0 : store) : addr :=
  (lsearch_comparator s0) .& 0xfffffffe.

Definition lsearch_loop (same : N -> N -> Prop) (s0 s : store) : Prop :=
  exists i, i <= lsearch_nmemb s0 /\
    s R_R4 = i /\
    s R_R5 = search_element (s0 R_R1) (s0 R_R3) i /\
    s R_R6 = s0 R_R3 /\ s R_R7 = s0 R_R0 /\
    s R_R8 = lsearch_nmemb s0 /\ s R_R9 = lsearch_comparator s0 /\
    s R_R10 = s0 R_R2 /\ s R_R11 = s0 R_R1 /\
    search_prefix same (s0 R_R0) (s0 R_R1) (s0 R_R3) i /\
    lsearch_nmemb s0 < 2^32 /\ lsearch_frame s0 s.

Definition lsearch_comparator_post (same : N -> N -> Prop) (cs s : store) : Prop :=
  (s R_R0 = 0 <-> same (cs R_R0) (cs R_R1)) /\
  s V_MEM32 = cs V_MEM32 /\ s R_SP = cs R_SP /\
  s R_R4 = cs R_R4 /\ s R_R5 = cs R_R5 /\ s R_R6 = cs R_R6 /\
  s R_R7 = cs R_R7 /\ s R_R8 = cs R_R8 /\ s R_R9 = cs R_R9 /\
  s R_R10 = cs R_R10 /\ s R_R11 = cs R_R11.

Definition lsearch_found_post (same : N -> N -> Prop) (s0 s : store) : Prop :=
  exists i, i < lsearch_nmemb s0 /\
    search_prefix same (s0 R_R0) (s0 R_R1) (s0 R_R3) i /\
    same (s0 R_R0) (search_element (s0 R_R1) (s0 R_R3) i) /\
    s R_R0 = search_element (s0 R_R1) (s0 R_R3) i /\
    lsearch_frame s0 s.

Definition lsearch_countmem (s0 : store) : memory :=
  setmem 32 LittleE 4 (lsearch_pushmem s0) (s0 R_R2)
    ((lsearch_nmemb s0 + 1) mod 2^32).

Definition lsearch_insert_tail (same : N -> N -> Prop) (s0 s : store) : Prop :=
  search_prefix same (s0 R_R0) (s0 R_R1) (s0 R_R3) (lsearch_nmemb s0) /\
  lsearch_nmemb s0 < 2^32 /\
  s R_R0 = search_element (s0 R_R1) (s0 R_R3) (lsearch_nmemb s0) /\
  s R_R1 = s0 R_R0 /\ s R_R2 = s0 R_R3 /\
  s R_R3 = (lsearch_countmem s0) Ⓓ[(s0 R_SP) ⊖ 40] /\
  s R_R4 = (lsearch_countmem s0) Ⓓ[(s0 R_SP) ⊖ 36] /\
  s R_R5 = (lsearch_countmem s0) Ⓓ[(s0 R_SP) ⊖ 32] /\
  s R_R6 = (lsearch_countmem s0) Ⓓ[(s0 R_SP) ⊖ 28] /\
  s R_R7 = (lsearch_countmem s0) Ⓓ[(s0 R_SP) ⊖ 24] /\
  s R_R8 = (lsearch_countmem s0) Ⓓ[(s0 R_SP) ⊖ 20] /\
  s R_R9 = (lsearch_countmem s0) Ⓓ[(s0 R_SP) ⊖ 16] /\
  s R_R10 = (lsearch_countmem s0) Ⓓ[(s0 R_SP) ⊖ 12] /\
  s R_R11 = (lsearch_countmem s0) Ⓓ[(s0 R_SP) ⊖ 8] /\
  s R_LR = (lsearch_countmem s0) Ⓓ[(s0 R_SP) ⊖ 4] /\
  s V_MEM32 = lsearch_countmem s0 /\ s R_SP = s0 R_SP.


Definition lsearch_memcpy_post (same : N -> N -> Prop) (s0 s : store) : Prop :=
  exists cs, lsearch_insert_tail same s0 cs /\ memcpy_post cs s.

Definition lsearch_family (cmp : addr) (same : N -> N -> Prop)
    (cs ps : store) : invariant_set :=
  fun T Inv Post NoInv s a =>
  if a =? lsearch_entry then Inv 1 (s = ps)
  else if a =? lsearch_loop_entry then Inv 1 (lsearch_loop same ps s)
  else if a =? lsearch_found_return then Post 1 (lsearch_found_post same ps s)
  else if a =? lsearch_comparator_return then Post 0 (lsearch_comparator_post same cs s)
  else if a =? memcpy_entry then Inv 1 (lsearch_insert_tail same ps s)
  else if a =? memcpy_return then Post 1 (lsearch_memcpy_post same ps s)
  else if a =? cmp then Inv 0 (s = cs)
  else NoInv.
