From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  memcpy_armv7 memcpy_family memcpy_aligned_proof.
Import ARM7Notations.
Open Scope N.

Lemma memcpy_bulk_frame_store cs s s' k len v :
  memcpy_valid cs ->
  k + len <= cs R_R2 ->
  memcpy_bulk_frame cs s ->
  s' R_SP = s R_SP ->
  s' V_MEM32 = setmem 32 LittleE len (s V_MEM32) (cs R_R0+k) v ->
  memcpy_bulk_frame cs s'.
Proof.
  intros (DN & SN & SPL & SPH & NO & NOD & NOS) KN FRAME SP MEM.
  unfold memcpy_bulk_frame, memcpy_outer_frame in *.
  destruct FRAME as ((SP0 & O0 & O4 & OLR) & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  assert (SAVED : memcpy_saved_raw (cs R_SP) (s V_MEM32)
    (cs R_R0) (cs R_R4) (cs R_LR) (cs R_R5) (cs R_R6) (cs R_R7)
    (cs R_R8) (cs R_R9) (cs R_R10) (cs R_R11)).
  { unfold memcpy_saved_raw. repeat split; assumption. }
  pose proof (memcpy_saved_store_raw (cs R_SP) (cs R_R0) (cs R_R2) k len v
    (s V_MEM32) (cs R_R0) (cs R_R4) (cs R_LR) (cs R_R5) (cs R_R6) (cs R_R7)
    (cs R_R8) (cs R_R9) (cs R_R10) (cs R_R11)
    SPL SPH NOD KN SAVED) as SAVEB.
  destruct SAVEB as (Q0 & Q4 & QLR & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
  rewrite MEM. unfold memcpy_outer_saved, memcpy_bulk_saved.
  repeat split; try assumption. rewrite SP. exact SP0.
Qed.

Lemma memcpy_copy_store cs s s' k len v :
  memcpy_valid cs ->
  k + len <= cs R_R2 ->
  memcpy_source_p cs s ->
  memcpy_copied_p cs s k ->
  v = getmem 32 LittleE len (s V_MEM32) (cs R_R1+k) ->
  s' V_MEM32 = setmem 32 LittleE len (s V_MEM32) (cs R_R0+k) v ->
  memcpy_source_p cs s' /\ memcpy_copied_p cs s' (k+len).
Proof.
  intros (DN & SN & SPL & SPH & NO & NOD & NOS) KN SRC COPY V MEM.
  subst v. unfold memcpy_source_p, memcpy_copied_p in *. rewrite MEM.
  exact (memcpy_copy_word (cs V_MEM32) (s V_MEM32)
    (cs R_R0) (cs R_R1) (cs R_R2) k len NO DN KN SRC COPY).
Qed.
