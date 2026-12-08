From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  memcpy_armv7 memcpy_family memcpy_blocks.
Import ARM7Notations.
Open Scope N.

Definition memcpy_prefix_address : addr := 0x5ace2.

Definition memcpy_prefix (cs s : store) : Prop :=
  exists k, k <= cs R_R2 /\ k < 4 /\
    s R_R0 = cs R_R0 ⊕ k /\ s R_R1 = cs R_R1 ⊕ k /\
    s R_R2 = cs R_R2 - k /\
    memcpy_source (cs V_MEM32) (s V_MEM32) (cs R_R1) (cs R_R2) /\
    memcpy_copied (cs V_MEM32) (s V_MEM32) (cs R_R0) (cs R_R1) k /\
    memcpy_outer_frame cs s /\
    s R_R5 = cs R_R5 /\ s R_R6 = cs R_R6 /\ s R_R7 = cs R_R7 /\
    s R_R8 = cs R_R8 /\ s R_R9 = cs R_R9 /\
    s R_R10 = cs R_R10 /\ s R_R11 = cs R_R11.

Lemma memcpy_prefix_byte_block cs s s' k bytes :
  memcpy_valid cs ->
  k + bytes <= cs R_R2 ->
  k + bytes < 4 ->
  memcpy_source (cs V_MEM32) (s V_MEM32) (cs R_R1) (cs R_R2) ->
  memcpy_copied (cs V_MEM32) (s V_MEM32) (cs R_R0) (cs R_R1) k ->
  memcpy_outer_frame cs s ->
  s R_R5 = cs R_R5 -> s R_R6 = cs R_R6 -> s R_R7 = cs R_R7 ->
  s R_R8 = cs R_R8 -> s R_R9 = cs R_R9 ->
  s R_R10 = cs R_R10 -> s R_R11 = cs R_R11 ->
  s' R_SP = s R_SP ->
  s' R_R0 = cs R_R0 ⊕ (k+bytes) ->
  s' R_R1 = cs R_R1 ⊕ (k+bytes) ->
  s' R_R2 = cs R_R2 - (k+bytes) ->
  s' V_MEM32 = memcpy_byte_block (s V_MEM32)
    (cs R_R0+k) (cs R_R1+k) bytes ->
  s' R_R5 = cs R_R5 -> s' R_R6 = cs R_R6 -> s' R_R7 = cs R_R7 ->
  s' R_R8 = cs R_R8 -> s' R_R9 = cs R_R9 ->
  s' R_R10 = cs R_R10 -> s' R_R11 = cs R_R11 ->
  memcpy_prefix cs s'.
Proof.
  intros V KN SMALL SRC COPY FRAME R5 R6 R7 R8 R9 R10 R11
    SP R0 R1 R2 MEM Q5 Q6 Q7 Q8 Q9 Q10 Q11.
  destruct V as (DN & SN & SPL & SPH & NO & NOD & NOS).
  pose proof (memcpy_byte_block_correct (cs V_MEM32) (s V_MEM32)
    (cs R_R0) (cs R_R1) (cs R_R2) k bytes NO DN KN SRC COPY)
    as [SRCB COPYB].
  unfold memcpy_prefix. exists (k+bytes).
  split; [lia|]. split; [exact SMALL|].
  split; [exact R0|]. split; [exact R1|]. split; [exact R2|].
  rewrite MEM. split; [exact SRCB|]. split; [exact COPYB|].
  unfold memcpy_outer_frame, memcpy_outer_saved in *.
  destruct FRAME as [SP0 [O0 [O4 OLR]]].
  assert (SAVED : memcpy_saved_raw (cs R_SP) (s V_MEM32)
    (cs R_R0) (cs R_R4) (cs R_LR)
    (s V_MEM32 Ⓓ[cs R_SP⊖40]) (s V_MEM32 Ⓓ[cs R_SP⊖40+4])
    (s V_MEM32 Ⓓ[cs R_SP⊖40+8]) (s V_MEM32 Ⓓ[cs R_SP⊖40+12])
    (s V_MEM32 Ⓓ[cs R_SP⊖40+16]) (s V_MEM32 Ⓓ[cs R_SP⊖40+20])
    (s V_MEM32 Ⓓ[cs R_SP⊖40+24])).
  { unfold memcpy_saved_raw, memcpy_bulk_saved. repeat split; try assumption;
    try reflexivity. }
  pose proof (memcpy_byte_block_saved_raw (cs R_SP) (s V_MEM32)
    (cs R_R0) (cs R_R1) (cs R_R2) k bytes
    (cs R_R0) (cs R_R4) (cs R_LR)
    (s V_MEM32 Ⓓ[cs R_SP⊖40]) (s V_MEM32 Ⓓ[cs R_SP⊖40+4])
    (s V_MEM32 Ⓓ[cs R_SP⊖40+8]) (s V_MEM32 Ⓓ[cs R_SP⊖40+12])
    (s V_MEM32 Ⓓ[cs R_SP⊖40+16]) (s V_MEM32 Ⓓ[cs R_SP⊖40+20])
    (s V_MEM32 Ⓓ[cs R_SP⊖40+24])
    SPL SPH NOD KN SAVED) as SAVEB.
  destruct SAVEB as (Q0 & Q4 & QLR & _).
  repeat split; try assumption; try (rewrite SP; exact SP0).
  all: try rewrite MEM; try assumption.
Qed.
