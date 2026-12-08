From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import
  memcpy_armv7 memcpy_family memcpy_proof.
Import ARM7Notations.
Open Scope N.
Open Scope bool.

Definition memcpy_count_bound cs k words := k + 4*words <= cs R_R2.
Definition memcpy_ptrs cs s k :=
  s R_R0 = cs R_R0 + k /\ s R_R1 = cs R_R1 + k.
Definition memcpy_count cs s k := s R_R2 = cs R_R2 - k - 32.
Definition memcpy_source_p cs s :=
  memcpy_source (cs V_MEM32) (s V_MEM32) (cs R_R1) (cs R_R2).
Definition memcpy_copied_p cs s k :=
  memcpy_copied (cs V_MEM32) (s V_MEM32) (cs R_R0) (cs R_R1) k.

Lemma memcpy_bulk_frame_block cs s s' k words :
  memcpy_valid cs ->
  k + 4*words <= cs R_R2 ->
  memcpy_bulk_frame cs s ->
  s' R_SP = s R_SP ->
  s' V_MEM32 = memcpy_word_block (s V_MEM32)
    (cs R_R0+k) (cs R_R1+k) words ->
  memcpy_bulk_frame cs s'.
Proof.
  intros (DN & SN & SPL & SPH & NO & NOD & NOS) KN FRAME SP MEM.
  unfold memcpy_bulk_frame, memcpy_outer_frame in *.
  destruct FRAME as ((SP0 & O0 & O4 & OLR) & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  assert (SAVED : memcpy_saved_raw (cs R_SP) (s V_MEM32)
    (cs R_R0) (cs R_R4) (cs R_LR) (cs R_R5) (cs R_R6) (cs R_R7)
    (cs R_R8) (cs R_R9) (cs R_R10) (cs R_R11)).
  { unfold memcpy_saved_raw. repeat split; assumption. }
  pose proof (memcpy_word_block_saved_raw (cs R_SP) (s V_MEM32)
    (cs R_R0) (cs R_R1) (cs R_R2) k words
    (cs R_R0) (cs R_R4) (cs R_LR) (cs R_R5) (cs R_R6) (cs R_R7)
    (cs R_R8) (cs R_R9) (cs R_R10) (cs R_R11)
    SPL SPH NOD KN SAVED) as SAVEB.
  destruct SAVEB as (Q0 & Q4 & QLR & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
  rewrite MEM. unfold memcpy_outer_saved, memcpy_bulk_saved.
  repeat split; try assumption. rewrite SP. exact SP0.
Qed.

Lemma memcpy_aligned_loop_next cs s t :
  models arm7typctx cs ->
  memcpy_valid cs ->
  memcpy_aligned_loop cs s ->
  nextinv memcpy_armv7 (memcpy_invs cs) memcpy_exit false
    ((Addr memcpy_aligned_loop_address, s) :: t).
Proof.
  intros MDL VALID PRE.
  unfold memcpy_aligned_loop, memcpy_bulk_frame, memcpy_outer_frame,
    memcpy_outer_saved, memcpy_bulk_saved in PRE.
  destruct PRE as (k & KN & R0 & R1 & R2 & SRC & COPY &
    (SP & O0 & O4 & OLR) & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  assert (V := VALID).
  assert (PTR : memcpy_ptrs cs s k).
  { destruct VALID as (DN & SN & SPL & SPH & NO & NOD & NOS).
    unfold memcpy_ptrs. split; [rewrite R0|rewrite R1]; psimpl;
      rewrite N.mod_small by lia; reflexivity. }
  assert (COUNT : memcpy_count cs s k) by exact R2.
  assert (SRCP : memcpy_source_p cs s) by exact SRC.
  assert (COPYP : memcpy_copied_p cs s k) by exact COPY.
  assert (FRAME : memcpy_bulk_frame cs s).
  { unfold memcpy_bulk_frame, memcpy_outer_frame,
      memcpy_outer_saved, memcpy_bulk_saved. repeat split; assumption. }
  assert (BOUND : memcpy_count_bound cs k 8).
  { unfold memcpy_count_bound. replace (4*8) with 32 by reflexivity. exact KN. }
  destruct VALID as (DN & SN & SPL & SPH & NO & NOD & NOS).
  do 4 arm7_step.
  all: elimstore; psimpl.
  - lazymatch goal with
    | [ SRC : memcpy_source ?m0 ?m ?src ?n,
        COPY : memcpy_copied ?m0 ?m ?dst ?src ?kk,
        DN : ?dst + ?n <= 2^32,
        NO : ~ overlap 32 ?dst ?n ?src ?n,
        SPL : 40 <= ?sp, SPH : ?sp < 2^32,
        NOD : ~ overlap 32 ?dst ?n (?sp ⊖ 40) 40 |- _ ] =>
        destruct (32 <=? n-kk-32) eqn:COND; simpl in BC; try discriminate;
        apply N.leb_le in COND;
        assert (KNB : kk + 4*8 <= n) by lia;
        pose proof (memcpy_word_block_correct m0 m dst src n kk 8 NO DN KNB SRC COPY)
          as [SRCB COPYB];
        exists (kk+32);
        replace (4+dst+kk) with (4+(dst+kk)) by lia;
        replace (4+src+kk) with (4+(src+kk)) by lia;
        replace (8+dst+kk) with (8+(dst+kk)) by lia;
        replace (8+src+kk) with (8+(src+kk)) by lia;
        replace (12+dst+kk) with (12+(dst+kk)) by lia;
        replace (12+src+kk) with (12+(src+kk)) by lia;
        replace (16+dst+kk) with (16+(dst+kk)) by lia;
        replace (16+src+kk) with (16+(src+kk)) by lia;
        replace (20+dst+kk) with (20+(dst+kk)) by lia;
        replace (20+src+kk) with (20+(src+kk)) by lia;
        replace (24+dst+kk) with (24+(dst+kk)) by lia;
        replace (24+src+kk) with (24+(src+kk)) by lia;
        replace (28+dst+kk) with (28+(dst+kk)) by lia;
        replace (28+src+kk) with (28+(src+kk)) by lia;
        rewrite <- (memcpy_word_block_8 m (dst+kk) (src+kk));
        split; [lia|];
        split; [psimpl; f_equal; lia|];
        split; [psimpl; f_equal; lia|];
        split; [psimpl; lia|];
        split; [exact SRCB|];
        split; [replace (kk+32) with (kk+4*8) by reflexivity; exact COPYB|];
        destruct PTR as [P0 P1]; rewrite R0 in P0; rewrite R1 in P1;
        psimpl in P0; psimpl in P1; rewrite !N.mod_small in P0, P1 by lia;
        eapply memcpy_bulk_frame_block with (s := s) (k := kk) (words := 8);
          [exact V|exact BOUND|exact FRAME|psimpl; reflexivity|
           psimpl; rewrite P0, P1; reflexivity]
    end.
  - do 1 arm7_step. elimstore. psimpl.
    lazymatch goal with
    | [ SRC : memcpy_source ?m0 ?m ?src ?n,
        COPY : memcpy_copied ?m0 ?m ?dst ?src ?kk,
        DN : ?dst + ?n <= 2^32,
        NO : ~ overlap 32 ?dst ?n ?src ?n |- _ ] =>
        destruct (32 <=? n-kk-32) eqn:COND; simpl in BC; try discriminate;
        apply N.leb_gt in COND;
        assert (KNB : kk + 4*8 <= n) by lia;
        pose proof (memcpy_word_block_correct m0 m dst src n kk 8 NO DN KNB SRC COPY)
          as [SRCB COPYB];
        exists (kk+32);
        destruct PTR as [P0 P1]; rewrite R0 in P0; rewrite R1 in P1;
        psimpl in P0; psimpl in P1; rewrite !N.mod_small in P0, P1 by lia;
        unfold memcpy_count in COUNT; rewrite R2 in COUNT;
        assert (NE : cs R_R2 = n) by (unfold memcpy_count_bound in BOUND; lia);
        assert (E0 : dst = cs R_R0) by lia;
        assert (E1 : src = cs R_R1) by lia;
        try rewrite <- E0; try rewrite <- E1; try rewrite NE;
        replace (4+dst+kk) with (4+(dst+kk)) by lia;
        replace (4+src+kk) with (4+(src+kk)) by lia;
        replace (8+dst+kk) with (8+(dst+kk)) by lia;
        replace (8+src+kk) with (8+(src+kk)) by lia;
        replace (12+dst+kk) with (12+(dst+kk)) by lia;
        replace (12+src+kk) with (12+(src+kk)) by lia;
        replace (16+dst+kk) with (16+(dst+kk)) by lia;
        replace (16+src+kk) with (16+(src+kk)) by lia;
        replace (20+dst+kk) with (20+(dst+kk)) by lia;
        replace (20+src+kk) with (20+(src+kk)) by lia;
        replace (24+dst+kk) with (24+(dst+kk)) by lia;
        replace (24+src+kk) with (24+(src+kk)) by lia;
        replace (28+dst+kk) with (28+(dst+kk)) by lia;
        replace (28+src+kk) with (28+(src+kk)) by lia;
        rewrite <- (memcpy_word_block_8 m (dst+kk) (src+kk));
        pose proof V as V0; unfold memcpy_valid in V0;
        destruct V0 as (DN0 & SN0 & SPL0 & SPH0 & NO0 & NOD0 & NOS0);
        pose proof (memcpy_word_block_correct (cs V_MEM32) (s V_MEM32)
          (cs R_R0) (cs R_R1) (cs R_R2) kk 8 NO0 DN0 BOUND SRCP COPYP)
          as [SRCB0 COPYB0];
        rewrite <- E0, <- E1, NE in SRCB0; rewrite <- E0, <- E1 in COPYB0;
        split; [exact KN|];
        split; [psimpl; lia|];
        split; [psimpl; f_equal; lia|];
        split; [psimpl; f_equal; lia|];
        split; [psimpl; lia|];
        split; [exact SRCB0|];
        split; [replace (kk+32) with (kk+4*8) by reflexivity; exact COPYB0|];
        rewrite E0, E1;
        eapply memcpy_bulk_frame_block with (s := s) (k := kk) (words := 8);
          [exact V|exact BOUND|exact FRAME|psimpl; reflexivity|psimpl; reflexivity]
    end.
Qed.
