From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import memcpy_armv7.
Import ARM7Notations.
Open Scope N.

Definition memcpy_entry : addr := 0x5aca6.
Definition memcpy_return : addr := 0x5af7e.
Definition memcpy_aligned_loop_address : addr := 0x5ad30.
Definition memcpy_aligned_remainder_address : addr := 0x5ad40.
Definition memcpy_aligned_stage16_address : addr := 0x5ad5e.
Definition memcpy_aligned_stage2_address : addr := 0x5ad7a.
Definition memcpy_aligned_done_address : addr := 0x5ad84.
Definition memcpy_aligned_return : addr := 0x5ad8c.

Definition memcpy_post (cs s : store) : Prop :=
  (forall i, i < cs R_R2 ->
    (s V_MEM32) Ⓑ[(cs R_R0) + i] = (cs V_MEM32) Ⓑ[(cs R_R1) + i]) /\
  s R_R0 = cs R_R0 /\ s R_SP = cs R_SP /\ s R_LR = cs R_LR /\
  s R_R4 = cs R_R4 /\ s R_R5 = cs R_R5 /\ s R_R6 = cs R_R6 /\
  s R_R7 = cs R_R7 /\ s R_R8 = cs R_R8 /\ s R_R9 = cs R_R9 /\
  s R_R10 = cs R_R10 /\ s R_R11 = cs R_R11.

Definition memcpy_source (m0 m : memory) (src n : N) : Prop :=
  mem_region_unchanged 32 LittleE m m0 src n.

Definition memcpy_copied (m0 m : memory) (dst src k : N) : Prop :=
  forall i, i < k -> m Ⓑ[dst+i] = m0 Ⓑ[src+i].

Lemma memcpy_copied_zero m0 m dst src : memcpy_copied m0 m dst src 0.
Proof. intros i HI. lia. Qed.

Lemma memcpy_copy_word m0 m dst src n k len :
  ~ overlap 32 dst n src n ->
  dst + n <= 2^32 ->
  k + len <= n ->
  memcpy_source m0 m src n ->
  memcpy_copied m0 m dst src k ->
  memcpy_source m0 (setmem 32 LittleE len m (dst+k)
    (getmem 32 LittleE len m (src+k))) src n /\
  memcpy_copied m0 (setmem 32 LittleE len m (dst+k)
    (getmem 32 LittleE len m (src+k))) dst src (k+len).
Proof.
  intros NO DN KN SRC COPY.
  assert (BASE : getmem 32 LittleE len
    (setmem 32 LittleE len m (dst+k)
      (getmem 32 LittleE len m (src+k))) (dst+k) =
    getmem 32 LittleE len m0 (src+k)).
  { rewrite getmem_setmem by lia.
    rewrite N.mod_small by apply getmem_bound.
    apply getmem_index_unchanged with (len := n); assumption. }
  split.
  - intros i HI.
    rewrite getmem_noverlap.
    + apply SRC, HI.
    + apply noverlap_symmetry.
      eapply noverlap_index_index with (index1 := k) (index2 := i); eauto; lia.
  - intros i HI. destruct (N.lt_ge_cases i k) as [OLD|NEW].
    + rewrite getmem_noverlap.
      * apply COPY, OLD.
      * intros (j & l & HJ & HL & EQ).
        rewrite !N.mod_small in EQ; lia.
    + replace (dst+i) with ((dst+k)+(i-k)) by lia.
      replace (src+i) with ((src+k)+(i-k)) by lia.
      apply getmem_inner with (len := len); [exact BASE|lia].
Qed.

Definition memcpy_word_block (m : memory) (dst src words : N) : memory :=
  N.recursion m (fun p rec =>
    setmem 32 LittleE 4 rec (dst+4*p) (getmem 32 LittleE 4 m (src+4*p))) words.

Lemma memcpy_word_block_succ m dst src words :
  memcpy_word_block m dst src (N.succ words) =
  setmem 32 LittleE 4 (memcpy_word_block m dst src words) (dst+4*words)
    (getmem 32 LittleE 4 m (src+4*words)).
Proof.
  unfold memcpy_word_block at 1.
  rewrite (N.recursion_succ (@eq memory)).
  reflexivity.
  reflexivity.
  intros x y H1 f g H2. rewrite H1, H2. reflexivity.
Qed.

Lemma memcpy_word_block_8 m dst src :
  memcpy_word_block m dst src 8 =
  setmem 32 LittleE 4
    (setmem 32 LittleE 4
      (setmem 32 LittleE 4
        (setmem 32 LittleE 4
          (setmem 32 LittleE 4
            (setmem 32 LittleE 4
              (setmem 32 LittleE 4
                (setmem 32 LittleE 4 m dst (m Ⓓ[src]))
                (4+dst) (m Ⓓ[4+src]))
              (8+dst) (m Ⓓ[8+src]))
            (12+dst) (m Ⓓ[12+src]))
          (16+dst) (m Ⓓ[16+src]))
        (20+dst) (m Ⓓ[20+src]))
      (24+dst) (m Ⓓ[24+src]))
    (28+dst) (m Ⓓ[28+src]).
Proof.
  unfold memcpy_word_block. cbn. psimpl. reflexivity.
Qed.

Lemma memcpy_word_block_6 m dst src :
  memcpy_word_block m dst src 6 =
  setmem 32 LittleE 4
    (setmem 32 LittleE 4
      (setmem 32 LittleE 4
        (setmem 32 LittleE 4
          (setmem 32 LittleE 4
            (setmem 32 LittleE 4 m dst (m Ⓓ[src]))
            (4+dst) (m Ⓓ[4+src]))
          (8+dst) (m Ⓓ[8+src]))
        (12+dst) (m Ⓓ[12+src]))
      (16+dst) (m Ⓓ[16+src]))
    (20+dst) (m Ⓓ[20+src]).
Proof. unfold memcpy_word_block. cbn. psimpl. reflexivity. Qed.

Lemma memcpy_word_block_4 m dst src :
  memcpy_word_block m dst src 4 =
  setmem 32 LittleE 4
    (setmem 32 LittleE 4
      (setmem 32 LittleE 4
        (setmem 32 LittleE 4 m dst (m Ⓓ[src]))
        (4+dst) (m Ⓓ[4+src]))
      (8+dst) (m Ⓓ[8+src]))
    (12+dst) (m Ⓓ[12+src]).
Proof. unfold memcpy_word_block. cbn. psimpl. reflexivity. Qed.

Lemma memcpy_word_block_2 m dst src :
  memcpy_word_block m dst src 2 =
  setmem 32 LittleE 4
    (setmem 32 LittleE 4 m dst (m Ⓓ[src]))
    (4+dst) (m Ⓓ[4+src]).
Proof. unfold memcpy_word_block. cbn. psimpl. reflexivity. Qed.

Lemma memcpy_word_block_correct m0 m dst src n k words :
  ~ overlap 32 dst n src n ->
  dst + n <= 2^32 ->
  k + 4*words <= n ->
  memcpy_source m0 m src n ->
  memcpy_copied m0 m dst src k ->
  memcpy_source m0 (memcpy_word_block m (dst+k) (src+k) words) src n /\
  memcpy_copied m0 (memcpy_word_block m (dst+k) (src+k) words) dst src (k+4*words).
Proof.
  intros NO DN KN SRC COPY.
  induction words using N.peano_ind.
  - simpl. rewrite N.add_0_r. split; assumption.
  - assert (KNP : k + 4*words <= n) by nia.
    destruct IHwords as [SRCB COPYB]; try assumption.
    rewrite memcpy_word_block_succ.
    assert (EQ : getmem 32 LittleE 4
      (memcpy_word_block m (dst+k) (src+k) words) (src+(k+4*words)) =
      getmem 32 LittleE 4 m (src+(k+4*words))).
    { etransitivity.
      - apply getmem_index_unchanged with (len := n); [exact SRCB|lia].
      - symmetry. apply getmem_index_unchanged with (len := n); [exact SRC|lia]. }
    replace (dst+k+4*words) with (dst+(k+4*words)) by lia.
    replace (src+k+4*words) with (src+(k+4*words)) in EQ by lia.
    replace (src+k+4*words) with (src+(k+4*words)) by lia.
    rewrite <- EQ.
    replace (k+4*N.succ words) with ((k+4*words)+4) by nia.
    apply (memcpy_copy_word m0
      (memcpy_word_block m (dst+k) (src+k) words)
      dst src n (k+4*words) 4); try assumption; lia.
Qed.

Definition memcpy_valid (cs : store) : Prop :=
  cs R_R0 + cs R_R2 <= 2^32 /\
  cs R_R1 + cs R_R2 <= 2^32 /\
  40 <= cs R_SP /\ cs R_SP < 2^32 /\
  ~ overlap 32 (cs R_R0) (cs R_R2) (cs R_R1) (cs R_R2) /\
  ~ overlap 32 (cs R_R0) (cs R_R2) ((cs R_SP) ⊖ 40) 40 /\
  ~ overlap 32 (cs R_R1) (cs R_R2) ((cs R_SP) ⊖ 40) 40.

Definition memcpy_outer_saved (cs : store) (m : memory) : Prop :=
  m Ⓓ[(cs R_SP) ⊖ 12] = cs R_R0 /\
  m Ⓓ[(cs R_SP) ⊖ 8] = cs R_R4 /\
  m Ⓓ[(cs R_SP) ⊖ 4] = cs R_LR.

Definition memcpy_bulk_saved (cs : store) (m : memory) : Prop :=
  m Ⓓ[(cs R_SP) ⊖ 40] = cs R_R5 /\
  m Ⓓ[(cs R_SP) ⊖ 40 + 4] = cs R_R6 /\
  m Ⓓ[(cs R_SP) ⊖ 40 + 8] = cs R_R7 /\
  m Ⓓ[(cs R_SP) ⊖ 40 + 12] = cs R_R8 /\
  m Ⓓ[(cs R_SP) ⊖ 40 + 16] = cs R_R9 /\
  m Ⓓ[(cs R_SP) ⊖ 40 + 20] = cs R_R10 /\
  m Ⓓ[(cs R_SP) ⊖ 40 + 24] = cs R_R11.

Definition memcpy_outer_frame (cs s : store) : Prop :=
  s R_SP = (cs R_SP) ⊖ 40 /\ memcpy_outer_saved cs (s V_MEM32).

Definition memcpy_bulk_frame (cs s : store) : Prop :=
  memcpy_outer_frame cs s /\ memcpy_bulk_saved cs (s V_MEM32).

Definition memcpy_aligned_loop (cs s : store) : Prop :=
  exists k, k + 32 <= cs R_R2 /\
    s R_R0 = cs R_R0 ⊕ k /\ s R_R1 = cs R_R1 ⊕ k /\
    s R_R2 = cs R_R2 - k - 32 /\
    memcpy_source (cs V_MEM32) (s V_MEM32) (cs R_R1) (cs R_R2) /\
    memcpy_copied (cs V_MEM32) (s V_MEM32) (cs R_R0) (cs R_R1) k /\
    memcpy_bulk_frame cs s.

Definition memcpy_aligned_remainder (cs s : store) : Prop :=
  exists k, k <= cs R_R2 /\ cs R_R2 - k < 32 /\
    s R_R0 = cs R_R0 ⊕ k /\ s R_R1 = cs R_R1 ⊕ k /\
    s R_R2 = cs R_R2 - k /\
    memcpy_source (cs V_MEM32) (s V_MEM32) (cs R_R1) (cs R_R2) /\
    memcpy_copied (cs V_MEM32) (s V_MEM32) (cs R_R0) (cs R_R1) k /\
    memcpy_bulk_frame cs s.

Definition memcpy_aligned_window (bound : N) (cs s : store) : Prop :=
  exists k0 k, k0 <= k /\ k <= cs R_R2 /\ cs R_R2 - k0 < 32 /\
    cs R_R2 - k < bound /\
    s R_R0 = cs R_R0 ⊕ k /\ s R_R1 = cs R_R1 ⊕ k /\
    s R_R2 = cs R_R2 - k0 /\
    memcpy_source (cs V_MEM32) (s V_MEM32) (cs R_R1) (cs R_R2) /\
    memcpy_copied (cs V_MEM32) (s V_MEM32) (cs R_R0) (cs R_R1) k /\
    memcpy_bulk_frame cs s.

Definition memcpy_tail (cs s : store) : Prop :=
  exists k, k <= cs R_R2 /\ cs R_R2 - k < 4 /\
    s R_R0 = cs R_R0 ⊕ k /\ s R_R1 = cs R_R1 ⊕ k /\
    s R_R2 = cs R_R2 - k /\
    memcpy_source (cs V_MEM32) (s V_MEM32) (cs R_R1) (cs R_R2) /\
    memcpy_copied (cs V_MEM32) (s V_MEM32) (cs R_R0) (cs R_R1) k /\
    memcpy_outer_frame cs s /\
    s R_R5 = cs R_R5 /\ s R_R6 = cs R_R6 /\ s R_R7 = cs R_R7 /\
    s R_R8 = cs R_R8 /\ s R_R9 = cs R_R9 /\
    s R_R10 = cs R_R10 /\ s R_R11 = cs R_R11.

Lemma memcpy_outer_saved_store_raw sp dst n k len v m r0 r4 lr :
  40 <= sp -> sp < 2^32 ->
  ~ overlap 32 dst n (sp ⊖ 40) 40 ->
  k + len <= n ->
  m Ⓓ[sp ⊖ 12] = r0 -> m Ⓓ[sp ⊖ 8] = r4 -> m Ⓓ[sp ⊖ 4] = lr ->
  setmem 32 LittleE len m (dst+k) v Ⓓ[sp ⊖ 12] = r0 /\
  setmem 32 LittleE len m (dst+k) v Ⓓ[sp ⊖ 8] = r4 /\
  setmem 32 LittleE len m (dst+k) v Ⓓ[sp ⊖ 4] = lr.
Proof.
  intros SPL SPH NOD KN O0 O4 OLR.
  assert (F28 : sp ⊖ 40 + 28 = sp ⊖ 12).
  { rewrite !msub_sub by lia. rewrite !N.mod_small by lia. lia. }
  assert (F32 : sp ⊖ 40 + 32 = sp ⊖ 8).
  { rewrite !msub_sub by lia. rewrite !N.mod_small by lia. lia. }
  assert (F36 : sp ⊖ 40 + 36 = sp ⊖ 4).
  { rewrite !msub_sub by lia. rewrite !N.mod_small by lia. lia. }
  split; [|split].
  - rewrite getmem_noverlap.
    + exact O0.
    + rewrite <- F28. apply noverlap_symmetry.
      eapply noverlap_index_index with (a1 := dst) (len1 := n)
        (a2 := sp ⊖ 40) (len2 := 40); eauto; lia.
  - rewrite getmem_noverlap.
    + exact O4.
    + rewrite <- F32. apply noverlap_symmetry.
      eapply noverlap_index_index with (a1 := dst) (len1 := n)
        (a2 := sp ⊖ 40) (len2 := 40); eauto; lia.
  - rewrite getmem_noverlap.
    + exact OLR.
    + rewrite <- F36. apply noverlap_symmetry.
      eapply noverlap_index_index with (a1 := dst) (len1 := n)
        (a2 := sp ⊖ 40) (len2 := 40); eauto; lia.
Qed.

Lemma memcpy_bulk_saved_store_raw sp dst n k len v m r5 r6 r7 r8 r9 r10 r11 :
  ~ overlap 32 dst n (sp ⊖ 40) 40 ->
  k + len <= n ->
  m Ⓓ[sp ⊖ 40] = r5 -> m Ⓓ[sp ⊖ 40 + 4] = r6 ->
  m Ⓓ[sp ⊖ 40 + 8] = r7 -> m Ⓓ[sp ⊖ 40 + 12] = r8 ->
  m Ⓓ[sp ⊖ 40 + 16] = r9 -> m Ⓓ[sp ⊖ 40 + 20] = r10 ->
  m Ⓓ[sp ⊖ 40 + 24] = r11 ->
  setmem 32 LittleE len m (dst+k) v Ⓓ[sp ⊖ 40] = r5 /\
  setmem 32 LittleE len m (dst+k) v Ⓓ[sp ⊖ 40 + 4] = r6 /\
  setmem 32 LittleE len m (dst+k) v Ⓓ[sp ⊖ 40 + 8] = r7 /\
  setmem 32 LittleE len m (dst+k) v Ⓓ[sp ⊖ 40 + 12] = r8 /\
  setmem 32 LittleE len m (dst+k) v Ⓓ[sp ⊖ 40 + 16] = r9 /\
  setmem 32 LittleE len m (dst+k) v Ⓓ[sp ⊖ 40 + 20] = r10 /\
  setmem 32 LittleE len m (dst+k) v Ⓓ[sp ⊖ 40 + 24] = r11.
Proof.
  intros NOD KN B5 B6 B7 B8 B9 B10 B11.
  repeat split; rewrite getmem_noverlap; try assumption;
    apply noverlap_symmetry;
    lazymatch goal with
    | |- ~ overlap 32 _ _ (sp ⊖ 40) 4 =>
        rewrite <- (N.add_0_r (sp ⊖ 40));
        eapply noverlap_index_index with (a1 := dst) (len1 := n)
          (a2 := sp ⊖ 40) (len2 := 40) (index1 := k) (size1 := len)
          (index2 := 0) (size2 := 4)
    | |- ~ overlap 32 _ _ (sp ⊖ 40 + ?off) 4 =>
        eapply noverlap_index_index with (a1 := dst) (len1 := n)
          (a2 := sp ⊖ 40) (len2 := 40) (index1 := k) (size1 := len)
          (index2 := off) (size2 := 4)
    end; eauto; lia.
Qed.

Definition memcpy_saved_raw sp m r0 r4 lr r5 r6 r7 r8 r9 r10 r11 :=
  m Ⓓ[sp ⊖ 12] = r0 /\ m Ⓓ[sp ⊖ 8] = r4 /\ m Ⓓ[sp ⊖ 4] = lr /\
  m Ⓓ[sp ⊖ 40] = r5 /\ m Ⓓ[sp ⊖ 40 + 4] = r6 /\
  m Ⓓ[sp ⊖ 40 + 8] = r7 /\ m Ⓓ[sp ⊖ 40 + 12] = r8 /\
  m Ⓓ[sp ⊖ 40 + 16] = r9 /\ m Ⓓ[sp ⊖ 40 + 20] = r10 /\
  m Ⓓ[sp ⊖ 40 + 24] = r11.

Lemma memcpy_saved_store_raw sp dst n k len v m r0 r4 lr r5 r6 r7 r8 r9 r10 r11 :
  40 <= sp -> sp < 2^32 ->
  ~ overlap 32 dst n (sp ⊖ 40) 40 -> k + len <= n ->
  memcpy_saved_raw sp m r0 r4 lr r5 r6 r7 r8 r9 r10 r11 ->
  memcpy_saved_raw sp (setmem 32 LittleE len m (dst+k) v)
    r0 r4 lr r5 r6 r7 r8 r9 r10 r11.
Proof.
  intros SPL SPH NOD KN (O0 & O4 & OLR & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  pose proof (memcpy_outer_saved_store_raw sp dst n k len v m r0 r4 lr
    SPL SPH NOD KN O0 O4 OLR) as (O0' & O4' & OLR').
  pose proof (memcpy_bulk_saved_store_raw sp dst n k len v m r5 r6 r7 r8 r9 r10 r11
    NOD KN B5 B6 B7 B8 B9 B10 B11) as (B5' & B6' & B7' & B8' & B9' & B10' & B11').
  unfold memcpy_saved_raw. repeat split; assumption.
Qed.

Lemma memcpy_word_block_saved_raw sp m dst src n k words r0 r4 lr r5 r6 r7 r8 r9 r10 r11 :
  40 <= sp -> sp < 2^32 ->
  ~ overlap 32 dst n (sp ⊖ 40) 40 -> k + 4*words <= n ->
  memcpy_saved_raw sp m r0 r4 lr r5 r6 r7 r8 r9 r10 r11 ->
  memcpy_saved_raw sp (memcpy_word_block m (dst+k) (src+k) words)
    r0 r4 lr r5 r6 r7 r8 r9 r10 r11.
Proof.
  intros SPL SPH NOD KN SAVED.
  induction words using N.peano_ind.
  - simpl. exact SAVED.
  - assert (KNP : k + 4*words <= n) by nia.
    rewrite memcpy_word_block_succ.
    replace (dst+k+4*words) with (dst+(k+4*words)) by lia.
    eapply memcpy_saved_store_raw with (n := n); try assumption.
    + rewrite N.mul_succ_r in KN. lia.
    + apply IHwords, KNP.
Qed.
