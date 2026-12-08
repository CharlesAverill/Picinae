From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import memcpy_armv7 memcpy_family.
Import ARM7Notations.
Open Scope N.

Definition memcpy_chunk2 (m : memory) (dst src len1 len2 : N) : memory :=
  setmem 32 LittleE len2
    (setmem 32 LittleE len1 m dst (getmem 32 LittleE len1 m src))
    (dst+len1) (getmem 32 LittleE len2 m (src+len1)).

Lemma memcpy_chunk2_correct m0 m dst src n k len1 len2 :
  ~ overlap 32 dst n src n ->
  dst + n <= 2^32 ->
  k + (len1+len2) <= n ->
  memcpy_source m0 m src n ->
  memcpy_copied m0 m dst src k ->
  memcpy_source m0 (memcpy_chunk2 m (dst+k) (src+k) len1 len2) src n /\
  memcpy_copied m0 (memcpy_chunk2 m (dst+k) (src+k) len1 len2)
    dst src (k+(len1+len2)).
Proof.
  intros NO DN KN SRC COPY.
  assert (KN1 : k+len1 <= n) by lia.
  assert (KN2 : k+len1+len2 <= n) by lia.
  pose proof (memcpy_copy_word m0 m dst src n k len1 NO DN KN1 SRC COPY)
    as [SRC1 COPY1].
  set (m1 := setmem 32 LittleE len1 m (dst+k) (getmem 32 LittleE len1 m (src+k))).
  assert (EQ : getmem 32 LittleE len2 m1 (src+(k+len1)) =
    getmem 32 LittleE len2 m (src+(k+len1))).
  { etransitivity.
    - apply getmem_index_unchanged with (len := n); [exact SRC1|lia].
    - symmetry. apply getmem_index_unchanged with (len := n); [exact SRC|lia]. }
  unfold memcpy_chunk2. fold m1.
  replace (dst+k+len1) with (dst+(k+len1)) by lia.
  replace (src+k+len1) with (src+(k+len1)) by lia.
  replace (src+k+len1) with (src+(k+len1)) in EQ by lia.
  rewrite <- EQ.
  replace (k+(len1+len2)) with ((k+len1)+len2) by lia.
  apply (memcpy_copy_word m0 m1 dst src n (k+len1) len2);
    try assumption; lia.
Qed.

Lemma memcpy_chunk2_saved_raw sp m dst src n k len1 len2 r0 r4 lr r5 r6 r7 r8 r9 r10 r11 :
  40 <= sp -> sp < 2^32 ->
  ~ overlap 32 dst n (sp ⊖ 40) 40 -> k + (len1+len2) <= n ->
  memcpy_saved_raw sp m r0 r4 lr r5 r6 r7 r8 r9 r10 r11 ->
  memcpy_saved_raw sp (memcpy_chunk2 m (dst+k) (src+k) len1 len2)
    r0 r4 lr r5 r6 r7 r8 r9 r10 r11.
Proof.
  intros SPL SPH NOD KN SAVED.
  assert (KN1 : k+len1 <= n) by lia.
  assert (KN2 : k+len1+len2 <= n) by lia.
  pose proof (memcpy_saved_store_raw sp dst n k len1
    (getmem 32 LittleE len1 m (src+k)) m r0 r4 lr r5 r6 r7 r8 r9 r10 r11
    SPL SPH NOD KN1 SAVED) as SAVE1.
  unfold memcpy_chunk2.
  replace (dst+k+len1) with (dst+(k+len1)) by lia.
  eapply memcpy_saved_store_raw; eauto.
Qed.
