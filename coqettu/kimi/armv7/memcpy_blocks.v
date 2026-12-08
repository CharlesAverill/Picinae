From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import memcpy_armv7 memcpy_family.
Import ARM7Notations.
Open Scope N.

Definition memcpy_byte_block (m : memory) (dst src bytes : N) : memory :=
  N.recursion m (fun p rec =>
    setmem 32 LittleE 1 rec (dst+p) (getmem 32 LittleE 1 m (src+p))) bytes.

Lemma memcpy_byte_block_succ m dst src bytes :
  memcpy_byte_block m dst src (N.succ bytes) =
  setmem 32 LittleE 1 (memcpy_byte_block m dst src bytes) (dst+bytes)
    (getmem 32 LittleE 1 m (src+bytes)).
Proof.
  unfold memcpy_byte_block at 1.
  rewrite (N.recursion_succ (@eq memory)).
  reflexivity.
  reflexivity.
  intros x y H1 f g H2. rewrite H1, H2. reflexivity.
Qed.

Lemma memcpy_byte_block_4 m dst src :
  memcpy_byte_block m dst src 4 =
    setmem 32 LittleE 4 m dst (m Ⓓ[src]).
Proof.
  symmetry.
  change (setmem 32 LittleE (1+3) m dst (m Ⓓ[src]) =
    memcpy_byte_block m dst src (1+3)).
  rewrite (setmem_split 32 LittleE 1 3 m dst (m Ⓓ[src])).
  rewrite (setmem_split 32 LittleE 1 2).
  rewrite (setmem_split 32 LittleE 1 1).
  replace (memcpy_byte_block m dst src (1+3)) with
    (memcpy_byte_block m dst src (N.succ 3)) by reflexivity.
  rewrite (memcpy_byte_block_succ m dst src 3).
  replace (memcpy_byte_block m dst src 3) with
    (memcpy_byte_block m dst src (N.succ 2)) by reflexivity.
  rewrite (memcpy_byte_block_succ m dst src 2).
  replace (memcpy_byte_block m dst src 2) with
    (memcpy_byte_block m dst src (N.succ 1)) by reflexivity.
  rewrite (memcpy_byte_block_succ m dst src 1).
  replace (memcpy_byte_block m dst src 1) with
    (memcpy_byte_block m dst src (N.succ 0)) by reflexivity.
  rewrite (memcpy_byte_block_succ m dst src 0).
  unfold memcpy_byte_block at 1.
  rewrite !getmem_mod, !getmem_shiftr8. cbn. psimpl.
  repeat f_equal; try reflexivity;
  destruct src as [|p]; try reflexivity;
  destruct p; simpl; repeat f_equal; destruct p; reflexivity.
Qed.

Lemma memcpy_byte_block_correct m0 m dst src n k bytes :
  ~ overlap 32 dst n src n ->
  dst + n <= 2^32 ->
  k + bytes <= n ->
  memcpy_source m0 m src n ->
  memcpy_copied m0 m dst src k ->
  memcpy_source m0 (memcpy_byte_block m (dst+k) (src+k) bytes) src n /\
  memcpy_copied m0 (memcpy_byte_block m (dst+k) (src+k) bytes) dst src (k+bytes).
Proof.
  intros NO DN KN SRC COPY.
  induction bytes using N.peano_ind.
  - simpl. rewrite N.add_0_r. split; assumption.
  - assert (KNP : k + bytes <= n) by nia.
    destruct IHbytes as [SRCB COPYB]; try assumption.
    rewrite memcpy_byte_block_succ.
    assert (EQ : getmem 32 LittleE 1
      (memcpy_byte_block m (dst+k) (src+k) bytes) (src+(k+bytes)) =
      getmem 32 LittleE 1 m (src+(k+bytes))).
    { etransitivity.
      - apply getmem_index_unchanged with (len := n); [exact SRCB|lia].
      - symmetry. apply getmem_index_unchanged with (len := n); [exact SRC|lia]. }
    replace (dst+k+bytes) with (dst+(k+bytes)) by lia.
    replace (src+k+bytes) with (src+(k+bytes)) in EQ by lia.
    replace (src+k+bytes) with (src+(k+bytes)) by lia.
    rewrite <- EQ.
    replace (k+N.succ bytes) with ((k+bytes)+1) by nia.
    apply (memcpy_copy_word m0 (memcpy_byte_block m (dst+k) (src+k) bytes)
      dst src n (k+bytes) 1); try assumption; lia.
Qed.

Lemma memcpy_byte_block_saved_raw sp m dst src n k bytes r0 r4 lr r5 r6 r7 r8 r9 r10 r11 :
  40 <= sp -> sp < 2^32 ->
  ~ overlap 32 dst n (sp ⊖ 40) 40 -> k + bytes <= n ->
  memcpy_saved_raw sp m r0 r4 lr r5 r6 r7 r8 r9 r10 r11 ->
  memcpy_saved_raw sp (memcpy_byte_block m (dst+k) (src+k) bytes)
    r0 r4 lr r5 r6 r7 r8 r9 r10 r11.
Proof.
  intros SPL SPH NOD KN SAVED.
  induction bytes using N.peano_ind.
  - simpl. exact SAVED.
  - assert (KNP : k + bytes <= n) by nia.
    rewrite memcpy_byte_block_succ.
    replace (dst+k+bytes) with (dst+(k+bytes)) by lia.
    eapply memcpy_saved_store_raw with (n := n); try assumption.
    + rewrite N.add_succ_r in KN. lia.
    + apply IHbytes, KNP.
Qed.
