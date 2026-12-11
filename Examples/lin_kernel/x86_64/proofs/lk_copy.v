(* Byte-copy loops: the destination after copying src[0, i) (cp, memi) and the facts the
   copy loops of strcpy, stpcpy, strcat, strncat and sized_strscpy use.
   Model: written by Claude Opus 5.5 (claude-opus-5-5), an AI model by Anthropic,
   and machine-checked by Rocq. *)
Require Import Picinae_amd64.
From Stdlib Require Import NArith Lia.
Import X64Notations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_swar.
Open Scope N.

Definition cp (m:memory) (d s i a:N) :=
  if msub 64 a d <? i then m Ⓑ[s + msub 64 a d] else m Ⓑ[a].
Definition nz (m:memory) (s i:N) := forall j, j < i -> m Ⓑ[s + j] <> 0.
Definition memi (mem m:memory) d s i := forall a, mem Ⓑ[a] = cp m d s i a.


Lemma msub_di: forall d i, i < 2^64 -> msub 64 (d + i) d = i.
Proof. intros. rewrite msub_sub by lia. rewrite N.add_comm, N.add_sub. apply N.mod_small, H. Qed.

Lemma msub_lt: forall a b, msub 64 a b < 2^64.
Proof. intros. apply N.mod_lt. discriminate. Qed.

(* t - i (mod 2^64) is below c exactly when i <= t < i + c *)
Lemma msub_window: forall t i c, 0 < c -> t < 2^64 -> i + c <= 2^64 ->
  (msub 64 t i < c <-> i <= t < i + c).
Proof.
  intros t i c C0 T C. unfold msub. rewrite (N.mod_small i) by lia.
  destruct (N.le_gt_cases i t).
    replace (t + (2^64 - i)) with ((t - i) + 1 * 2^64) by lia.
    rewrite N.Div0.mod_add, N.mod_small by lia. lia.
    rewrite N.mod_small by lia. lia.
Qed.

Lemma src_read: forall mem m d s n i j, memi mem m d s i -> i <= n -> ~ overlap 64 d n s n -> j < n ->
  mem Ⓑ[s + j] = m Ⓑ[s + j].
Proof.
  intros mem m d s n i j MI IN NO J. rewrite MI. unfold cp.
  pose proof (src_far d s n j NO J). destruct (N.ltb_spec (msub 64 (s+j) d) i). lia. reflexivity.
Qed.

Lemma byte_mod: forall (m:memory) a, m Ⓑ[a] mod 256 = m Ⓑ[a].
Proof. intros. change 256 with (2^(1*8)). apply getmem_mod_r. Qed.

Lemma cp_byte: forall mem m d s i v, memi mem m d s i -> i < 2^64 - 1 -> v = m Ⓑ[s + i] ->
  memi (mem [Ⓑ d + i := v]) m d s (i + 1).
Proof.
  intros mem m d s i v MI IL V a. rewrite store1_byte, MI, msub_add_distr. unfold cp.
  pose proof (msub_lt a d). set (t := msub 64 a d) in *.
  destruct (N.eqb_spec (msub 64 t i) 0) as [E|E].
    assert (TI: t = i) by (assert (E1: msub 64 t i < 1) by lia; apply (proj1 (msub_window t i 1 ltac:(lia) ltac:(assumption) ltac:(lia))) in E1; lia).
    rewrite TI, V, byte_mod. replace (i <? i+1) with true by (symmetry; apply N.ltb_lt; lia). reflexivity.
  assert (t <> i) by (intro TI; apply E; rewrite TI, msub_sub, N.sub_diag by lia; reflexivity).
  destruct (N.ltb_spec t i), (N.ltb_spec t (i+1)); try reflexivity; lia.
Qed.

Lemma msub_cong: forall x b d, msub 64 x b = 0 -> msub 64 x d = msub 64 b d.
Proof.
  intros x b d E. pose proof (msub_add 64 x b) as A. rewrite E, N.add_0_l in A.
  rewrite <- (msub_mod_l 64 64 x), <- A, msub_mod_l by reflexivity. reflexivity.
Qed.

Lemma src_store1: forall (mem:memory) d s n j b v, ~ overlap 64 d n s n -> j < n -> msub 64 b d < n ->
  (mem [Ⓑ b := v]) Ⓑ[s + j] = mem Ⓑ[s + j].
Proof.
  intros mem d s n j b v NO J B. rewrite store1_byte. destruct (N.eqb_spec (msub 64 (s+j) b) 0) as [E|]; [|reflexivity].
  apply (msub_cong _ _ d) in E. pose proof (src_far d s n j NO J). lia.
Qed.

Lemma memi_0: forall mem m d s, mem = m -> memi mem m d s 0.
Proof. intros mem m d s E a. subst. unfold cp. destruct (N.ltb_spec (msub 64 a d) 0). lia. reflexivity. Qed.

(* a NUL-terminated string is shorter than the address space *)
Lemma str_lt: forall (m:memory) s K, (forall i, i < K -> m Ⓑ[s + i] <> 0) -> m Ⓑ[s + K] = 0 -> K < 2^64.
Proof.
  intros m s K NZ Z. destruct (N.lt_ge_cases K (2^64)) as [|GE]. assumption. exfalso. apply (NZ (K - 2^64)). lia.
  rewrite <- Z, <- (getmem_mod_l _ _ _ _ (s + K)), <- getmem_mod_l. f_equal.
  replace (s + K) with (s + (K - 2^64) + 1 * 2^64) by lia. symmetry. apply N.Div0.mod_add.
Qed.
