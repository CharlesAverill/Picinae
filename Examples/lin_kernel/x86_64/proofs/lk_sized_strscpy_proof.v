(* sized_strscpy -- copy a C string into a sized buffer (the body of strscpy)
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   sized_strscpy(dest, src, count) copies src into dest[0, count) and always NUL-terminates
   unless count = 0.  It returns the length copied (without the NUL), or -E2BIG if count is 0
   or src did not fit.  On x86_64 (CONFIG_DCACHE_WORD_ACCESS) it copies 8 bytes at a time
   while at least 8 remain, detecting a zero byte with has_zero/find_zero from
   word-at-a-time.h, then finishes byte by byte.

   SPECIFICATION (see ../POSTCONDITIONS.md, "sized_strscpy")
   ----------------------------------------------------------
   strscpy_post at every RET.  With n = count:
     n = 0: RAX = -7 (E2BIG) and memory is unchanged.
     n > 0: let K < n be the stop index (src[0, K) nonzero, and K = n - 1 or src[K] = 0).
       RAX = K if src[K] = 0, else -7;  dest[i] = src[i] for i < K;  dest[K] = 0;
       each byte of dest(K, n) is either 0 or unchanged;  memory outside dest[0, n) is
       unchanged (fin).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol sized_strscpy at 0xffffffff81ec5990 (254 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_sized_strscpy_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = dest = d, RSI = src = s, RDX = count = n, memory m.
            Preconditions: n <= INT_MAX (larger counts reach WARN_ON_ONCE's ud2, which the
            lift models as an exception; see POSTCONDITIONS); dest[0, n) and src[0, n) are
            disjoint.
   Output:  strscpy_invs at the RETs 0xffffffff81ec5a10, ...5a34, ...5a5f, ...5a77.
   Proof:   invariants at the word loop (0xffffffff81ec59d9), at TZCNT (...5a25; the lifted
            Rep loop is executed by tzcnt64_rcx_exec and tz_result) and at the byte loop
            (...5a53).  The copied prefix is the per-address function cp.  lk_swar.v proves
            that (w - 0x01..01) & ~w & 0x80..80 is 0 when w has no zero byte (Hn_none) and
            has its lowest set bit at 8j+7 for the first zero byte j (Hn_first), and that
            ((H-1) & ~H) >> 7 keeps exactly the bytes before it (hz_mask).
   strscpy_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_sized_strscpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_swar.
Open Scope N.

Theorem strscpy_nwc: forall s2 s1, lk_sized_strscpy_amd64 s1 = lk_sized_strscpy_amd64 s2.
Proof. reflexivity. Qed.

Theorem strscpy_welltyped: welltyped_prog x64typctx lk_sized_strscpy_amd64.
Proof. exact welltyped. Qed.

Theorem strscpy_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_sized_strscpy_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* memory m with dest[0,i) := src[0,i) *)
Definition cp (m:memory) (d s i a:N) :=
  if msub 64 a d <? i then m Ⓑ[s + msub 64 a d] else m Ⓑ[a].
Definition nz (m:memory) (s i:N) := forall j, j < i -> m Ⓑ[s + j] <> 0.
Definition memi (mem m:memory) d s i := forall a, mem Ⓑ[a] = cp m d s i a.

(* the final destination: dest[0,K) copied, dest[K] = 0, the rest of dest[0,n) either 0
   or unchanged, and everything outside dest[0,n) unchanged *)
Definition fin (mem' m:memory) d s n K :=
  (forall a, n <= msub 64 a d -> mem' Ⓑ[a] = m Ⓑ[a]) /\
  (forall i, i < K -> mem' Ⓑ[d + i] = m Ⓑ[s + i]) /\ mem' Ⓑ[d + K] = 0 /\
  (forall i, K < i < n -> mem' Ⓑ[d + i] = 0 \/ mem' Ⓑ[d + i] = m Ⓑ[d + i]).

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

Lemma src_word: forall mem m d s n i k, memi mem m d s i -> i + 8 <= n -> ~ overlap 64 d n s n -> k < 8 ->
  byte (mem Ⓠ[s + i]) k = m Ⓑ[s + (i + k)].
Proof.
  intros. rewrite load8_byte, <- N.add_assoc by assumption. eapply src_read; try eassumption; lia.
Qed.

Lemma byte_mod: forall (m:memory) a, m Ⓑ[a] mod 256 = m Ⓑ[a].
Proof. intros. change 256 with (2^(1*8)). apply getmem_mod_r. Qed.

Lemma cp_byte: forall mem m d s i v, memi mem m d s i -> i < 2^63 -> v = m Ⓑ[s + i] ->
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

Lemma cp_word: forall mem m d s i v, memi mem m d s i -> i < 2^63 ->
  (forall k, k < 8 -> byte v k = m Ⓑ[s + (i + k)]) ->
  memi (mem [Ⓠ d + i := v]) m d s (i + 8).
Proof.
  intros mem m d s i v MI IL V a. rewrite store8_byte, MI, msub_add_distr. unfold cp.
  pose proof (msub_lt a d). set (t := msub 64 a d) in *.
  destruct (N.ltb_spec (msub 64 t i) 8) as [E|E].
    apply (msub_window t i 8) in E; try lia.
    rewrite msub_sub, N.mod_small by lia. rewrite V by lia.
    replace (t <? i + 8) with true by (symmetry; apply N.ltb_lt; lia). f_equal. f_equal. lia.
  assert (~ (i <= t < i + 8)) by (intro W; apply (msub_window t i 8) in W; lia).
  destruct (N.ltb_spec t i), (N.ltb_spec t (i+8)); try reflexivity; lia.
Qed.

(* final memory after a byte store of 0 (or of a zero source byte) at index K *)
Lemma fin_byte: forall mem m d s n K v, memi mem m d s K -> K < n -> n < 2^63 -> v mod 256 = 0 ->
  fin (mem [Ⓑ d + K := v]) m d s n K.
Proof.
  intros mem m d s n K v MI KN NL V.
  assert (ST: forall a, (mem [Ⓑ d + K := v]) Ⓑ[a] =
            if msub 64 a d =? K then 0 else cp m d s K a).
    intro a. rewrite store1_byte, MI, msub_add_distr, V.
    pose proof (msub_lt a d). destruct (N.eqb_spec (msub 64 (msub 64 a d) K) 0) as [E|E].
      assert (E1: msub 64 (msub 64 a d) K < 1) by lia. apply (proj1 (msub_window _ K 1 ltac:(lia) H ltac:(lia))) in E1. replace (msub 64 a d =? K) with true by (symmetry; apply N.eqb_eq; lia). reflexivity.
      destruct (N.eqb_spec (msub 64 a d) K) as [E2|]; [|reflexivity].
      exfalso. apply E. rewrite E2, msub_sub, N.sub_diag by lia. reflexivity.
  unfold fin. split; [|split; [|split]].
    intros a A. rewrite ST. unfold cp. destruct (N.eqb_spec (msub 64 a d) K). lia.
      destruct (N.ltb_spec (msub 64 a d) K). lia. reflexivity.
    intros i I. rewrite ST, msub_di by lia. unfold cp. rewrite msub_di by lia.
      destruct (N.eqb_spec i K). lia. replace (i <? K) with true by (symmetry; apply N.ltb_lt; lia). reflexivity.
    rewrite ST, msub_di, N.eqb_refl by lia. reflexivity.
    intros i I. right. rewrite ST, msub_di by lia. unfold cp. rewrite msub_di by lia.
      destruct (N.eqb_spec i K). lia. destruct (N.ltb_spec i K). lia. reflexivity.
Qed.

(* final memory after an 8-byte store at index i whose bytes are src for k < j and 0 from j on *)
Lemma fin_word: forall mem m d s n i j v, memi mem m d s i -> i + 8 <= n -> n < 2^63 -> j < 8 ->
  (forall k, k < 8 -> byte v k = if k <? j then m Ⓑ[s + (i + k)] else 0) ->
  fin (mem [Ⓠ d + i := v]) m d s n (i + j).
Proof.
  intros mem m d s n i j v MI IN NL J V.
  assert (ST: forall a, (mem [Ⓠ d + i := v]) Ⓑ[a] =
            if msub 64 a d <? i then m Ⓑ[s + msub 64 a d]
            else if msub 64 a d <? i + j then m Ⓑ[s + msub 64 a d]
            else if msub 64 a d <? i + 8 then 0 else m Ⓑ[a]).
    intro a. rewrite store8_byte, MI, msub_add_distr. unfold cp.
    pose proof (msub_lt a d). set (t := msub 64 a d) in *.
    destruct (N.ltb_spec (msub 64 t i) 8) as [E|E].
      apply (msub_window t i 8) in E; try lia.
      rewrite msub_sub, N.mod_small by lia. rewrite V by lia.
      destruct (N.ltb_spec t i). lia.
      destruct (N.ltb_spec (t - i) j), (N.ltb_spec t (i+j)); try lia.
        f_equal. f_equal. lia.
        replace (t <? i + 8) with true by (symmetry; apply N.ltb_lt; lia). reflexivity.
    assert (~ (i <= t < i + 8)) by (intro W; apply (msub_window t i 8) in W; lia).
    destruct (N.ltb_spec t i). reflexivity.
    destruct (N.ltb_spec t (i+j)). lia. destruct (N.ltb_spec t (i+8)). lia. reflexivity.
  unfold fin. split; [|split; [|split]].
    intros a A. rewrite ST.
      destruct (N.ltb_spec (msub 64 a d) i). lia. destruct (N.ltb_spec (msub 64 a d) (i+j)). lia.
      destruct (N.ltb_spec (msub 64 a d) (i+8)). lia. reflexivity.
    intros k K. rewrite ST, msub_di by lia.
      destruct (N.ltb_spec k i). reflexivity. replace (k <? i+j) with true by (symmetry; apply N.ltb_lt; lia). reflexivity.
    rewrite ST, msub_di by lia.
      destruct (N.ltb_spec (i+j) i). lia. destruct (N.ltb_spec (i+j) (i+j)). lia.
      replace (i+j <? i+8) with true by (symmetry; apply N.ltb_lt; lia). reflexivity.
    intros k K. rewrite ST, msub_di by lia.
      destruct (N.ltb_spec k i). lia. destruct (N.ltb_spec k (i+j)). lia.
      destruct (N.ltb_spec k (i+8)). left; reflexivity. right. reflexivity.
Qed.

Lemma least_or_none: forall (f:N->bool) n, (forall k, k < n -> f k = false) \/
  exists j, j < n /\ f j = true /\ forall k, k < j -> f k = false.
Proof.
  intro f. induction n using N.peano_ind.
    left. intros. lia.
    destruct IHn as [A|[j [J [F L]]]].
      destruct (f n) eqn:FN.
        right. exists n. split. lia. split. exact FN. exact A.
        left. intros k K. destruct (N.eq_dec k n). subst. exact FN. apply A. lia.
      right. exists j. split. lia. split; assumption.
Qed.

(* TZCNT RCX,RCX as lifted (amd64_avx2.v has the RAX form). *)
Definition tzcnt64_rcx_stmt : stmt :=
  Move (V_TEMP 0x480900) (Word 0x0 64) $;
  Move (V_TEMP 0x480a00) (Var R_RCX) $;
  Rep (Word 65 64) (tz_body 64 0x480900 0x480a00) $;
  Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480900)) (Word 0x0 64)))) $;
  Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
  Move R_RCX (Var (V_TEMP 0x480900)).

Lemma tzcnt64_rcx_exec: forall s c' s' x,
  exec_stmt archtyps s tzcnt64_rcx_stmt c' s' x ->
  let X := s R_RCX in
  let r := fst (N.iter 65 (tz_step 64) (0, X)) in
  x = None /\ reset_temps s s' = update (update (update s R_ZF (N.b2n (r =? 0))) R_CF (N.b2n (X =? 0))) R_RCX r.
Proof.
  intros s c' s' x XS X r. unfold tzcnt64_rcx_stmt in XS.
  do 2 (apply seq_move_inv in XS; destruct XS as [?n [?w [?E XS]]]).
  inv_exp E. inv_exp E0. ev_in XS.
  match goal with T: _ R_RCX = Some _ |- _ => vm_compute in T; injection T; clear T; intro T; subst_eq T end.
  inversion XS; subst; [ match goal with H: exec_stmt _ _ (Rep _ _) _ _ (Some _) |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [H _]; discriminate|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity] end |].
  match goal with H: exec_stmt _ _ (Rep _ _) _ _ None, H2: exec_stmt _ _ _ _ _ _ |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [_ [-> [R0 RO]]]|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity];
    rename H2 into XT end.
  do 2 (apply seq_move_inv in XT; destruct XT as [?n [?w [?E XT]]]).
  apply move_inv in XT. destruct XT as [?n [?w [?E [-> [-> ->]]]]].
  repeat match goal with H: eval_exp _ _ _ _ _ |- _ => inv_exp H end. typs regs_not_temp. ev.
  split. reflexivity.
  assert (RXc: s2 R_RCX = s R_RCX)
    by (rewrite RO by (apply regs_not_temp; discriminate); upd regs_not_temp; reflexivity).
  upd regs_not_temp. rewrite RXc, R0. upd regs_not_temp.
  change (N.succ 64) with 65. fold X. fold r.
  replace (N.b2n (r =? 0) mod 2^1) with (N.b2n (r =? 0)) by (destruct (r =? 0); reflexivity).
  replace (N.b2n (X =? 0) mod 2^1) with (N.b2n (X =? 0)) by (destruct (X =? 0); reflexivity).
  apply reset_eq.
  - intros v V. unfold update.
    destruct (v == R_RCX); [reflexivity|]. destruct (v == R_CF); [reflexivity|]. destruct (v == R_ZF); [reflexivity|].
    rewrite RO by (apply regs_not_temp; exact V). unfold update.
    destruct (v == V_TEMP 0x480a00) as [->|]; [exfalso; apply V; reflexivity|].
    destruct (v == V_TEMP 0x480900) as [->|]; [exfalso; apply V; reflexivity|]. reflexivity.
  - intros v V. unfold update.
    destruct (v == R_RCX) as [->|]; [discriminate|]. destruct (v == R_CF) as [->|]; [discriminate|].
    destruct (v == R_ZF) as [->|]; [discriminate|]. reflexivity.
Qed.

Lemma byte_land_ones: forall w j k, byte (N.land w (N.ones (8*j))) k = if k <? j then byte w k else 0.
Proof.
  intros. rewrite !byte_pow. apply N.bits_inj. intro i.
  destruct (N.lt_ge_cases i 8).
  - rewrite !N.mod_pow2_bits_low, !N.shiftr_spec', N.land_spec by assumption.
    destruct (N.ltb_spec k j).
      rewrite N.ones_spec_low by lia. rewrite N.mod_pow2_bits_low, N.shiftr_spec' by assumption. apply Bool.andb_true_r.
      rewrite N.ones_spec_high by lia. rewrite Bool.andb_false_r. symmetry. apply N.bits_0.
  - rewrite N.mod_pow2_bits_high by assumption. destruct (k <? j).
      rewrite N.mod_pow2_bits_high by assumption. reflexivity.
      symmetry. apply N.bits_0.
Qed.

Lemma load7_byte: forall (m:memory) a k, k < 8 ->
  byte (getmem 64 LittleE 7 m a) k = if k <? 7 then m Ⓑ[a + k] else 0.
Proof.
  intros m a k K. destruct (N.ltb_spec k 7).
    rewrite byte_pow, getmem_shiftr8, (getmem_mod _ _ 1), N.add_comm.
    assert (E: N.min (N.iter k N.pred 7) 1 = 1)
      by (assert (k=0\/k=1\/k=2\/k=3\/k=4\/k=5\/k=6) as KK by lia;
          repeat destruct KK as [->|KK]; try reflexivity; subst k; reflexivity).
    rewrite E. reflexivity.
    replace k with 7 by lia. unfold byte. rewrite N.div_small. reflexivity.
    eapply N.lt_le_trans. apply (getmem_bound 64 LittleE 7). reflexivity.
Qed.

Lemma Hn8: forall w, Hn 8 w =
  N.land (N.land (msub 64 w 72340172838076673) (N.lnot w 64)) 9259542123273814144.
Proof. reflexivity. Qed.

Lemma none_zero: forall w, w < 2^64 -> Hn 8 w = 0 -> forall k, k < 8 -> byte w k <> 0.
Proof.
  intros w WL H0. destruct (least_or_none (fun k => byte w k =? 0) 8) as [A|[j [J [F L]]]].
    intros k K. specialize (A k K). apply N.eqb_neq, A.
    exfalso. apply N.eqb_eq in F. destruct (Hn_first j 8 w) as [y Y]; try assumption.
      intros k K. specialize (L k K). apply N.eqb_neq, L.
    rewrite Y in H0. apply N.eq_mul_0 in H0. destruct H0 as [H0|H0]. revert H0. apply N.pow_nonzero. discriminate. lia.
Qed.

Lemma first_zero: forall w, w < 2^64 -> Hn 8 w <> 0 -> exists j y, j < 8 /\ byte w j = 0 /\
  (forall k, k < j -> byte w k <> 0) /\ Hn 8 w = 2^(8*j) * (128 + 256*y).
Proof.
  intros w WL H0. destruct (least_or_none (fun k => byte w k =? 0) 8) as [A|[j [J [F L]]]].
    exfalso. apply H0, Hn_none. exact WL. intros k K. specialize (A k K). apply N.eqb_neq, A.
    apply N.eqb_eq in F. destruct (Hn_first j 8 w) as [y Y]; try assumption.
      intros k K. specialize (L k K). apply N.eqb_neq, L.
    exists j, y. split. exact J. split. exact F. split. intros k K. specialize (L k K). apply N.eqb_neq, L. exact Y.
Qed.

Lemma nz_ext: forall m s i c, nz m s i -> (forall k, k < c -> m Ⓑ[s + (i + k)] <> 0) -> nz m s (i + c).
Proof.
  intros m s i c NZ X j J. destruct (N.lt_ge_cases j i). apply NZ, H.
  replace j with (i + (j - i)) by lia. apply X. lia.
Qed.

Lemma le_or: forall a b, (if a <? b then 1 else 0) .| (if a =? b then 1 else 0) = if a <=? b then 1 else 0.
Proof. intros. destruct (N.ltb_spec a b), (N.eqb_spec a b), (N.leb_spec a b); try reflexivity; lia. Qed.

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

Lemma src_store8: forall (mem:memory) d s n j b v, ~ overlap 64 d n s n -> j < n -> msub 64 b d + 8 <= n ->
  n < 2^63 -> (mem [Ⓠ b := v]) Ⓑ[s + j] = mem Ⓑ[s + j].
Proof.
  intros mem d s n j b v NO J B NL. rewrite store8_byte. destruct (N.ltb_spec (msub 64 (s+j) b) 8) as [E|]; [|reflexivity].
  exfalso. pose proof (src_far d s n j NO J) as F.
  assert (X: msub 64 (s+j) d = msub 64 (b + msub 64 (s+j) b) d).
    rewrite <- (msub_mod_l 64 64 (s+j)), <- (add_msub 64 b (s+j)), msub_mod_l by reflexivity. reflexivity.
  assert (Y: msub 64 (b + msub 64 (s+j) b) d = (msub 64 b d + msub 64 (s+j) b) mod 2^64).
    unfold msub at 1 3. rewrite N.Div0.add_mod_idemp_l. f_equal. lia.
  rewrite X, Y, N.mod_small in F by lia. lia.
Qed.

Ltac bcs := repeat match goal with
  | H: context [ (if ?a <? ?b then 1 else 0) .| (if ?a =? ?b then 1 else 0) ] |- _ => rewrite le_or in H
  | H: context [ (if ?a <? ?b then 1 else 0) .| (if ?c =? ?e then 1 else 0) ] |- _ =>
      replace (c =? e) with (a =? b) in H by (destruct (N.eqb_spec c e), (N.eqb_spec a b); lia)
  | H: context [ if ?a <=? ?b then 1 else 0 ] |- _ =>
      destruct (N.leb_spec a b); try (vm_compute in H; discriminate); clear H
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H
  | H: (_ =? _) = false |- _ => apply N.eqb_neq in H
  | H: (_ <? _) = true |- _ => apply N.ltb_lt in H
  | H: (_ <? _) = false |- _ => apply N.ltb_ge in H
  | H: (_ <=? _) = true |- _ => apply N.leb_le in H
  | H: (_ <=? _) = false |- _ => apply N.leb_gt in H
  end.

Definition strscpy_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec5a10 | 0xffffffff81ec5a34 | 0xffffffff81ec5a5f | 0xffffffff81ec5a77 => true
  | _ => false
  end | _ => false end.

Definition E2BIG := 18446744073709551609.  (* -7 *)

Definition strscpy_post (m:memory) d s n (mem':memory) rax :=
  (n = 0 /\ rax = E2BIG /\ mem' = m) \/
  (exists K, K < n /\ nz m s K /\ (K = n - 1 \/ m Ⓑ[s + K] = 0) /\
     rax = (if m Ⓑ[s + K] =? 0 then K else E2BIG) /\ fin mem' m d s n K).

Definition strscpy_invs (m:memory) (d s n:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec5990 => Some (st R_RDI = d /\ st R_RSI = s /\ st R_RDX = n /\ st V_MEM64 = m)
  | 0xffffffff81ec59d9 => Some (exists i, st R_RDI = d /\ st R_R10 = s /\ st R_R11 = 0xfefefefefefefeff /\
        st R_R8 = 0x8080808080808080 /\ st R_RAX = i /\ st R_RDX = n - i /\ 8 <= n - i /\ nz m s i /\
        memi (st V_MEM64) m d s i)
  | 0xffffffff81ec5a25 => Some (exists i j y, st R_RAX = i /\ st R_R9 = d ⊕ i /\
        st R_RCX = 2^(8*j) * (128 + 256*y) /\ st R_RCX < 2^64 /\ j < 8 /\ i + 8 <= n /\
        nz m s (i + j) /\ m Ⓑ[s + (i + j)] = 0 /\ memi (st V_MEM64) m d s i /\
        forall k, k < 8 -> byte (st R_RDX) k = if k <? j then m Ⓑ[s + (i + k)] else 0)
  | 0xffffffff81ec5a53 => Some (exists j, st R_RDI = d /\ st R_R10 = s /\ st R_RAX = j /\ st R_RCX = n - 1 /\
        j < n - 1 /\ nz m s j /\ memi (st V_MEM64) m d s j)
  | 0xffffffff81ec5a10 | 0xffffffff81ec5a34 | 0xffffffff81ec5a5f | 0xffffffff81ec5a77 =>
        Some (strscpy_post m d s n (st V_MEM64) (st R_RAX))
  | _ => None
  end | _ => None end.

Theorem strscpy_correct_lift:
  forall s0 t s' x' m d s n
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5990,s0))
         (MDL: models x64typctx s0)
         (D: s0 R_RDI = d) (S: s0 R_RSI = s) (N: s0 R_RDX = n) (MEM: s0 V_MEM64 = m)
         (NL: n <= 2147483647) (NO: ~ overlap 64 d n s n),
  satisfies_all lk_sized_strscpy_amd64 (strscpy_invs m d s n) strscpy_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 NL NO. rename t1 into t.
  destruct_inv 64 PRE.
  (* entry *)
  { destruct PRE as [D [S [N MEM]]].
    assert (MI0: memi m m d s 0) by (intro a; unfold cp; destruct (N.ltb_spec (msub 64 a d) 0); [lia|reflexivity]).
    repeat x64_step; bcs.
    (* n = 0 *)
    left. split. assumption. split. reflexivity. exact MEM.
    (* word loop *)
    exists 0. rewrite MEM. repeat (split; [reflexivity || assumption || lia|]).
    split. intros j J; lia. exact MI0.
    (* n = 1, src[0] = 0 *)
    rewrite <- (N.add_0_r s) in BC3. rewrite (src_store1 _ d s n) in BC3 by (rewrite ?msub_diag; lia || assumption). rewrite N.add_0_r in BC3.
    right. exists 0. rewrite N.add_0_r. split. lia. split. intros j J; lia.
    split. right. assumption.
    split. rewrite BC3. reflexivity.
    rewrite <- (N.add_0_r d) at 1. apply fin_byte; [exact MI0|lia|lia|reflexivity].
    (* n = 1, src[0] <> 0 *)
    match goal with H: (m [Ⓑd := 0 ]) Ⓑ[ s ] <> 0 |- _ => rename H into BC3 end.
    rewrite <- (N.add_0_r s) in BC3. rewrite (src_store1 _ d s n) in BC3 by (rewrite ?msub_diag; lia || assumption). rewrite N.add_0_r in BC3.
    right. exists 0. rewrite N.add_0_r. split. lia. split. intros j J; lia.
    split. left. lia.
    split. apply N.eqb_neq in BC3. rewrite BC3. reflexivity.
    rewrite <- (N.add_0_r d) at 1. apply fin_byte; [exact MI0|lia|lia|reflexivity].
    (* byte loop *)
    exists 0. rewrite MEM. split. reflexivity. split. reflexivity. split. reflexivity.
    split. rewrite msub_sub, N.mod_small by lia. reflexivity.
    split. lia. split. intros j J; lia. exact MI0.
    (* count > INT_MAX: ud2 *)
    lia. }
  (* word loop *)
  { destruct PRE as [i [D [S [R11 [R8 [AX [DX [IL [NZ MI]]]]]]]]].
    assert (WL: s1 V_MEM64 Ⓠ[s + i] < 2^64) by apply (getmem_bound 64 LittleE 8).
    assert (WB: forall k, k < 8 -> byte (s1 V_MEM64 Ⓠ[s + i]) k = m Ⓑ[s + (i + k)])
      by (intros; eapply src_word; eauto; lia).
    assert (MB: forall k, k < 8 -> s1 V_MEM64 Ⓑ[s + i + k] = m Ⓑ[s + (i + k)])
      by (intros; rewrite <- load8_byte by assumption; apply WB; assumption).
    assert (MI1: memi (s1 V_MEM64 [Ⓠ d + i := s1 V_MEM64 Ⓠ[s + i]]) m d s (i + 8))
      by (apply cp_word; [exact MI|lia|exact WB]).
    assert (NI: msub 64 (n - i) 8 = n - i - 8) by (rewrite msub_sub, N.mod_small; lia).
    assert (I8: (8 + i) mod 2^64 = i + 8) by (rewrite N.add_comm; apply N.mod_small; lia).
    assert (NM: (n - i) mod 2^64 = n - i) by (apply N.mod_small; lia).
    assert (AN: Hn 8 (s1 V_MEM64 Ⓠ[s + i]) = 0 -> forall k, k < 8 -> m Ⓑ[s + (i + k)] <> 0)
      by (intros H0 k K; rewrite <- WB by exact K; apply none_zero; assumption).
    repeat x64_step; rewrite ?NI, ?I8, ?NM in *; bcs; try rewrite <- Hn8 in *.
    (* truncation: the last word has no zero byte *)
    { specialize (AN ltac:(assumption)).
      right. exists (i + 7). split. lia. split. apply nz_ext. exact NZ. intros k K. apply AN. lia.
      split. left. lia.
      split. replace (m Ⓑ[s + (i+7)] =? 0) with false by (symmetry; apply N.eqb_neq, AN; lia). reflexivity.
      apply fin_word; try (exact MI || lia).
      intros k K. rewrite load7_byte by exact K. destruct (k <? 7). apply MB, K. reflexivity. }
    (* next word *)
    { specialize (AN ltac:(assumption)).
      exists (i + 8). do 5 (split; [reflexivity|]).
      split. lia. split. lia. split. apply nz_ext. exact NZ. intros k K; apply AN, K. exact MI1. }
    (* one byte left, it is 0 *)
    { specialize (AN ltac:(assumption)).
      match goal with H: context [ _ Ⓑ[ 8 + s + i ] ] |- _ => rename H into BS end.
      replace (8 + s + i) with (s + (i + 8)) in BS by lia.
      rewrite (src_store1 _ d s n) in BS by first [assumption | lia |
        (replace (8 + d + i) with (d + (i + 8)) by lia; rewrite msub_di by lia; lia)].
      rewrite (src_read _ m d s n (i+8)) in BS by first [exact MI1 | lia | assumption].
      right. exists (i + 8). split. lia. split. apply nz_ext. exact NZ. intros k K; apply AN, K.
      split. right. exact BS. split. rewrite BS. reflexivity.
      replace (8 + d + i) with (d + (i + 8)) by lia. apply fin_byte; [exact MI1|lia|lia|reflexivity]. }
    (* one byte left, it is not 0: truncated *)
    { specialize (AN ltac:(assumption)).
      match goal with H: context [ _ Ⓑ[ 8 + s + i ] ] |- _ => rename H into BS end.
      replace (8 + s + i) with (s + (i + 8)) in BS by lia.
      rewrite (src_store1 _ d s n) in BS by first [assumption | lia |
        (replace (8 + d + i) with (d + (i + 8)) by lia; rewrite msub_di by lia; lia)].
      rewrite (src_read _ m d s n (i+8)) in BS by first [exact MI1 | lia | assumption].
      right. exists (i + 8). split. lia. split. apply nz_ext. exact NZ. intros k K; apply AN, K.
      split. left. lia. split. apply N.eqb_neq in BS. rewrite BS. reflexivity.
      replace (8 + d + i) with (d + (i + 8)) by lia. apply fin_byte; [exact MI1|lia|lia|reflexivity]. }
    (* 2..7 bytes left: byte loop *)
    { specialize (AN ltac:(assumption)).
      exists (i + 8). do 3 (split; [reflexivity|]).
      split. unfold msub. rewrite (N.mod_small 1), N.Div0.add_mod_idemp_l by reflexivity.
        replace (i + (2^64 - 1) + (n - i)) with ((n - 1) + 1 * 2^64) by lia.
        rewrite N.Div0.mod_add, N.mod_small by lia. reflexivity.
      split. lia. split. apply nz_ext. exact NZ. intros k K; apply AN, K. exact MI1. }
    (* a zero byte in this word *)
    { match goal with H: Hn 8 _ <> 0 |- _ => rename H into H0 end.
      destruct (first_zero _ WL H0) as [j [y [J [Z [L HY]]]]].
      assert (HB: 2^(8*j) * (128 + 256*y) < 2^64)
        by (rewrite <- HY, Hn8; eapply N.le_lt_trans; [apply N.land_le_r|reflexivity]).
      exists i, j, y. split. reflexivity. split. reflexivity.
      split. rewrite HY. reflexivity.
      split. rewrite HY. exact HB.
      split. exact J. split. lia.
      split. apply nz_ext. exact NZ. intros k K. rewrite <- WB by lia. apply L, K.
      split. rewrite <- WB by exact J. exact Z.
      split. exact MI.
      intros k K. rewrite HY. pose proof (hz_mask j y J HB) as HM. cbv zeta in HM. rewrite HM.
      replace (2^(8*j) - 1) with (N.ones (8*j)) by (rewrite N.ones_equiv, N.pred_sub; reflexivity).
      rewrite N.land_comm, byte_land_ones. destruct (k <? j). apply WB, K. reflexivity. }
  }
  (* tzcnt *)
  { destruct PRE as [i [j [y [AX [R9 [CX [CL [J [IN [NZ [Z [MI RB]]]]]]]]]]]].
    destruct (tz_result 64 (s1 R_RCX) ltac:(lia) CL) as [_ TR].
    assert (CNZ: s1 R_RCX <> 0).
      rewrite CX. intro E. apply N.eq_mul_0 in E. destruct E as [E|E]. revert E. apply N.pow_nonzero. discriminate. lia.
    destruct (TR CNZ) as [R64 [RT RL]].
    set (r := fst (N.iter (N.succ 64) (tz_step 64) (0, s1 R_RCX))) in *.
    assert (RV: r = 8*j+7).
      rewrite CX, hz_bits in RT. destruct (N.ltb_spec r (8*j+7)). discriminate.
      destruct (N.eqb_spec r (8*j+7)). assumption.
      exfalso. specialize (RL (8*j+7) ltac:(lia)). rewrite CX, hz_bits, N.ltb_irrefl, N.eqb_refl in RL. discriminate.
    change (N.succ 64) with 65 in r.
    eapply NIStep; [reflexivity|reflexivity|].
    intros c1 s2 x1 XS.
    apply tzcnt64_rcx_exec in XS. cbv zeta in XS. destruct XS as [-> RST].
    rewrite RST, exitof_none. simpl (0xffffffff81ec5a25 + 5). fold r.
    repeat x64_step.
    right. exists (i + j). split. lia. split. exact NZ. split. right. exact Z.
    split. rewrite Z, RV, N.shiftr_div_pow2. change (2^3) with 8.
      replace ((8*j+7)/8) with j by first [apply (N.div_unique _ _ _ 7); lia | symmetry; apply (N.div_unique _ _ _ 7); lia]. rewrite N.eqb_refl. apply N.mod_small. lia.
    apply fin_word; try (exact MI || lia). exact RB. }
  (* byte loop *)
  { destruct PRE as [j [D [S [AX [CX [JL [NZ MI]]]]]]].
    assert (SR: forall k, k < n -> s1 V_MEM64 Ⓑ[s + k] = m Ⓑ[s + k]) by (intros; eapply src_read; eauto; lia).
    assert (MI1: memi (s1 V_MEM64 [Ⓑ d + j := s1 V_MEM64 Ⓑ[s + j]]) m d s (j + 1))
      by (apply cp_byte; [exact MI|lia|apply SR; lia]).
    assert (J1: (1 + j) mod 2^64 = j + 1) by (rewrite N.add_comm; apply N.mod_small; lia).
    assert (NZ1: s1 V_MEM64 Ⓑ[s + j] <> 0 -> nz m s (j + 1))
      by (intro B0; apply nz_ext; [exact NZ|]; intros k K; replace k with 0 by lia; rewrite N.add_0_r, <- SR by lia; exact B0).
    repeat x64_step; rewrite ?J1 in *; bcs.
    (* src[j] = 0 *)
    { match goal with H: s1 V_MEM64 Ⓑ[ s + j ] = 0 |- _ => rename H into B0 end.
      rewrite SR in B0 by lia. right. exists j. split. lia. split. exact NZ. split. right. exact B0.
      split. rewrite B0. reflexivity. apply fin_byte; [exact MI|lia|lia|]. rewrite SR, B0 by lia. reflexivity. }
    (* last byte, src[n-1] = 0 *)
    { match goal with H: s1 V_MEM64 Ⓑ[ s + j ] <> 0 |- _ => specialize (NZ1 H) end.
      match goal with H: context [ _ Ⓑ[ 1 + s + j ] ] |- _ => rename H into BS end.
      replace (1 + s + j) with (s + (j + 1)) in BS by lia.
      rewrite (src_store1 _ d s n) in BS by first [assumption | lia |
        (replace (1 + d + j) with (d + (j + 1)) by lia; rewrite msub_di by lia; lia)].
      rewrite (src_read _ m d s n (j+1)) in BS by first [exact MI1 | lia | assumption].
      right. exists (j + 1). split. lia. split. exact NZ1. split. right. exact BS.
      split. rewrite BS. reflexivity.
      replace (1 + d + j) with (d + (j + 1)) by lia. apply fin_byte; [exact MI1|lia|lia|reflexivity]. }
    (* last byte, src[n-1] <> 0: truncated *)
    { match goal with H: s1 V_MEM64 Ⓑ[ s + j ] <> 0 |- _ => specialize (NZ1 H) end.
      match goal with H: context [ _ Ⓑ[ 1 + s + j ] ] |- _ => rename H into BS end.
      replace (1 + s + j) with (s + (j + 1)) in BS by lia.
      rewrite (src_store1 _ d s n) in BS by first [assumption | lia |
        (replace (1 + d + j) with (d + (j + 1)) by lia; rewrite msub_di by lia; lia)].
      rewrite (src_read _ m d s n (j+1)) in BS by first [exact MI1 | lia | assumption].
      right. exists (j + 1). split. lia. split. exact NZ1. split. left. lia.
      split. apply N.eqb_neq in BS. rewrite BS. reflexivity.
      replace (1 + d + j) with (d + (j + 1)) by lia. apply fin_byte; [exact MI1|lia|lia|reflexivity]. }
    (* next byte *)
    { match goal with H: s1 V_MEM64 Ⓑ[ s + j ] <> 0 |- _ => specialize (NZ1 H) end.
      exists (j + 1). do 4 (split; [reflexivity|]). split. lia. split. exact NZ1. exact MI1. }
  }
Qed.

Theorem strscpy_correct:
  forall prog (SUB: lk_sized_strscpy_amd64 ⊆2 prog)
         s0 t s' x' m d s n
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5990,s0))
         (MDL: models x64typctx s0)
         (D: s0 R_RDI = d) (S: s0 R_RSI = s) (N: s0 R_RDX = n) (MEM: s0 V_MEM64 = m)
         (NL: n <= 2147483647) (NO: ~ overlap 64 d n s n),
  satisfies_all prog (strscpy_invs m d s n) strscpy_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_sized_strscpy_amd64 strscpy_invs strscpy_correct_lift. Qed.
