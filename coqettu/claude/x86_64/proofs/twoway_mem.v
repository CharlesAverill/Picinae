(* twoway_strstr -- memory facts for the calls to memcmp and memchr: the return address and
   memchr's saved register lie in the 16 bytes just below the locals, so the frame, the saved
   registers, the tables and the locals are unaffected.  Written by Claude Opus 5.5
   (claude-opus-5-5) and checked by Rocq. *)

Require Import Picinae_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.twoway_words.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.twoway_inv.
Open Scope N.

(* M' differs from M at most in the 16 bytes below BASE *)
Definition below16 (rsp:N) (M M':memory) := forall b, msub 64 b (BASE rsp ⊖ 16) < 16 \/ M' Ⓑ[b] = M Ⓑ[b].

Lemma below16_q: forall rsp M M' a, rsp < 2^64 -> below16 rsp M M' ->
  16 <= msub 64 a (BASE rsp ⊖ 16) -> msub 64 a (BASE rsp ⊖ 16) <= 2^64 - 8 -> M' Ⓠ[a] = M Ⓠ[a].
Proof.
  intros rsp M M' a RB BL A1 A2. apply getmem_frame_mem. intros b B.
  rewrite <- !(getmem_1 64 LittleE). destruct (BL b) as [H|H]; [|exact H]. exfalso.
  unfold BASE, msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma below16_frame: forall s0 m M M', s0 R_RSP < 2^64 -> stack_frame m M (s0 R_RSP) FR -> below16 (s0 R_RSP) M M' ->
  stack_frame m M' (s0 R_RSP) FR.
Proof.
  intros s0 m M M' RB SF BL b B. destruct (BL b) as [H|H].
  - exfalso. unfold BASE, FR, msub in *. change (2^64) with 18446744073709551616 in *. lia.
  - rewrite H. apply SF, B.
Qed.

Lemma below16_slots: forall s0 M M', s0 R_RSP < 2^64 -> slots s0 M -> below16 (s0 R_RSP) M M' -> slots s0 M'.
Proof.
  intros s0 M M' RB (S1 & S2 & S3 & S4 & S5 & S6) BL. unfold slots.
  rewrite !(below16_q (s0 R_RSP) M M') by (first [exact RB | exact BL | unfold BASE, msub; change (2^64) with 18446744073709551616; mlia]).
  repeat split; assumption.
Qed.

Lemma below16_local: forall s0 M M' o, s0 R_RSP < 2^64 -> below16 (s0 R_RSP) M M' -> o + 8 <= 0x848 ->
  M' Ⓠ[BASE (s0 R_RSP) ⊕ o] = M Ⓠ[BASE (s0 R_RSP) ⊕ o].
Proof.
  intros s0 M M' o RB BL O. apply (below16_q (s0 R_RSP)); try assumption; unfold BASE, msub; mlia.
Qed.

Lemma below16_tbl: forall s0 m M M' n L, s0 R_RSP < 2^64 -> below16 (s0 R_RSP) M M' ->
  tbl m M n (BASE (s0 R_RSP)) L -> tbl m M' n (BASE (s0 R_RSP)) L.
Proof.
  intros s0 m M M' n L RB BL [T1 T2]. split.
  - intros c C. assert (c / 64 < 4) by (apply N.div_lt_upper_bound; lia).
    rewrite (below16_local s0 M M') by (try assumption; lia). apply T1, C.
  - intros j J. assert (X m n j < 256) by apply getmem_bound.
    rewrite (below16_local s0 M M') by (try assumption; lia). apply T2, J.
Qed.

Lemma below16_push: forall rsp (M:memory) v, rsp < 2^64 -> below16 rsp M (M [Ⓠ BASE rsp ⊖ 8 := v]).
Proof.
  intros rsp M v RB b. rewrite byte_setmem_cases by lia.
  destruct (N.ltb_spec (msub 64 b (BASE rsp ⊖ 8)) 8) as [H|H]; [left|right; reflexivity].
  unfold BASE, msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma below16_callee: forall rsp (M M':memory), rsp < 2^64 -> stack_frame M M' (BASE rsp ⊖ 8) 8 -> below16 rsp M M'.
Proof.
  intros rsp M M' RB SF b. destruct (N.le_gt_cases 8 (msub 64 b (msub 64 (BASE rsp ⊖ 8) 8))) as [H|H].
  - right. apply SF, H.
  - left. unfold BASE, msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma below16_trans: forall rsp M1 M2 M3, below16 rsp M1 M2 -> below16 rsp M2 M3 -> below16 rsp M1 M3.
Proof.
  intros rsp M1 M2 M3 B1 B2 b. destruct (B2 b) as [H|H]. left. exact H.
  destruct (B1 b) as [H'|H']. left. exact H'. right. rewrite H. exact H'.
Qed.

(* bytes of the two strings are read from m *)
Lemma below16_byte: forall s0 m M M' a len j, s0 R_RSP < 2^64 -> stack_frame m M (s0 R_RSP) FR ->
  below16 (s0 R_RSP) M M' -> ~ overlap 64 a len (s0 R_RSP ⊖ FR) FR -> j < len -> M' Ⓑ[a + j] = m Ⓑ[a ⊕ j].
Proof.
  intros s0 m M M' a len j RB SF BL NOV J.
  exact (frame_byte m M' _ a len j (below16_frame s0 m M M' RB SF BL) RB NOV J).
Qed.
