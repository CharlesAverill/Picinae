(* strstr -- arithmetic of the 2-, 3- and 4-byte windows and memory reads (for strstr_proof.v).
   Written by Claude Opus 5.5 (claude-opus-5-5) and checked by Rocq. *)
Require Import Picinae_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_compose CoqEtTu.proofs.strlen_proof
               CoqEtTu.proofs.twoway_inv CoqEtTu.proofs.strstr_inv.
Open Scope N.

Lemma lor_low8: forall A b, b < 2^8 -> (A * 2^8) .| b = A * 2^8 + b.
Proof.
  intros A b B. apply lor_plus. apply N.bits_inj. intro i. rewrite N.land_spec, N.bits_0.
  destruct (N.lt_ge_cases i 8) as [I|I].
  - rewrite N.mul_pow2_bits_low by exact I. reflexivity.
  - destruct b as [|pb]. rewrite N.bits_0. apply Bool.andb_false_r.
    rewrite (N.bits_above_log2 (N.pos pb) i). apply Bool.andb_false_r.
    apply N.lt_le_trans with 8; [|exact I]. apply N.log2_lt_pow2; [reflexivity|exact B].
Qed.

Lemma win16: forall R b, b < 2^8 -> ((R << 8) .| b) mod 2^16 = (R mod 2^8) * 2^8 + b.
Proof.
  intros R b B. rewrite N.shiftl_mul_pow2, lor_low8 by exact B.
  change (2^16) with 65536 in *. change (2^8) with 256 in *. lia.
Qed.

Lemma win24: forall W b, b < 2^8 -> W mod 2^8 = 0 -> (((W .| b) << 8) mod 2^32) = ((W / 2^8) mod 2^16) * 2^16 + b * 2^8.
Proof.
  intros W b B W0. replace W with ((W / 2^8) * 2^8) at 1 by (rewrite (N.div_mod W (2^8)) at 2 by discriminate; lia).
  rewrite lor_low8 by exact B. rewrite N.shiftl_mul_pow2.
  change (2^32) with 4294967296. change (2^16) with 65536 in *. change (2^8) with 256 in *. lia.
Qed.

Lemma win32: forall W b, b < 2^8 -> (W << 8) mod 2^32 .| b = (W mod 2^24) * 2^8 + b.
Proof.
  intros W b B. rewrite N.shiftl_mul_pow2.
  replace ((W * 2^8) mod 2^32) with ((W mod 2^24) * 2^8) by
    (change (2^32) with 4294967296; change (2^24) with 16777216; change (2^8) with 256; lia).
  apply lor_low8, B.
Qed.

Lemma ss_byte: forall s0 m h n Lh Ln (M:memory) j a, stack_frame m M (s0 R_RSP) FR -> s0 R_RSP < 2^64 ->
  ss_ok m h n Lh Ln (s0 R_RSP) -> j <= Lh + (Ln .| 63) -> a mod 2^64 = (h + j) mod 2^64 -> M Ⓑ[a] = Y m h j.
Proof.
  intros s0 m h n Lh Ln M j a SF RB OK J A. rewrite <- getmem_mod_l, A, getmem_mod_l.
  destruct OK as (_ & _ & _ & _ & _ & _ & OVh & _). exact (frame_byte m M _ h _ j SF RB OVh ltac:(lia)).
Qed.

Lemma ss_nbyte: forall s0 m h n Lh Ln (M:memory) j a, stack_frame m M (s0 R_RSP) FR -> s0 R_RSP < 2^64 ->
  ss_ok m h n Lh Ln (s0 R_RSP) -> j <= Ln -> a mod 2^64 = (n + j) mod 2^64 -> M Ⓑ[a] = X m n j.
Proof.
  intros s0 m h n Lh Ln M j a SF RB OK J A. rewrite <- getmem_mod_l, A, getmem_mod_l.
  destruct OK as (_ & _ & _ & _ & _ & _ & _ & OVn). exact (frame_byte m M _ n _ j SF RB OVn ltac:(lia)).
Qed.

(* ---- the needle/haystack windows built by ROL and BSWAP ---- *)
Require Import CoqEtTu.lib.x64_bitrefl.

Lemma gm_succ: forall (M:memory) a len, getmem 64 LittleE (1 + len) M a = M Ⓑ[a] .| getmem 64 LittleE len M (1 + a) << 8.
Proof.
  intros. rewrite (getmem_split 64 LittleE 1 len). unfold cbits. rewrite N.lor_comm. f_equal. rewrite N.add_comm. reflexivity.
Qed.

Lemma gm2: forall (M:memory) a, M Ⓦ[a] = M Ⓑ[a] .| M Ⓑ[1 + a] << 8.
Proof. intros. change 2 with (1 + 1). rewrite gm_succ. reflexivity. Qed.

Lemma gm3: forall (M:memory) a, getmem 64 LittleE 3 M a = M Ⓑ[a] .| (M Ⓑ[1 + a] .| M Ⓑ[2 + a] << 8) << 8.
Proof. intros. change 3 with (1 + 2). rewrite gm_succ, gm2, N.add_assoc. reflexivity. Qed.

Lemma gm4: forall (M:memory) a, M Ⓓ[a] = M Ⓑ[a] .| (M Ⓑ[1 + a] .| (M Ⓑ[2 + a] .| M Ⓑ[3 + a] << 8) << 8) << 8.
Proof. intros. change 4 with (1 + 3). rewrite gm_succ, gm3, !N.add_assoc. reflexivity. Qed.

Lemma sum8: forall A b, b < 2^8 -> (A << 8) .| b = A * 2^8 + b.
Proof. intros A b B. rewrite N.shiftl_mul_pow2. apply lor_low8, B. Qed.

Lemma rol16_gen: forall b0 b1 mask, b0 < 2^8 -> b1 < 2^8 -> mask mod 2^16 = 0 ->
  b0 << 8 .| (b0 .| b1 << 8) >> 8 .| (b0 .| b1 << 8) .& mask = b0 * 2^8 + b1.
Proof.
  intros b0 b1 mask B0 B1 MK. rewrite <- sum8 by exact B1.
  rewrite <- (N.mod_small b0 (2^8)), <- (N.mod_small b1 (2^8)) by assumption.
  replace mask with ((mask >> 16) << 16) by (rewrite N.shiftl_mul_pow2, N.shiftr_div_pow2;
    pose proof (N.div_mod mask (2^16) ltac:(discriminate)); lia).
  bitrefl_eq.
Qed.

Lemma rol16: forall (M:memory) a,
  M Ⓑ[a] << 8 .| M Ⓦ[a] >> 8 .| M Ⓦ[a] .& 4294901760 = M Ⓑ[a] * 2^8 + M Ⓑ[1 + a].
Proof. intros. rewrite gm2. apply rol16_gen; [apply getmem_bound | apply getmem_bound | reflexivity]. Qed.

Lemma rol16q: forall (M:memory) a,
  M Ⓑ[a] << 8 .| M Ⓦ[a] >> 8 .| M Ⓦ[a] .& 18446744073709486080 = M Ⓑ[a] * 2^8 + M Ⓑ[1 + a].
Proof. intros. rewrite gm2. apply rol16_gen; [apply getmem_bound | apply getmem_bound | reflexivity]. Qed.

(* the 3-byte window, bytes b1, b2, b0 in the order the code ORs them *)
Lemma or3: forall b0 b1 b2, b0 < 2^8 -> b1 < 2^8 -> b2 < 2^8 ->
  b1 << 16 .| b2 << 8 .| b0 << 24 = b0 * 2^24 + b1 * 2^16 + b2 * 2^8.
Proof.
  intros b0 b1 b2 B0 B1 B2.
  rewrite <- (N.mod_small b0 (2^8)), <- (N.mod_small b1 (2^8)), <- (N.mod_small b2 (2^8)) by assumption.
  transitivity ((((b0 mod 2^8) << 8 .| b1 mod 2^8) << 8 .| b2 mod 2^8) << 8). bitrefl_eq.
  rewrite N.shiftl_mul_pow2, !sum8 by (apply N.mod_lt; discriminate).
  change (2^24) with 16777216. change (2^16) with 65536. change (2^8) with 256. lia.
Qed.

Lemma bswap4_gen: forall b0 b1 b2 b3, b0 < 2^8 -> b1 < 2^8 -> b2 < 2^8 -> b3 < 2^8 ->
  ((b0 .| (b1 .| (b2 .| b3 << 8) << 8) << 8) .& 4278190080) >> 24 .| ((b0 .| (b1 .| b2 << 8) << 8) .& 16711680) >> 8
  .| ((b0 .| b1 << 8) .& 65280) << 8 .| b0 << 24 = b0 * 2^24 + b1 * 2^16 + b2 * 2^8 + b3.
Proof.
  intros b0 b1 b2 b3 B0 B1 B2 B3.
  rewrite <- (N.mod_small b0 (2^8)), <- (N.mod_small b1 (2^8)), <- (N.mod_small b2 (2^8)), <- (N.mod_small b3 (2^8))
    by assumption.
  transitivity ((((b0 mod 2^8) << 8 .| b1 mod 2^8) << 8 .| b2 mod 2^8) << 8 .| b3 mod 2^8). bitrefl_eq.
  rewrite !sum8 by (apply N.mod_lt; discriminate).
  change (2^24) with 16777216. change (2^16) with 65536. change (2^8) with 256. lia.
Qed.

(* BSWAP of a 32-bit load: the big-endian value of the four bytes *)
Lemma bswap4: forall (M:memory) a,
  (M Ⓓ[a] .& 4278190080) >> 24 .| (getmem 64 LittleE 3 M a .& 16711680) >> 8 .| (M Ⓦ[a] .& 65280) << 8 .| M Ⓑ[a] << 24 =
  M Ⓑ[a] * 2^24 + M Ⓑ[1 + a] * 2^16 + M Ⓑ[2 + a] * 2^8 + M Ⓑ[3 + a].
Proof. intros. rewrite gm4, gm3, gm2. apply bswap4_gen; apply getmem_bound. Qed.

Lemma rol16m: forall (M:memory) a, M Ⓑ[a] << 8 .| M Ⓦ[a] >> 8 = M Ⓑ[a] * 2^8 + M Ⓑ[1 + a].
Proof.
  intros. rewrite gm2. pose proof (getmem_bound 64 LittleE 1 M a) as B0. pose proof (getmem_bound 64 LittleE 1 M (1 + a)) as B1.
  change (2^(8*1)) with (2^8) in B0, B1. set (b0 := M Ⓑ[a]) in *. set (b1 := M Ⓑ[1 + a]) in *.
  rewrite <- sum8 by exact B1. rewrite <- (N.mod_small b0 (2^8)), <- (N.mod_small b1 (2^8)) by assumption. bitrefl_eq.
Qed.
