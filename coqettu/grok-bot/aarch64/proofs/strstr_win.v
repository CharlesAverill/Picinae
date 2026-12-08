(* strstr: window (packed big-endian bytes) arithmetic, memory forms of the
   rev16/rev byte swaps, msub comparisons, and the match/loop facts.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith Lia Bool.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokBytes.
From Grok.lib Require Import GrokBlast.
From Grok.proofs Require Import strstr_defs strstr_lib.
Import ARM8Notations.
Open Scope N.

Lemma lor_shl: ∀ x y k, y < 2^k -> N.lor (N.shiftl x k) y = x * 2^k + y.
Proof.
  intros x y k Y. rewrite lor_plus, N.shiftl_mul_pow2; [reflexivity|].
  apply N.bits_inj_0; intro j. rewrite N.land_spec.
  destruct (N.lt_ge_cases j k).
  - rewrite N.shiftl_spec_low by assumption. reflexivity.
  - rewrite (testbit_ge_bound y k j) by assumption. apply andb_false_r.
Qed.

Lemma lor_byte_any: ∀ b x, b < 256 -> x mod 2^8 = 0 -> N.lor b x = x + b.
Proof.
  intros b x B X.
  assert (H: x = (x / 2^8) * 2^8). { pose proof (N.div_mod x (2^8)) as D. rewrite X in D. lia. }
  rewrite H, N.lor_comm. rewrite <- (N.shiftl_mul_pow2 (x / 2^8) 8) at 1.
  rewrite lor_shl by (change (2^8) with 256; lia). reflexivity.
Qed.

Lemma lor_byte1: ∀ b x, b < 256 -> N.lor b (x * 2^8) = x * 2^8 + b.
Proof. intros. apply lor_byte_any. assumption. apply N.mod_mul. discriminate. Qed.

Lemma lor_byte2: ∀ b x y, b < 256 -> N.lor b (x * 2^16 + y * 2^8) = x * 2^16 + y * 2^8 + b.
Proof.
  intros. apply lor_byte_any. assumption.
  replace (x * 2^16 + y * 2^8) with ((x * 2^8 + y) * 2^8) by lia. apply N.mod_mul. discriminate.
Qed.

Lemma gm2: ∀ m a, m Ⓦ[a] = N.lor (N.shiftl (m Ⓑ[a+1]) 8) (m Ⓑ[a]).
Proof. intros. change (m Ⓦ[a]) with (getmem 64 LittleE (1+1) m a). rewrite (getmem_split 64 LittleE 1 1 m a). reflexivity. Qed.

Lemma gm3: ∀ m a, getmem 64 LittleE 3 m a = N.lor (N.shiftl (m Ⓑ[a+2]) 16) (m Ⓦ[a]).
Proof. intros. change (getmem 64 LittleE 3 m a) with (getmem 64 LittleE (2+1) m a). rewrite (getmem_split 64 LittleE 2 1 m a). reflexivity. Qed.

Lemma gm4: ∀ m a, m Ⓓ[a] = N.lor (N.shiftl (m Ⓑ[a+3]) 24) (getmem 64 LittleE 3 m a).
Proof. intros. change (m Ⓓ[a]) with (getmem 64 LittleE (3+1) m a). rewrite (getmem_split 64 LittleE 3 1 m a). reflexivity. Qed.

Lemma rev16_b: ∀ b0 b1, b0 < 256 -> b1 < 256 ->
  N.lor (N.shiftr (N.land (N.lor (N.shiftl b1 8) b0) 65280) 8) (N.shiftl b0 8) = N.lor (N.shiftl b0 8) b1.
Proof. intros. bitblast. Qed.

Lemma rev32_b: ∀ b0 b1 b2 b3, b0 < 256 -> b1 < 256 -> b2 < 256 -> b3 < 256 ->
  N.lor (N.shiftr (N.lor (N.shiftr (N.land (N.lor (N.shiftl b3 24) (N.lor (N.shiftl b2 16) (N.lor (N.shiftl b1 8) b0))) 4278255360) 8)
                         (N.shiftl (N.land (N.lor (N.shiftl b2 16) (N.lor (N.shiftl b1 8) b0)) 16711935) 8)) 16)
        (N.shiftl (N.lor (N.shiftr (N.land (N.lor (N.shiftl b1 8) b0) 65280) 8) (N.shiftl b0 8)) 16)
  = N.lor (N.shiftl (N.lor (N.shiftl (N.lor (N.shiftl b0 8) b1) 8) b2) 8) b3.
Proof. intros. bitblast. Qed.

Lemma win2_mem: ∀ m a, (m Ⓦ[a] .& 65280) >> 8 .| m Ⓑ[a] << 8 = m Ⓑ[a] * 2^8 + m Ⓑ[1 + a].
Proof.
  intros. rewrite gm2, rev16_b by apply byte_lt.
  rewrite lor_shl by apply byte_lt. rewrite (N.add_comm 1 a). reflexivity.
Qed.

Lemma win3_b: ∀ b0 b1 b2, b0 < 256 -> b1 < 256 -> b2 < 256 ->
  N.lor (N.lor (N.shiftl b1 16) (N.shiftl b0 24)) (N.shiftl b2 8) =
  N.shiftl (N.lor (N.shiftl (N.lor (N.shiftl b0 8) b1) 8) b2) 8.
Proof. intros. bitblast. Qed.

Lemma win3_mem: ∀ m a, m Ⓑ[1 + a] << 16 .| m Ⓑ[a] << 24 .| m Ⓑ[2 + a] << 8 =
  m Ⓑ[a] * 2^24 + m Ⓑ[1 + a] * 2^16 + m Ⓑ[2 + a] * 2^8.
Proof.
  intros. rewrite win3_b by apply byte_lt.
  rewrite !lor_shl by apply byte_lt. rewrite N.shiftl_mul_pow2. lia.
Qed.

Lemma win4_mem: ∀ m a,
  ((m Ⓓ[a] .& 4278255360) >> 8 .| (getmem 64 LittleE 3 m a .& 16711935) << 8) >> 16
  .| ((m Ⓦ[a] .& 65280) >> 8 .| m Ⓑ[a] << 8) << 16 =
  m Ⓑ[a] * 2^24 + m Ⓑ[1 + a] * 2^16 + m Ⓑ[2 + a] * 2^8 + m Ⓑ[3 + a].
Proof.
  intros. rewrite gm4, gm3, gm2.
  rewrite rev32_b by apply byte_lt.
  rewrite !lor_shl by apply byte_lt.
  rewrite (N.add_comm 1 a), (N.add_comm 2 a), (N.add_comm 3 a). lia.
Qed.

(* msub comparisons *)
Lemma msub_eqb: ∀ x y d, x < 2^32 -> y + d < 2^32 -> (msub 32 x y =? d) = (x =? y + d).
Proof.
  intros x y d X Y. unfold msub. change (2^32) with 4294967296 in *.
  rewrite (N.mod_small y) by lia.
  destruct (N.le_gt_cases y x).
  - replace (x + (4294967296 - y)) with ((x - y) + 1 * 4294967296) by lia.
    rewrite N.mod_add, N.mod_small by lia.
    destruct (N.eqb_spec (x - y) d), (N.eqb_spec x (y + d)); first [reflexivity | exfalso; lia].
  - rewrite N.mod_small by lia.
    destruct (N.eqb_spec (x + (4294967296 - y)) d), (N.eqb_spec x (y + d)); first [reflexivity | exfalso; lia].
Qed.

Lemma byte_idx: ∀ m a b, a = b -> m Ⓑ[a] = m Ⓑ[b].
Proof. intros. subst. reflexivity. Qed.

(* agreement extends to any byte preceded by non-nul bytes *)
Lemma ag_hz: ∀ (m mem:memory) h hl j, (∀ i, i <= hl -> m Ⓑ[h + i] = mem Ⓑ[h + i]) -> slen mem h hl ->
  (∀ i, i < j -> mem Ⓑ[h + i] ≠ 0) -> m Ⓑ[h + j] = mem Ⓑ[h + j] /\ j <= hl.
Proof.
  intros m mem h hl j AG [_ Z] NZ.
  assert (J: j <= hl). { destruct (N.le_gt_cases j hl) as [H|H]; [exact H|]. exfalso. exact (NZ hl H Z). }
  split; [apply AG; exact J | exact J].
Qed.

(* loop facts *)
Section Loop.
  Variables (sp mem raddr x29 h n hl nl : N).
  Hypotheses (HL: slen mem h hl) (NL: slen mem n nl) (NL1: 1 <= nl).

  Lemma loop_adv: ∀ m i, ss_loop sp mem raddr x29 h n hl nl m i ->
    mem Ⓑ[h + (i + nl - 1)] ≠ 0 -> ¬ matchat mem h n nl i -> ss_loop sp mem raddr x29 h n hl nl m (i + 1).
  Proof.
    intros m i (LB & NF & NM & AG) NZ M.
    assert (NF': nilfree mem h (i + 1 + nl - 1)).
    { intros j J. destruct (N.lt_ge_cases j (i + nl - 1)). apply NF; assumption.
      replace j with (i + nl - 1) by lia. exact NZ. }
    pose proof (nilfree_slen_ge _ _ _ _ HL NF').
    split; [lia|]. split; [exact NF'|]. split; [|exact AG].
    intros i' I. destruct (N.lt_ge_cases i' i). apply NM; assumption. replace i' with i by lia. exact M.
  Qed.

  Lemma loop_end: ∀ m i, ss_loop sp mem raddr x29 h n hl nl m i ->
    mem Ⓑ[h + (i + nl - 1)] = 0 -> ∀ i', i' + nl <= hl -> ¬ matchat mem h n nl i'.
  Proof.
    intros m i (LB & NF & NM & AG) Z i' I'.
    assert (E: i + nl - 1 = hl).
    { destruct HL as [HN HZ]. destruct (N.lt_trichotomy (i + nl - 1) hl) as [H|[H|H]]; [|exact H|].
      - exfalso. exact (HN _ H Z).
      - exfalso. exact (NF _ H HZ). }
    apply NM. lia.
  Qed.

  Lemma loop_found: ∀ m i, ss_loop sp mem raddr x29 h n hl nl m i -> matchat mem h n nl i ->
    i + nl <= hl.
  Proof.
    intros m i (LB & NF & NM & AG) M.
    assert (NF': nilfree mem h (i + nl)).
    { intros j J. destruct (N.lt_ge_cases j (i + nl - 1)). apply NF; assumption.
      replace j with (h + i + (nl - 1) - h - 0) in * by lia.
      intro Z. assert (B: mem Ⓑ[h + i + (nl - 1)] = mem Ⓑ[n + (nl - 1)]) by (apply M; lia).
      destruct NL as [NN _]. apply (NN (nl - 1)). lia. rewrite <- B.
      replace (h + i + (nl - 1)) with (h + (h + i + (nl - 1) - h - 0)) by lia. exact Z. }
    exact (nilfree_slen_ge _ _ _ _ HL NF').
  Qed.
End Loop.

Lemma match2: ∀ mem h n i, mem Ⓑ[h + i] = mem Ⓑ[n] -> mem Ⓑ[1 + h + i] = mem Ⓑ[1 + n] -> matchat mem h n 2 i.
Proof.
  intros mem h n i E0 E1 j J.
  assert (j = 0 \/ j = 1) as [->| ->] by lia.
  - rewrite !N.add_0_r. exact E0.
  - rewrite (N.add_comm n 1), <- E1. apply byte_idx. lia.
Qed.

Lemma match3: ∀ mem h n i, mem Ⓑ[h + i] = mem Ⓑ[n] -> mem Ⓑ[1 + h + i] = mem Ⓑ[1 + n] ->
  mem Ⓑ[2 + h + i] = mem Ⓑ[2 + n] -> matchat mem h n 3 i.
Proof.
  intros mem h n i E0 E1 E2 j J.
  assert (j = 0 \/ j = 1 \/ j = 2) as [->|[->| ->]] by lia.
  - rewrite !N.add_0_r. exact E0.
  - rewrite (N.add_comm n 1), <- E1. apply byte_idx. lia.
  - rewrite (N.add_comm n 2), <- E2. apply byte_idx. lia.
Qed.

Lemma match4: ∀ mem h n i, mem Ⓑ[h + i] = mem Ⓑ[n] -> mem Ⓑ[1 + h + i] = mem Ⓑ[1 + n] ->
  mem Ⓑ[2 + h + i] = mem Ⓑ[2 + n] -> mem Ⓑ[3 + h + i] = mem Ⓑ[3 + n] -> matchat mem h n 4 i.
Proof.
  intros mem h n i E0 E1 E2 E3 j J.
  assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as [->|[->|[->| ->]]] by lia.
  - rewrite !N.add_0_r. exact E0.
  - rewrite (N.add_comm n 1), <- E1. apply byte_idx. lia.
  - rewrite (N.add_comm n 2), <- E2. apply byte_idx. lia.
  - rewrite (N.add_comm n 3), <- E3. apply byte_idx. lia.
Qed.

Lemma match_inv: ∀ mem h n nl i j, matchat mem h n nl i -> j < nl -> mem Ⓑ[j + h + i] = mem Ⓑ[j + n].
Proof.
  intros mem h n nl i j M J. rewrite (byte_idx mem (j + h + i) (h + i + j)) by lia.
  rewrite (N.add_comm j n). apply M. exact J.
Qed.

Lemma msub32_lt: ∀ x y, msub 32 x y < 2^32.
Proof. intros. unfold msub. apply N.mod_lt. discriminate. Qed.

Lemma msub2_eqb: ∀ x y1 y2 d, x < 2^32 -> y1 + (y2 + d) < 2^32 ->
  (msub 32 (msub 32 x y1) y2 =? d) = (x =? y1 + (y2 + d)).
Proof.
  intros. rewrite msub_eqb by (apply msub32_lt || lia). apply msub_eqb; lia.
Qed.

Lemma msub3_eqb: ∀ x y1 y2 y3 d, x < 2^32 -> y1 + (y2 + (y3 + d)) < 2^32 ->
  (msub 32 (msub 32 (msub 32 x y1) y2) y3 =? d) = (x =? y1 + (y2 + (y3 + d))).
Proof.
  intros. rewrite msub_eqb by (apply msub32_lt || lia). apply msub2_eqb; lia.
Qed.

Ltac bb := repeat match goal with |- context [getmem 64 LittleE 1 ?m ?a] =>
  lazymatch goal with _: getmem 64 LittleE 1 m a < 256 |- _ => fail | _ => pose proof (byte_lt m a) end end.
Ltac bbh := repeat match goal with H: context [getmem 64 LittleE 1 ?m ?a] |- _ =>
  lazymatch goal with _: getmem 64 LittleE 1 m a < 256 |- _ => fail | _ => pose proof (byte_lt m a) end end.

(* translating bytes read after the call, and string-end facts *)
Lemma tr_n: ∀ (m' mem:memory) n nl j, (∀ i, i <= nl -> m' Ⓑ[n + i] = mem Ⓑ[n + i]) -> j <= nl ->
  m' Ⓑ[j + n] = mem Ⓑ[j + n].
Proof. intros m' mem n nl j A J. rewrite (N.add_comm j n). apply A. exact J. Qed.

Lemma tr_h: ∀ (m' mem:memory) h hl k j, (∀ i, i <= hl -> m' Ⓑ[h + i] = mem Ⓑ[h + i]) -> k + j <= hl ->
  m' Ⓑ[j + h + k] = mem Ⓑ[j + h + k].
Proof.
  intros m' mem h hl k j A J.
  rewrite (byte_idx m' (j + h + k) (h + (k + j))) by lia. rewrite (byte_idx mem (j + h + k) (h + (k + j))) by lia.
  apply A. exact J.
Qed.

Lemma nz_lt: ∀ mem p l j, slen mem p l -> j <= l -> mem Ⓑ[j + p] ≠ 0 -> j < l.
Proof.
  intros mem p l j [_ Z] J NZ. destruct (N.eq_dec j l) as [->|]; [|lia].
  exfalso. apply NZ. rewrite N.add_comm. exact Z.
Qed.

Lemma nz_lt_h: ∀ mem h hl k j, slen mem h hl -> k + j <= hl -> mem Ⓑ[j + h + k] ≠ 0 -> k + j < hl.
Proof.
  intros mem h hl k j [_ Z] J NZ. destruct (N.eq_dec (k + j) hl) as [E|]; [|lia].
  exfalso. apply NZ. rewrite (byte_idx mem (j + h + k) (h + hl)) by lia. exact Z.
Qed.

Lemma z_eq_n: ∀ mem p l j, slen mem p l -> j <= l -> mem Ⓑ[j + p] = 0 -> j = l.
Proof.
  intros mem p l j [NF _] J Z. destruct (N.eq_dec j l) as [|NE]; [assumption|].
  exfalso. apply (NF j). lia. rewrite N.add_comm. exact Z.
Qed.

Lemma z_hl: ∀ mem h hl k j, slen mem h hl -> k + j <= hl -> mem Ⓑ[j + h + k] = 0 -> k + j = hl.
Proof.
  intros mem h hl k j [NF _] J Z. destruct (N.eq_dec (k + j) hl) as [|NE]; [assumption|].
  exfalso. apply (NF (k + j)). lia. rewrite (byte_idx mem (h + (k + j)) (j + h + k)) by lia. exact Z.
Qed.
