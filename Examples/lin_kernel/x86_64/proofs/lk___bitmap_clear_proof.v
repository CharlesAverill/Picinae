(* __bitmap_clear -- Clears bits start
   (Linux 6.18.67, lib/bitmap.c, x86_64)

   SEMANTICS
   ---------
   Clears bits start .. start+len-1 of the bitmap at map. The first and last words are
   updated with partial masks; whole words in between are cleared.

   SPECIFICATION (see ../POSTCONDITIONS.md, "__bitmap_clear")
   ----------------------------------------------------
   bitsw s e k is word k (bits 64k..64k+63) of the bit range [s, e). After the call, word k
   of the bitmap is word m map k .& N.lnot (bitsw start (start+len) k) 64 for every k <
   longs (start+len), and every other byte of memory is unchanged (writtenf, lk_bitmap.v).
   Preconditions: len + 64 <= 2^31 (len is a nonnegative int) and 8 * longs (start+len) <
   2^64.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol __bitmap_clear at 0xffffffff81618780 (120 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk___bitmap_clear_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = map, esi = start, edx = len. No return value; memory is the output.
   Proof:
     Loop head 0xffffffff816187b6: k words after the first have been processed, rax points
     at word start/64 + k, rdx is the mask for that word (the partial first-word mask when k
     = 0, otherwise all ones), and memory equals writtenf with start/64 + k words written.
     The tail word and the case of a single partial word are handled after the loop.
   bitmap_clear_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk___bitmap_clear_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem bitmap_clear_nwc: forall s2 s1, lk___bitmap_clear_amd64 s1 = lk___bitmap_clear_amd64 s2.
Proof. reflexivity. Qed.

Theorem bitmap_clear_welltyped: welltyped_prog x64typctx lk___bitmap_clear_amd64.
Proof. exact welltyped. Qed.

Theorem bitmap_clear_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk___bitmap_clear_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* Word k of the bit range [s, e): bits 64k .. 64k+63 of ldiff (ones e) (ones s). *)
Definition bitsw (s e k:N) := ((N.ldiff (N.ones e) (N.ones s)) >> (64*k)) mod 2^64.
Definition clr_wv (m:memory) map s e (k:N) := word m map k .& N.lnot (bitsw s e k) 64.


Lemma ones_bit: forall n a, N.testbit (N.ones n) a = (a <? n).
Proof. intros. destruct (N.ltb_spec a n). apply N.ones_spec_low; lia. apply N.ones_spec_high; lia. Qed.

Lemma bitsw_spec: forall s e k i, N.testbit (bitsw s e k) i = (i <? 64) && ((s <=? 64*k+i) && (64*k+i <? e)).
Proof.
  intros. unfold bitsw. destruct (N.ltb_spec i 64).
    rewrite N.mod_pow2_bits_low by lia. rewrite N.shiftr_spec', N.ldiff_spec, !ones_bit.
    destruct (N.ltb_spec (i+64*k) e), (N.ltb_spec (i+64*k) s), (N.leb_spec s (64*k+i)), (N.ltb_spec (64*k+i) e);
      try reflexivity; lia.
    rewrite N.mod_pow2_bits_high by lia. reflexivity.
Qed.

Ltac bdec := repeat match goal with
  | |- context[?a <? ?b] => destruct (N.ltb_spec a b)
  | |- context[?a <=? ?b] => destruct (N.leb_spec a b) end; cbn; try reflexivity; try lia.

Lemma or_mod64: forall w x, w < 2^64 -> (w .| x) mod 2^64 = w .| x mod 2^64.
Proof.
  intros. apply N.bits_inj. intro i. rewrite N.lor_spec. destruct (N.ltb_spec i 64).
    rewrite !N.mod_pow2_bits_low, N.lor_spec by lia. reflexivity.
    rewrite !N.mod_pow2_bits_high by lia. rewrite <- (N.mod_small w (2^64)) by assumption.
    rewrite N.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma bsw_first: forall s e, 64*(s/64+1) <= e -> (N.ones 64 << s mod 64) mod 2^64 = bitsw s e (s/64).
Proof.
  intros. apply N.bits_inj. intro i. rewrite bitsw_spec.
  pose proof (N.div_mod s 64 ltac:(discriminate)). pose proof (N.mod_lt s 64 ltac:(discriminate)).
  destruct (N.ltb_spec i 64).
    rewrite N.mod_pow2_bits_low by lia. destruct (N.ltb_spec i (s mod 64)).
      rewrite N.shiftl_spec_low by lia. bdec.
      rewrite N.shiftl_spec_high by lia. rewrite ones_bit. bdec.
    rewrite N.mod_pow2_bits_high by lia. bdec.
Qed.

Lemma bsw_mid: forall s e j x, s < 64*j -> 64*(j+1) <= e -> x = N.ones 64 -> x mod 2^64 = bitsw s e j.
Proof.
  intros. subst x. apply N.bits_inj. intro i. rewrite bitsw_spec. destruct (N.ltb_spec i 64).
    rewrite N.mod_pow2_bits_low, ones_bit by lia. bdec.
    rewrite N.mod_pow2_bits_high by lia. bdec.
Qed.

Lemma bsw_tail: forall s e j r, e = 64*j + r -> 0 < r < 64 -> s <= 64*j ->
  (N.ones 64 >> (64 - r)) mod 2^64 = bitsw s e j.
Proof.
  intros. apply N.bits_inj. intro i. rewrite bitsw_spec. destruct (N.ltb_spec i 64).
    rewrite N.mod_pow2_bits_low, N.shiftr_spec', ones_bit by lia. bdec.
    rewrite N.mod_pow2_bits_high by lia. bdec.
Qed.

Lemma bsw_short: forall s len, 0 < len -> s mod 64 + len < 64 ->
  ((N.ones 64 >> (64 - (s mod 64 + len))) .& (N.ones 64 << s mod 64)) mod 2^64 = bitsw s (s+len) (s/64).
Proof.
  intros. apply N.bits_inj. intro i. rewrite bitsw_spec.
  pose proof (N.div_mod s 64 ltac:(discriminate)). pose proof (N.mod_lt s 64 ltac:(discriminate)).
  destruct (N.ltb_spec i 64).
    rewrite N.mod_pow2_bits_low, N.land_spec, N.shiftr_spec', ones_bit by lia.
    destruct (N.ltb_spec i (s mod 64)).
      rewrite N.shiftl_spec_low by lia. bdec.
      rewrite N.shiftl_spec_high, ones_bit by lia. bdec.
    rewrite N.mod_pow2_bits_high by lia. bdec.
Qed.

Lemma bsw_zero: forall s e k, 64*(k+1) <= s -> bitsw s e k = 0.
Proof.
  intros. apply N.bits_inj. intro i. rewrite bitsw_spec, N.bits_0. bdec.
Qed.

Lemma bsw_empty: forall s k, bitsw s s k = 0.
Proof. intros. unfold bitsw. rewrite N.ldiff_diag, N.shiftr_0_l. reflexivity. Qed.

Lemma word_byte: forall (m:memory) p i, i < 8 -> m Ⓑ[p + i] = xbits (m Ⓠ[p]) (8*i) (8*i+8).
Proof.
  intros. assert (E := getmem_setmem_xbits 64 LittleE 1 i (7-i) m p (m Ⓠ[p]) ltac:(lia)).
  replace (i+1+(7-i)) with 8 in E by lia. rewrite setmem_getmem in E. rewrite E. f_equal; lia.
Qed.

Lemma and_lnot_mod: forall w x, w < 2^64 -> (w .& N.lnot x 64) mod 2^64 = w .& N.lnot (x mod 2^64) 64.
Proof.
  intros. apply N.bits_inj. intro i. rewrite N.land_spec. destruct (N.ltb_spec i 64).
    rewrite N.mod_pow2_bits_low, N.land_spec, !N.lnot_spec_low, N.mod_pow2_bits_low by lia. reflexivity.
    rewrite N.mod_pow2_bits_high by lia. rewrite <- (N.mod_small w (2^64)) by assumption.
    rewrite N.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma land_lnot0: forall w, w < 2^64 -> w .& N.lnot 0 64 = w.
Proof.
  intros. apply N.bits_inj. intro i. rewrite N.land_spec. destruct (N.ltb_spec i 64).
    rewrite N.lnot_spec_low, N.bits_0 by lia. destruct (N.testbit w i); reflexivity.
    rewrite N.lnot_spec_high, N.bits_0 by lia. rewrite <- (N.mod_small w (2^64)) by assumption.
    rewrite N.mod_pow2_bits_high by lia. reflexivity.
Qed.

(* Words whose new value is the old value leave memory unchanged. *)
Lemma writtenf_same: forall m dst wv cw a, (forall k, k < cw -> wv k = word m dst k) ->
  writtenf m dst wv cw a = m Ⓑ[a].
Proof.
  intros. unfold writtenf. destruct (N.ltb_spec (msub 64 a dst) (8*cw)); [|reflexivity].
  set (o := msub 64 a dst) in *. rewrite H by (apply N.Div0.div_lt_upper_bound; lia). unfold word.
  rewrite <- word_byte by (apply N.mod_lt; discriminate).
  rewrite <- (getmem_mod_l _ _ _ m a), <- (getmem_mod_l _ _ _ m (_ + _)). f_equal.
  pose proof (N.div_mod o 8 ltac:(discriminate)). subst o. mlia.
Qed.

Lemma bslt: forall off len, off < 64 -> len + 64 <= 2^31 ->
  slt 32 ((((off+len+2^32-64) mod 2^32 >> 0) mod 2^32) .& (((off+len+2^32-64) mod 2^32 >> 0) mod 2^32)) 0 = (off + len <? 64).
Proof.
  intros. rewrite N.shiftr_0_r, N.Div0.mod_mod, N.land_diag. unfold slt, toZ, canonicalZ.
  change (2^Z.pred (Z.of_N 32))%Z with 2147483648%Z. change (2^Z.of_N 32)%Z with 4294967296%Z.
  change (2^32) with 4294967296 in *. change (2^31) with 2147483648 in *.
  destruct (N.ltb_spec (off+len) 64).
    apply Z.ltb_lt. lia.
    apply Z.ltb_ge. lia.
Qed.

Lemma bx: forall r d st ln, r mod 2^32 = st -> d mod 2^32 = ln ->
  (msub 32 (r mod 64) 64 + d) mod 2^32 = (st mod 64 + ln + 2^32 - 64) mod 2^32.
Proof.
  intros. rewrite (r64_mod r st H). rewrite <- N.add_mod_idemp_r, H0 by discriminate. unfold msub.
  change (2^32) with 4294967296. rewrite N.add_mod_idemp_l by discriminate. f_equal. change (64 mod 4294967296) with 64.
  pose proof (N.mod_lt st 64 ltac:(discriminate)). lia.
Qed.

Lemma bshift: forall r d st ln, r mod 2^32 = st -> d mod 2^32 = ln ->
  msub 6 (msub 6 0 r) d = (64 - (st+ln) mod 64) mod 64.
Proof.
  intros. unfold msub. change (2^6) with 64. rewrite (r64_mod r st H), (r64_mod d ln H0).
  pose proof (N.mod_lt st 64 ltac:(discriminate)). pose proof (N.mod_lt ln 64 ltac:(discriminate)). lia.
Qed.

Ltac clr := repeat match goal with
  | H: context[_ mod 2^64] |- _ => clear H | H: context[_ mod 2^32] |- _ => clear H
  | H: context[msub _ _ _] |- _ => clear H end.
Ltac nlia := clr; try change (2^64) with 18446744073709551616 in *; try change (2^32) with 4294967296 in *;
  try change (2^31) with 2147483648 in *; lia.

Definition bitmap_clear_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816187ef => true
  | _ => false
  end | _ => false end.

Definition bitmap_clear_invs (m map start len rsp:N) (t:trace) :=
  let w0 := start / 64 in let off := start mod 64 in let n := (off + len - 64) / 64 in
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81618780 => Some (st V_MEM64 = m /\ st R_RDI = map /\ st R_RSI mod 2^32 = start /\
                            st R_RDX mod 2^32 = len /\ st R_RSP = rsp)
  | 0xffffffff816187b6 => Some (st R_RSP = rsp /\ 64 <= off + len /\ start < 2^32 /\
                            exists k, k <= n /\ st R_RAX = map ⊕ 8*(w0+k) /\ st R_RSI = map ⊕ 8*(w0+n+1) /\
                            st R_RDX = (if k =? 0 then (N.ones 64 << off) mod 2^64 else N.ones 64) /\
                            st R_RCX = start /\ st R_RDI = len /\ st R_R8 = off + len - 64 /\ st R_R9 = n /\
                            forall a, st V_MEM64 Ⓑ[a] = writtenf m map (clr_wv m map start (start+len)) (w0+k) a)
  | 0xffffffff816187ef => Some (st R_RSP = rsp /\
                            forall a, st V_MEM64 Ⓑ[a] = writtenf m map (clr_wv m map start (start+len)) (longs (start+len)) a)
  | _ => None
  end | _ => None end.

Theorem bitmap_clear_correct_lift:
  forall st t st' x' m map start len rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81618780,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (MAP: st R_RDI = map) (ST: st R_RSI mod 2^32 = start) (LEN: st R_RDX mod 2^32 = len)
         (RSP: st R_RSP = rsp) (LENOK: len + 64 <= 2^31) (WL: 8 * longs (start+len) < 2^64),
  satisfies_all lk___bitmap_clear_amd64 (bitmap_clear_invs m map start len rsp) bitmap_clear_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 LENOK WL. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [MAP [ST [LEN RSP]]]].
    assert (SB: start < 2^32) by (rewrite <- ST; apply N.mod_lt; discriminate).
    assert (OFF: start mod 64 < 64) by (apply N.mod_lt; discriminate).
    assert (W0: forall a, m Ⓑ[a] = writtenf m map (clr_wv m map start (start+len)) (start/64) a).
      intro. symmetry. apply writtenf_same. intros k Hk. unfold clr_wv. rewrite bsw_zero by (clear - Hk; lia). apply land_lnot0. unfold word. apply getmem_bound.
    assert (X := bx _ _ _ _ ST LEN). assert (SH := bshift _ _ _ _ ST LEN). assert (R64 := r64_mod _ _ ST).
    repeat x64_step; scan_subst; rewrite ?X, ?SH, ?R64 in *; rewrite bslt in BC by (clear - OFF LENOK; lia);
      rewrite ?LEN, ?ST in *; clear X SH R64 ST LEN; scan_bc; change 18446744073709551615 with (N.ones 64) in *.
    (* len = 0 *)
    split. reflexivity. intro a. symmetry. apply writtenf_same. intros k _. unfold clr_wv.
      rewrite BC0, N.add_0_r, bsw_empty. apply land_lnot0. unfold word. apply getmem_bound.
    (* one partial word *)
    apply N.ltb_lt in BC. split. reflexivity. intro a.
      replace (start >> 6) with (start/64) by (rewrite N.shiftr_div_pow2; reflexivity).
      rewrite <- setmem_mod_r, and_lnot_mod by apply getmem_bound. rewrite word_plus.
      replace ((64 - (start + len) mod 64) mod 64) with (64 - (start mod 64 + len)) by lia.
      rewrite bsw_short by lia.
      change (word m map (start/64) .& N.lnot (bitsw start (start+len) (start/64)) 64) with (clr_wv m map start (start+len) (start/64)).
      rewrite (write_wordf m m map (clr_wv m map start (start+len)) (start/64) _ ltac:(lia) W0 eq_refl).
      replace (longs (start+len)) with (start/64+1) by (unfold longs; lia). reflexivity.
    (* enter the loop *)
    apply N.ltb_ge in BC.
      assert (XE: (start mod 64 + len + 2^32 - 64) mod 2^32 = start mod 64 + len - 64) by
        (change (2^32) with 4294967296 in *; lia).
      rewrite XE. split. reflexivity. split. lia. split. assumption. exists 0.
      split. lia.
      split. rewrite N.shiftr_div_pow2. change (2^6) with 64. f_equal. lia.
      split. rewrite !N.shiftr_div_pow2. change (2^6) with 64. mlia.
      split. reflexivity.
      split. reflexivity. split. reflexivity. split. reflexivity.
      split. rewrite N.shiftr_div_pow2. reflexivity.
      rewrite N.add_0_r. exact W0. }
  { destruct PRE as [RSP [BIG [SB [k [KN [AX [SI [DX [CX [DI [R8 [R9 MI]]]]]]]]]]]].
    assert (OFF: start mod 64 < 64) by (apply N.mod_lt; discriminate).
    assert (LB: 1 + start/64 + (start mod 64 + len - 64)/64 <= longs (start+len)) by (unfold longs; nlia).
    assert (JL: start/64 + k < longs (start+len)) by nlia.
    assert (WLe: 8 * longs (start+len) <= 2^64) by nlia.
    assert (RD := read_wordf _ m map (clr_wv m map start (start+len)) map _ _ _ MI (or_introl eq_refl) (N.le_refl _) JL WLe).
    assert (V: (word m map (start/64+k) .& N.lnot (if k =? 0 then N.ones 64 << start mod 64 else N.ones 64) 64) mod 2^(8*8) =
               clr_wv m map start (start+len) (start/64+k)).
      change (2^(8*8)) with (2^64). unfold clr_wv. rewrite and_lnot_mod by (unfold word; apply getmem_bound). do 2 f_equal.
      destruct (N.eqb_spec k 0).
        subst k. rewrite N.add_0_r. apply bsw_first. nlia.
        apply bsw_mid. nlia. nlia. reflexivity.
    assert (STEP := write_wordf _ m map (clr_wv m map start (start+len)) (start/64+k) _ ltac:(nlia) MI eq_refl).
    assert (SH := bshift start len start len (N.mod_small _ _ SB) (N.mod_small len (2^32) ltac:(nlia))).
    repeat x64_step; scan_subst; scan_bc; change 18446744073709551615 with (N.ones 64) in *;
      rewrite (N.mul_comm 8 (start/64+k)) in *.
    (* exit, no tail word *)
    assert (KE: k = (start mod 64 + len - 64)/64) by
      (rewrite !N.mod_small in BC by nlia; nlia).
      rewrite N.shiftl_mul_pow2 in BC0. change (2^6) with 64 in BC0.
      rewrite N.mod_small, (N.mod_small ((start mod 64 + len - 64)/64*64)) in BC0 by nlia.
      split. reflexivity. intro a. rewrite <- setmem_mod_r, RD, V, STEP.
      replace (longs (start+len)) with (start/64+k+1) by (unfold longs; nlia). reflexivity.
    (* exit, tail word *)
    assert (KE: k = (start mod 64 + len - 64)/64) by
      (rewrite !N.mod_small in BC by nlia; nlia).
      rewrite N.shiftl_mul_pow2 in BC0. change (2^6) with 64 in BC0.
      rewrite N.mod_small, (N.mod_small ((start mod 64 + len - 64)/64*64)) in BC0 by nlia.
      assert (JL2: start/64 + k + 1 < longs (start+len)) by (unfold longs; nlia).
      split. reflexivity. intro a.
      rewrite <- (setmem_mod_r _ _ _ (s1 V_MEM64)), RD, V.
      replace (map + 8 * (1 + start / 64 + (start mod 64 + len - 64) / 64)) with (map + (start/64+k+1)*8) by (f_equal; nlia).
      rewrite (read_wordf _ m map (clr_wv m map start (start+len)) map _ _ _ STEP (or_introl eq_refl) (N.le_refl _) JL2 WLe).
      rewrite SH. rewrite <- (setmem_mod_r _ _ _ _ (map + (start/64+k+1)*8)).
      assert (V2: (word m map (start/64+k+1) .& N.lnot (N.ones 64 >> (64 - (start+len) mod 64) mod 64) 64) mod 2^(8*8) =
                  clr_wv m map start (start+len) (start/64+k+1)).
        change (2^(8*8)) with (2^64). unfold clr_wv. rewrite and_lnot_mod by (unfold word; apply getmem_bound). do 2 f_equal.
        replace ((64 - (start+len) mod 64) mod 64) with (64 - (start+len) mod 64) by nlia.
        apply bsw_tail; nlia.
      rewrite V2, (write_wordf _ m map (clr_wv m map start (start+len)) (start/64+k+1) _ ltac:(nlia) STEP eq_refl).
      replace (longs (start+len)) with (start/64+k+1+1) by (unfold longs; nlia). reflexivity.
    (* next iteration *)
    assert (KN1: k <> (start mod 64 + len - 64)/64) by (intro E; subst k; apply BC; f_equal; nlia).
      split. reflexivity. split. assumption. split. assumption. exists (k+1).
      split. nlia.
      split. (clr; mlia).
      split. reflexivity.
      split. rewrite (proj2 (N.eqb_neq (k+1) 0)) by nlia. reflexivity.
      split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
      intro a. rewrite <- setmem_mod_r, RD, V, STEP, N.add_assoc. reflexivity. }
Qed.

Theorem bitmap_clear_correct:
  forall prog (SUB: lk___bitmap_clear_amd64 ⊆2 prog)
         st t st' x' m map start len rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81618780,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (MAP: st R_RDI = map) (ST: st R_RSI mod 2^32 = start) (LEN: st R_RDX mod 2^32 = len)
         (RSP: st R_RSP = rsp) (LENOK: len + 64 <= 2^31) (WL: 8 * longs (start+len) < 2^64),
  satisfies_all prog (bitmap_clear_invs m map start len rsp) bitmap_clear_exit ((x',st')::t).
Proof. intros. lift_to_prog lk___bitmap_clear_amd64 bitmap_clear_invs bitmap_clear_correct_lift. Qed.
