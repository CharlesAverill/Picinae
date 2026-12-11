(* __bitmap_replace -- Merge two bitmaps under a mask
   (Linux 6.18.67, lib/bitmap.c, x86_64)

   SEMANTICS
   ---------
   Merge two bitmaps under a mask. __bitmap_replace(dst, old, new, mask, nbits) sets each
   word of dst to (old & ~mask) | (new & mask), for BITS_TO_LONGS(nbits) whole words.

   SPECIFICATION (see ../POSTCONDITIONS.md, "__bitmap_replace")
   ------------------------------------------------------
   Word k of dst becomes rep_wv m old new mask k = (old[k] & ~mask[k]) | (new[k] & mask[k])
   for k < longs n, n = nbits mod 2^32 (unsigned int); every other byte is unchanged
   (writtenf). The compiled ((old ^ new) & mask) ^ old is shown equal to the source form
   (rep_bits). Whole words are written, as in the source.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol __bitmap_replace at 0xffffffff816185f0 (53 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk___bitmap_replace_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = dst, RSI = old, RDX = new, RCX = mask, R8 = nbits, RSP = rsp, memory m. Pre:
   each of old, new and mask is dst itself or disjoint from dst[0, 8 longs n) (src_ok).
   Output: at the RET 0xffffffff81618624, RSP = rsp and memory = writtenf m dst (rep_wv ..)
   (longs n). Callee-saved registers are unchanged.
   Proof:
     invariant at the loop head 0xffffffff81618605: RAX = k < longs n, R8 = longs n, memory
     = writtenf .. k; reads of word k see the original value (read_wordf).
   bitmap_replace_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk___bitmap_replace_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem bitmap_replace_nwc: forall s2 s1, lk___bitmap_replace_amd64 s1 = lk___bitmap_replace_amd64 s2.
Proof. reflexivity. Qed.

Theorem bitmap_replace_welltyped: welltyped_prog x64typctx lk___bitmap_replace_amd64.
Proof. exact welltyped. Qed.

Theorem bitmap_replace_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk___bitmap_replace_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* word k of the result: the old word with the bits selected by mask taken from new *)
Definition rep_wv (m:memory) old new mask (k:N) :=
  (word m old k .& N.lnot (word m mask k) 64) .| (word m new k .& word m mask k).

Lemma rep_bits: forall a b c, a < 2^64 -> N.lxor ((N.lxor a b) .& c) a = (a .& N.lnot c 64) .| (b .& c).
Proof.
  intros a b c A. apply N.bits_inj. intro i.
  rewrite N.lxor_spec, N.land_spec, N.lxor_spec, N.lor_spec, !N.land_spec.
  destruct (N.lt_ge_cases i 64).
    rewrite N.lnot_spec_low by lia. destruct (N.testbit a i), (N.testbit b i), (N.testbit c i); reflexivity.
    rewrite N.lnot_spec_high by lia.
    replace (N.testbit a i) with false by (rewrite <- (N.mod_small a (2^64)) by assumption; symmetry; apply N.mod_pow2_bits_high; lia).
    destruct (N.testbit b i), (N.testbit c i); reflexivity.
Qed.

Lemma word_lt: forall m b k, word m b k < 2^64.
Proof. intros. unfold word. apply getmem_bound. Qed.

Definition bitmap_replace_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81618624 => true
  | _ => false
  end | _ => false end.

Definition bitmap_replace_invs (m dst old new mask n rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff816185f0 => Some (s V_MEM64 = m /\ s R_RDI = dst /\ s R_RSI = old /\ s R_RDX = new /\ s R_RCX = mask /\
                            s R_R8 mod 2^32 = n /\ s R_RSP = rsp)
  | 0xffffffff81618605 => Some (s R_RDI = dst /\ s R_R9 = old /\ s R_R10 = new /\ s R_RCX = mask /\ s R_RSP = rsp /\
                            s R_R8 = longs n /\ n < 2^32 /\
                            exists k, k < longs n /\ s R_RAX = k /\
                            forall a, s V_MEM64 Ⓑ[a] = writtenf m dst (rep_wv m old new mask) k a)
  | 0xffffffff81618624 => Some (s R_RSP = rsp /\
                            forall a, s V_MEM64 Ⓑ[a] = writtenf m dst (rep_wv m old new mask) (longs n) a)
  | _ => None
  end | _ => None end.

Theorem bitmap_replace_correct_lift:
  forall s t s' x' m dst old new mask n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff816185f0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (DST: s R_RDI = dst) (B1: s R_RSI = old) (B2: s R_RDX = new) (B3: s R_RCX = mask)
         (Hn: s R_R8 mod 2^32 = n) (RSP: s R_RSP = rsp)
         (OK1: src_ok dst old (longs n)) (OK2: src_ok dst new (longs n)) (OK3: src_ok dst mask (longs n)),
  satisfies_all lk___bitmap_replace_amd64 (bitmap_replace_invs m dst old new mask n rsp) bitmap_replace_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 OK1 OK2 OK3. rename t1 into t.
  destruct_inv 64 PRE.

  { destruct PRE as [MEM [DST [B1 [B2 [B3 [Hn RSP]]]]]].
    assert (NB: n < 2^32) by (rewrite <- Hn; apply N.mod_lt; discriminate).
    repeat x64_step; scan_subst; rewrite ?Hn in *; scan_bc; rewrite ?longs_shr in *.
      split. reflexivity. rewrite BC. intro a. rewrite writtenf_0. reflexivity.
      scan_refl. exists 0. split. lia. split. reflexivity. intro a. rewrite writtenf_0. reflexivity. }
  { destruct PRE as [DST [B1 [B2 [B3 [RSP [RN [NB [k [KW [AX MI]]]]]]]]]].
    assert (WL := longs_bound n NB).
    assert (RD1 := read_wordf _ _ _ _ _ k k _ MI OK1 (N.le_refl k) KW WL).
    assert (RD2 := read_wordf _ _ _ _ _ k k _ MI OK2 (N.le_refl k) KW WL).
    assert (RD3 := read_wordf _ _ _ _ _ k k _ MI OK3 (N.le_refl k) KW WL).
    assert (V: N.lxor (N.lxor (word m new k) (word m old k) .& word m mask k) (word m old k) = rep_wv m old new mask k).
      unfold rep_wv. rewrite (N.lxor_comm (word m new k) (word m old k)). apply rep_bits, word_lt.
    assert (STEP := write_wordf _ m dst (rep_wv m old new mask) k _ ltac:(lia) MI V).
    repeat x64_step; scan_subst; scan_bc; rewrite ?RD1, ?RD2, ?RD3 in *.
      assert (K1: k + 1 = longs n). rewrite scan_msub1 in BC by lia. lia.
        split. reflexivity. rewrite <- K1. exact STEP.
      assert (K1: k + 1 <> longs n). intro E. apply BC. rewrite scan_msub1 by lia. lia.
        scan_refl. exists (k+1). split. lia. split. rewrite N.add_comm. apply N.mod_small. lia. exact STEP. }
Qed.

Theorem bitmap_replace_correct:
  forall prog (SUB: lk___bitmap_replace_amd64 ⊆2 prog)
         s t s' x' m dst old new mask n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff816185f0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (DST: s R_RDI = dst) (B1: s R_RSI = old) (B2: s R_RDX = new) (B3: s R_RCX = mask)
         (Hn: s R_R8 mod 2^32 = n) (RSP: s R_RSP = rsp)
         (OK1: src_ok dst old (longs n)) (OK2: src_ok dst new (longs n)) (OK3: src_ok dst mask (longs n)),
  satisfies_all prog (bitmap_replace_invs m dst old new mask n rsp) bitmap_replace_exit ((x',s')::t).
Proof. intros. lift_to_prog lk___bitmap_replace_amd64 bitmap_replace_invs bitmap_replace_correct_lift. Qed.
