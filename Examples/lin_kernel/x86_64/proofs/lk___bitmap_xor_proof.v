(* __bitmap_xor -- Word-wise bitmap xor
   (Linux 6.18.67, lib/bitmap.c, x86_64)

   SEMANTICS
   ---------
   Word-wise bitmap xor. __bitmap_xor writes dst[k] = src1[k] ^ src2[k] for each of the
   BITS_TO_LONGS(nbits) words, whole words included (bits past nbits in the last word are
   computed too).

   SPECIFICATION (see ../POSTCONDITIONS.md, "__bitmap_xor")
   --------------------------------------------------
   At the RET: with n = nbits mod 2^32 and W = longs n = (n + 63) / 64, the final memory is
   writtenf m dst wv W: the 8-byte little-endian word k < W at dst is wv k = the operation
   on the original source words, and every byte outside dst[0, 8W) is unchanged
   (lk_bitmap.v).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol __bitmap_xor at 0xffffffff81618550 (36 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk___bitmap_xor_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = dst, RSI = src1, RDX = src2, RCX = nbits (unsigned int: only the low 32 bits
   are used), RSP = rsp, memory m. Precondition src_ok for each source: it is dst itself
   (in-place) or does not overlap dst[0, 8W). Output: RSP = rsp and the memory above at the
   RET. The callee-saved registers are unchanged.
   Proof:
     invariant at the word loop (RAX = k < W, first k words written); a
     source word not yet overwritten still holds its original value (read_wordf) and each
     store extends the written prefix (write_wordf).
   bitmap_xor_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk___bitmap_xor_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem bitmap_xor_nwc: forall s2 s1, lk___bitmap_xor_amd64 s1 = lk___bitmap_xor_amd64 s2.
Proof. reflexivity. Qed.

Theorem bitmap_xor_welltyped: welltyped_prog x64typctx lk___bitmap_xor_amd64.
Proof. exact welltyped. Qed.

Theorem bitmap_xor_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk___bitmap_xor_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* word k of the result *)
Definition xor_wv (m:memory) b1 b2 (k:N) := N.lxor (word m b1 k) (word m b2 k).

Definition bitmap_xor_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81618573 => true
  | _ => false
  end | _ => false end.

Definition bitmap_xor_invs (m dst b1 b2 n rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81618550 => Some (s V_MEM64 = m /\ s R_RDI = dst /\ s R_RSI = b1 /\ s R_RDX = b2 /\
                            s R_RCX mod 2^32 = n /\ s R_RSP = rsp)
  | 0xffffffff8161855e => Some (s R_RDI = dst /\ s R_RSI = b1 /\ s R_RDX = b2 /\ s R_RSP = rsp /\ s R_RCX = longs n /\ n < 2^32 /\
                            exists k, k < longs n /\ s R_RAX = k /\
                            forall a, s V_MEM64 Ⓑ[a] = writtenf m dst (xor_wv m b1 b2) k a)
  | 0xffffffff81618573 => Some (s R_RSP = rsp /\
                            forall a, s V_MEM64 Ⓑ[a] = writtenf m dst (xor_wv m b1 b2) (longs n) a)
  | _ => None
  end | _ => None end.

Theorem bitmap_xor_correct_lift:
  forall s t s' x' m dst b1 b2 n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81618550,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (DST: s R_RDI = dst) (B1: s R_RSI = b1) (B2: s R_RDX = b2)
         (Hn: s R_RCX mod 2^32 = n) (RSP: s R_RSP = rsp)
         (OK1: src_ok dst b1 (longs n)) (OK2: src_ok dst b2 (longs n)),
  satisfies_all lk___bitmap_xor_amd64 (bitmap_xor_invs m dst b1 b2 n rsp) bitmap_xor_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 OK1 OK2. rename t1 into t.
  destruct_inv 64 PRE.

  { destruct PRE as [MEM [DST [B1 [B2 [Hn RSP]]]]].
    assert (NB: n < 2^32) by (rewrite <- Hn; apply N.mod_lt; discriminate).
    repeat x64_step; scan_subst; rewrite ?Hn in *; scan_bc; rewrite ?longs_shr in *.
      split. reflexivity. rewrite BC. intro a. rewrite writtenf_0. reflexivity.
      scan_refl. exists 0. split. lia. split. reflexivity. intro a. rewrite writtenf_0. reflexivity. }
  { destruct PRE as [DST [B1 [B2 [RSP [RN [NB [k [KW [AX MI]]]]]]]]].
    assert (WL := longs_bound n NB).
  assert (RD1 := read_wordf _ _ _ _ _ k k _ MI OK1 (N.le_refl k) KW WL).
  assert (RD2 := read_wordf _ _ _ _ _ k k _ MI OK2 (N.le_refl k) KW WL).
    assert (STEP := write_wordf _ m dst (xor_wv m b1 b2) k _ ltac:(lia) MI eq_refl).
    repeat x64_step; scan_subst; scan_bc; rewrite ?RD1, ?RD2 in *.
      assert (K1: k + 1 = longs n). rewrite scan_msub1 in BC by lia. lia.
        split. reflexivity. rewrite <- K1. exact STEP.
      assert (K1: k + 1 <> longs n). intro E. apply BC. rewrite scan_msub1 by lia. lia.
        scan_refl. exists (k+1). split. lia. split. rewrite N.add_comm. apply N.mod_small. lia. exact STEP. }
Qed.

Theorem bitmap_xor_correct:
  forall prog (SUB: lk___bitmap_xor_amd64 ⊆2 prog)
         s t s' x' m dst b1 b2 n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81618550,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (DST: s R_RDI = dst) (B1: s R_RSI = b1) (B2: s R_RDX = b2)
         (Hn: s R_RCX mod 2^32 = n) (RSP: s R_RSP = rsp)
         (OK1: src_ok dst b1 (longs n)) (OK2: src_ok dst b2 (longs n)),
  satisfies_all prog (bitmap_xor_invs m dst b1 b2 n rsp) bitmap_xor_exit ((x',s')::t).
Proof. intros. lift_to_prog lk___bitmap_xor_amd64 bitmap_xor_invs bitmap_xor_correct_lift. Qed.
