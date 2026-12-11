(* crc32_be -- Compute the big-endian CRC32 of a buffer with the generic table method
   (Linux 6.18.67, lib/crc/crc32.c, x86_64)

   SEMANTICS
   ---------
   Compute the big-endian CRC32 of a buffer with the generic table method. crc32_be(crc, p,
   len) folds crc = (crc << 8) ^ crc32table_be[(crc >> 24) ^ byte] over the len bytes.

   SPECIFICATION (see ../POSTCONDITIONS.md, "crc32_be")
   ----------------------------------------------
   RAX = crcbe m c p len at the RET, where c = crc mod 2^32 and crcbe is the byte-wise fold
   above (32-bit) with the table read from memory at crc32table_be = 0xffffffff8205a780 (u32
   entries). The table contents are not fixed by the spec. RAX is the full register: the u32
   result zero-extended.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol crc32_be at 0xffffffff81627980 (43 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_crc32_be_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: EDI = crc, RSI = p, RDX = len, RSP = rsp, memory m. No preconditions. Output: RAX
   as above and RSP = rsp at the RET 0xffffffff816279aa. Memory and callee-saved registers
   are unchanged.
   Proof:
     invariant at the loop 0xffffffff8162798a: RSI = p + k, RDX = p + len, k < len, RAX =
     crcbe .. k.
   crc32_be_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_crc32_be_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem crc32_be_nwc: forall s2 s1, lk_crc32_be_amd64 s1 = lk_crc32_be_amd64 s2.
Proof. reflexivity. Qed.

Theorem crc32_be_welltyped: welltyped_prog x64typctx lk_crc32_be_amd64.
Proof. exact welltyped. Qed.

Theorem crc32_be_preserves_memory:
  forall_endstates lk_crc32_be_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem crc32_be_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_crc32_be_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition be_tab := 0xffffffff8205a780.

(* crc = (crc << 8) ^ crc32table_be[(crc >> 24) ^ byte] over the first k bytes at p (32-bit) *)
Fixpoint crcbe (m:memory) (c p:N) (k:nat) : N :=
  match k with
  | O => c
  | S k' => let c' := crcbe m c p k' in
            N.lxor ((c' << 8) mod 2^32) (m Ⓓ[be_tab + 4 * (N.lxor (c' >> 24) (m Ⓑ[p + N.of_nat k']) .& 255)])
  end.

Definition crc32_be_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816279aa => true
  | _ => false
  end | _ => false end.

Definition crc32_be_invs (m c p n rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81627980 => Some (s V_MEM64 = m /\ s R_RDI mod 2^32 = c /\ s R_RSI = p /\ s R_RDX = n /\ s R_RSP = rsp)
  | 0xffffffff8162798a => Some (s V_MEM64 = m /\ s R_RDX = p ⊕ n /\ s R_RSP = rsp /\ n < 2^64 /\
       exists k, k < n /\ s R_RSI = p ⊕ k /\ s R_RAX = crcbe m c p (N.to_nat k))
  | 0xffffffff816279aa => Some (s R_RAX = crcbe m c p (N.to_nat n) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma crcbe_succ: forall m c p k, crcbe m c p (N.to_nat (k+1)) =
  N.lxor ((crcbe m c p (N.to_nat k) << 8) mod 2^32)
         (m Ⓓ[be_tab + 4 * (N.lxor (crcbe m c p (N.to_nat k) >> 24) (m Ⓑ[p + k]) .& 255)]).
Proof. intros. rewrite N.add_1_r, N2Nat.inj_succ. cbn [crcbe]. rewrite N2Nat.id. reflexivity. Qed.

Lemma be_addr: forall (m:memory) y, y < 2^8 -> m Ⓓ[msub 64 (y * 4) 2113558656] = m Ⓓ[be_tab + 4 * y].
Proof.
  intros m y Y. rewrite <- getmem_mod_l, <- (getmem_mod_l _ _ _ _ (be_tab + 4*y)). unfold msub.
  change (2113558656 mod 2^64) with 2113558656. rewrite N.mod_mod by discriminate.
  f_equal. unfold be_tab. change (2^64) with 18446744073709551616. change (2^8) with 256 in Y. lia.
Qed.

Lemma xor_mod32: forall a b, b < 2^32 -> (a .^ b) mod 2^32 = N.lxor (a mod 2^32) b.
Proof.
  intros a b B. apply N.bits_inj. intro i. destruct (N.lt_ge_cases i 32).
    rewrite N.mod_pow2_bits_low, !N.lxor_spec, N.mod_pow2_bits_low by lia. reflexivity.
    rewrite N.mod_pow2_bits_high, N.lxor_spec, N.mod_pow2_bits_high by lia.
    replace (N.testbit b i) with false. reflexivity.
    rewrite <- (N.mod_small b (2^32)) by assumption. symmetry. apply N.mod_pow2_bits_high. lia.
Qed.

Lemma dword_lt: forall (m:memory) a, m Ⓓ[a] < 2^32.
Proof. intros. apply getmem_bound. Qed.

Theorem crc32_be_correct_lift:
  forall s t s' x' m c p n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627980,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (C: s R_RDI mod 2^32 = c) (P: s R_RSI = p) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp),
  satisfies_all lk_crc32_be_amd64 (crc32_be_invs m c p n rsp) crc32_be_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [C [P [Hn RSP]]]].
    assert (NB: n < 2^64) by (rewrite <- Hn; apply MDL1 with (v:=R_RDX); reflexivity).
    assert (PB: p < 2^64) by (rewrite <- P; apply MDL1 with (v:=R_RSI); reflexivity).
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. rewrite BC. cbn [crcbe N.to_nat]. assumption.
      scan_refl. split. rewrite N.add_comm. reflexivity. split. reflexivity. split. assumption.
        exists 0. split. lia. split. rewrite N.add_0_r, N.mod_small; [reflexivity|assumption]. cbn [crcbe N.to_nat]. assumption. }
  { destruct PRE as [MEM [DX [RSP [NB [k [KN [SI AX]]]]]]].
    repeat x64_step; scan_subst; scan_bc;
      rewrite be_addr by (apply N.mod_lt; discriminate); rewrite xor_mod32 by apply dword_lt.
      assert (K1: k + 1 = n) by (rewrite N.mod_small in BC by lia; lia).
        rewrite <- K1, crcbe_succ. change 255 with (N.ones 8). rewrite N.land_ones. split; reflexivity.
      assert (K1: k + 1 <> n) by (intro E; apply BC; rewrite N.mod_small by lia; lia).
        scan_refl. exists (k+1). split. lia. split. apply scan_addr1.
        rewrite crcbe_succ. change 255 with (N.ones 8). rewrite N.land_ones. reflexivity. }
Qed.

Theorem crc32_be_correct:
  forall prog (SUB: lk_crc32_be_amd64 ⊆2 prog)
         s t s' x' m c p n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627980,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (C: s R_RDI mod 2^32 = c) (P: s R_RSI = p) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp),
  satisfies_all prog (crc32_be_invs m c p n rsp) crc32_be_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_crc32_be_amd64 crc32_be_invs crc32_be_correct_lift. Qed.
