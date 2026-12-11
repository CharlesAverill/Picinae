(* _find_last_bit -- Returns the index of the last (highest) set bit below size in the bitmap at addr, or size if no bit below size is set
   (Linux 6.18.67, lib/find_bit.c, x86_64)

   SEMANTICS
   ---------
   Returns the index of the last (highest) set bit below size in the bitmap at addr, or size
   if no bit below size is set.

   SPECIFICATION (see ../POSTCONDITIONS.md, "_find_last_bit")
   ----------------------------------------------------
   flb_post: either r = size and every bit below size is clear, or r < size, bit r is set
   and every bit in (r, size) is clear. Precondition: size + 64 <= 2^64.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol _find_last_bit at 0xffffffff81620e70 (72 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk__find_last_bit_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = addr, rsi = size. Output: rax.
   Proof:
     Loop head 0xffffffff81620ea4: rdx = k with 64k < size, rcx is the mask of the bits of
     word k that lie below size (BITMAP_LAST_WORD_MASK for the top word, all ones below it;
     lastmask), and bits in [64k+64, size) are clear. At the BSR (0xffffffff81620eae) rcx is
     the nonzero masked word; bsr64_rcx_exec and bsr_iter (lk_bsr.v) show the lifted BSR
     loop computes N.log2, its highest set bit, and the result is 64k + log2.
   flb_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk__find_last_bit_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_tzcnt lk_bsr.
Open Scope N.

Theorem flb_nwc: forall s2 s1, lk__find_last_bit_amd64 s1 = lk__find_last_bit_amd64 s2.
Proof. reflexivity. Qed.

Theorem flb_welltyped: welltyped_prog x64typctx lk__find_last_bit_amd64.
Proof. exact welltyped. Qed.

Theorem flb_preserves_memory:
  forall_endstates lk__find_last_bit_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem flb_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk__find_last_bit_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* Bit i of the bitmap at addr: bit i mod 64 of word i/64. *)
Definition bit (m:memory) (addr i:N) := N.testbit (m Ⓠ[addr ⊕ 8*(i/64)]) (i mod 64).

(* find_next_zero_bit(addr, size, start) = r *)
(* find_last_bit(addr, size) = r: the last set bit below size, or size if there is none *)
Definition flb_post (m:memory) (addr size r:N) :=
  (r = size /\ forall i, i < size -> bit m addr i = false) \/
  (r < size /\ bit m addr r = true /\ forall i, r < i < size -> bit m addr i = false).

Lemma bit_word: forall m addr k j, j < 64 ->
  bit m addr (64*k + j) = N.testbit (m Ⓠ[addr + k*8]) j.
Proof.
  intros. unfold bit.
  replace ((64*k + j) / 64) with k by (apply N.div_unique with j; lia).
  replace ((64*k + j) mod 64) with j by (apply N.mod_unique with k; lia).
  rewrite <- (getmem_mod_l _ _ _ m (addr + k*8)). do 3 f_equal. lia.
Qed.

Lemma bit_split: forall m addr i,
  bit m addr i = N.testbit (m Ⓠ[addr + (i/64)*8]) (i mod 64).
Proof.
  intros. rewrite (N.div_mod i 64) at 1 by discriminate. apply bit_word, N.mod_lt. discriminate.
Qed.

Lemma ones_tb: forall x, N.testbit (N.ones 64) x = (x <? 64).
Proof.
  intro x. destruct (N.ltb_spec x 64). apply N.ones_spec_low; assumption. apply N.ones_spec_high; lia.
Qed.

Lemma lastmask: forall size j, 0 < size -> size < 2^64 -> j < 64 ->
  N.testbit (18446744073709551615 >> msub 6 0 size) j = (64 * (msub 64 size 1 >> 6) + j <? size).
Proof.
  intros size j S0 SB J. rewrite N.shiftr_spec'. change 18446744073709551615 with (N.ones 64). rewrite ones_tb.
  assert (D1: msub 64 size 1 = size - 1) by mlia. rewrite D1, N.shiftr_div_pow2. change (2^6) with 64.
  assert (M: msub 6 0 size = (64 - size mod 64) mod 64).
    unfold msub. change (2^6) with 64. f_equal.
  rewrite M. assert (DM := N.div_mod size 64 ltac:(discriminate)). assert (RM := N.mod_lt size 64 ltac:(discriminate)).
  destruct (N.eq_dec (size mod 64) 0) as [R0|R0].
  - rewrite R0. change ((64 - 0) mod 64) with 0.
    assert (K: (size - 1) / 64 = size/64 - 1) by (symmetry; apply N.div_unique with 63; lia). rewrite K.
    destruct (N.ltb_spec (j + 0) 64), (N.ltb_spec (64 * (size / 64 - 1) + j) size); try reflexivity; lia.
  - rewrite (N.mod_small (64 - size mod 64)) by lia.
    assert (K: (size - 1) / 64 = size/64) by (symmetry; apply N.div_unique with (size mod 64 - 1); lia). rewrite K.
    destruct (N.ltb_spec (j + (64 - size mod 64)) 64), (N.ltb_spec (64 * (size / 64) + j) size); try reflexivity; lia.
Qed.

Definition flb_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81620eb6 | 0xffffffff81620eb7 => true
  | _ => false
  end | _ => false end.

Definition flb_invs (m addr size rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81620e70 => Some (s V_MEM64 = m /\ s R_RDI = addr /\ s R_RSI = size /\ s R_RSP = rsp)
  | 0xffffffff81620ea4 => Some (s V_MEM64 = m /\ s R_RDI = addr /\ s R_RAX = size /\ s R_RSP = rsp /\
                            exists k, s R_RDX = k /\ 64*k < size /\ s R_RCX < 2^64 /\
                            (forall j, j < 64 -> N.testbit (s R_RCX) j = (64*k + j <? size)) /\
                            forall i, 64*k + 64 <= i < size -> bit m addr i = false)
  | 0xffffffff81620eae => Some (s V_MEM64 = m /\ s R_RSP = rsp /\
                            exists k, s R_RDX = 64*k /\ 64*k < size /\ s R_RCX <> 0 /\ s R_RCX < 2^64 /\
                            (forall j, j < 64 -> N.testbit (s R_RCX) j = (64*k + j <? size) && bit m addr (64*k + j)) /\
                            forall i, 64*k + 64 <= i < size -> bit m addr i = false)
  | 0xffffffff81620eb6 | 0xffffffff81620eb7 => Some (flb_post m addr size (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem flb_correct_lift:
  forall s t s' x' m addr size rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620e70,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (ADDR: s R_RDI = addr) (SIZE: s R_RSI = size) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all lk__find_last_bit_amd64 (flb_invs m addr size rsp) flb_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SZ. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [ADDR [SIZE RSP]]].
    repeat x64_step; scan_subst; scan_bc.
    split; [|reflexivity]. left. split. reflexivity. intros; lia.
    repeat (split; [reflexivity|]).
      assert (D1: msub 64 size 1 = size - 1) by mlia.
      exists (msub 64 size 1 >> 6). split. reflexivity.
      split. rewrite D1, N.shiftr_div_pow2. change (2^6) with 64.
        assert (DM := N.div_mod (size - 1) 64 ltac:(discriminate)). assert (RM := N.mod_lt (size-1) 64 ltac:(discriminate)). lia.
      split. eapply N.lt_le_trans. apply (shiftr_bound 64). reflexivity. apply N.pow_le_mono_r; [discriminate|lia].
      split. intros j J. apply lastmask; lia.
      intros i I. exfalso. rewrite D1, N.shiftr_div_pow2 in I. change (2^6) with 64 in I.
        assert (DM := N.div_mod (size - 1) 64 ltac:(discriminate)). assert (RM := N.mod_lt (size-1) 64 ltac:(discriminate)). lia. }
  { destruct PRE as [MEM [ADDR [RAX [RSP [k [DX [KS [CB [CX ZK]]]]]]]]].
    assert (ZW: s1 R_RCX .& m Ⓠ[addr + k*8] = 0 -> forall i, 64*k <= i < 64*k + 64 -> i < size -> bit m addr i = false).
      intros Z i I IS. replace i with (64*k + (i - 64*k)) by lia. rewrite bit_word by lia.
      assert (B: N.testbit (s1 R_RCX .& m Ⓠ[addr + k*8]) (i - 64*k) = false) by (rewrite Z; apply N.bits_0).
      rewrite N.land_spec, CX in B by lia. rewrite (proj2 (N.ltb_lt _ _)) in B by lia. exact B.
    repeat x64_step; scan_subst; scan_bc.
    (* k = 0, word zero: none *)
    split; [|reflexivity]. left. split. reflexivity. intros i I.
      destruct (N.lt_ge_cases i 64). apply ZW; [assumption|lia|assumption]. apply ZK; lia.
    (* k > 0, word zero: next word down *)
    repeat (split; [reflexivity|]).
      exists (k - 1). split. mlia. split. lia. split. reflexivity.
      split. intros j J. change 18446744073709551615 with (N.ones 64). rewrite ones_tb.
        destruct (N.ltb_spec j 64), (N.ltb_spec (64 * (k - 1) + j) size); try reflexivity; lia.
      intros i I. destruct (N.lt_ge_cases i (64*k + 64)). apply ZW; [assumption|lia|lia]. apply ZK; lia.
    (* nonzero word: BSR *)
    repeat (split; [reflexivity|]).
      exists k. split. rewrite N.shiftl_mul_pow2, N.mod_small; change (2^6) with 64; lia.
      split. assumption. split. assumption. split. eapply N.le_lt_trans; [apply N.land_le_r|apply getmem_bound].
      split. intros j J. rewrite N.land_spec, CX, bit_word by assumption. reflexivity.
      exact ZK. }
  { destruct PRE as [MEM [RSP [k [DX [KS [NZ [RB [TB ZK]]]]]]]].
    destruct (bsr_log2_spec (s1 R_RCX) NZ RB) as [H64 [HT HA]].
    eapply NIStep; [reflexivity|reflexivity|].
    intros c1 s2 x1 XS. apply bsr64_rcx_exec in XS; [|exact NZ|exact RB]. destruct XS as [-> RST].
    rewrite RST, exitof_none. simpl (0xffffffff81620eae + 4).
    set (h := N.log2 (s1 R_RCX)) in *.
    assert (TH := TB h H64). rewrite HT in TH. symmetry in TH. apply andb_prop in TH. destruct TH as [T1 T2].
    apply N.ltb_lt in T1.
    repeat x64_step.
    rewrite (N.mod_small (64*k + h)) by lia.
    split; [|assumption]. right. split. assumption. split. assumption.
    intros i I. destruct (N.lt_ge_cases i (64*k + 64)). 2: apply ZK; lia.
    replace i with (64*k + (i - 64*k)) in * by lia.
    assert (B := TB (i - 64*k) ltac:(lia)). rewrite HA in B by lia.
    rewrite (proj2 (N.ltb_lt _ _)) in B by lia. symmetry. exact B. }
Qed.

Theorem flb_correct:
  forall prog (SUB: lk__find_last_bit_amd64 ⊆2 prog)
         s t s' x' m addr size rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620e70,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (ADDR: s R_RDI = addr) (SIZE: s R_RSI = size) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all prog (flb_invs m addr size rsp) flb_exit ((x',s')::t).
Proof. intros. lift_to_prog lk__find_last_bit_amd64 flb_invs flb_correct_lift. Qed.
