(* _find_next_andnot_bit -- Returns the index of the first bit at or after start that is set in a1 and clear in a2, or size if there is none in [start, size) (FIND_NEXT_BIT on a1[idx] & ~a2[idx])
   (Linux 6.18.67, lib/find_bit.c, x86_64)

   SEMANTICS
   ---------
   Returns the index of the first bit at or after start that is set in a1 and clear in a2,
   or size if there is none in [start, size) (FIND_NEXT_BIT on a1[idx] & ~a2[idx]).

   SPECIFICATION (see ../POSTCONDITIONS.md, "_find_next_andnot_bit")
   -----------------------------------------------------------
   nbit m a1 a2 i = bit m a1 i && negb (bit m a2 i). fnn_post: if size <= start the result
   is size; otherwise start <= r <= size, nbit r holds if r < size, and nbit is false on
   [start, r). Precondition: size + 64 <= 2^64.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol _find_next_andnot_bit at 0xffffffff81620d30 (111 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk__find_next_andnot_bit_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = a1, rsi = a2, rdx = size, rcx = start. Output: rax.
   Proof:
     Word loop 0xffffffff81620d7b: rdx = k with start < 64k < size and nbit false on [start,
     64k). At the TZCNT (0xffffffff81620d8c) rax holds the nonzero word k of a1 & ~a2 masked
     to bits >= start; tzcnt64_exec (amd64_avx2.v) and tz_result give its lowest set bit,
     and the result is min(64k + tz, size).
   fnn_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk__find_next_andnot_bit_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_tzcnt.
Open Scope N.

Theorem fnn_nwc: forall s2 s1, lk__find_next_andnot_bit_amd64 s1 = lk__find_next_andnot_bit_amd64 s2.
Proof. reflexivity. Qed.

Theorem fnn_welltyped: welltyped_prog x64typctx lk__find_next_andnot_bit_amd64.
Proof. exact welltyped. Qed.

Theorem fnn_preserves_memory:
  forall_endstates lk__find_next_andnot_bit_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem fnn_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk__find_next_andnot_bit_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* Bit i of the bitmap at addr: bit i mod 64 of word i/64. *)
Definition bit (m:memory) (addr i:N) := N.testbit (m Ⓠ[addr ⊕ 8*(i/64)]) (i mod 64).

(* find_next_andnot_bit(a1, a2, size, start) = r *)
Definition nbit (m:memory) a1 a2 i := bit m a1 i && negb (bit m a2 i).

Definition fnn_post (m:memory) (a1 a2 size start r:N) :=
  (size <= start -> r = size) /\
  (start < size -> start <= r <= size /\ (r < size -> nbit m a1 a2 r = true) /\
                   forall i, start <= i < r -> nbit m a1 a2 i = false).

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

Lemma mask_bit: forall s w j, s < 64 -> j < 64 ->
  N.testbit ((18446744073709551615 << s) mod 2^64 .& w) j = (s <=? j) && N.testbit w j.
Proof.
  intros s w j S J. rewrite N.land_spec, N.mod_pow2_bits_low by assumption.
  change 18446744073709551615 with (N.ones 64).
  destruct (N.leb_spec s j).
    rewrite N.shiftl_spec_high', N.ones_spec_low by lia. reflexivity.
    rewrite N.shiftl_spec_low by assumption. reflexivity.
Qed.

Lemma land_mod_lt: forall a b, (a mod 2^64) .& b < 2^64.
Proof.
  intros. eapply N.le_lt_trans. apply N.land_le_l. apply N.mod_lt. discriminate.
Qed.


Lemma mask_bit2: forall s w j, s < 64 -> j < 64 ->
  N.testbit (N.lnot w 64 .& (18446744073709551615 << s) mod 2^64) j = (s <=? j) && negb (N.testbit w j).
Proof.
  intros s w j S J. rewrite N.land_spec, N.lnot_spec_low, N.mod_pow2_bits_low by assumption.
  change 18446744073709551615 with (N.ones 64).
  destruct (N.leb_spec s j).
    rewrite N.shiftl_spec_high', N.ones_spec_low by lia. destruct (N.testbit w j); reflexivity.
    rewrite N.shiftl_spec_low by assumption. destruct (N.testbit w j); reflexivity.
Qed.

Lemma xb: forall w j, j < 64 -> N.testbit (N.lxor w 18446744073709551615) j = negb (N.testbit w j).
Proof.
  intros. rewrite N.lxor_spec. change 18446744073709551615 with (N.ones 64). rewrite N.ones_spec_low by assumption.
  destruct (N.testbit w j); reflexivity.
Qed.

Lemma nb: forall b, negb b = true -> b = false. Proof. destruct b; easy. Qed.
Lemma nb': forall b, negb b = false -> b = true. Proof. destruct b; easy. Qed.

Lemma nbit_word: forall m a1 a2 k j, j < 64 ->
  nbit m a1 a2 (64*k + j) = N.testbit (m Ⓠ[a1 + k*8]) j && negb (N.testbit (m Ⓠ[a2 + k*8]) j).
Proof. intros. unfold nbit. rewrite !bit_word by assumption. reflexivity. Qed.

Lemma nbit_split: forall m a1 a2 i,
  nbit m a1 a2 i = N.testbit (m Ⓠ[a1 + (i/64)*8]) (i mod 64) && negb (N.testbit (m Ⓠ[a2 + (i/64)*8]) (i mod 64)).
Proof.
  intros. rewrite (N.div_mod i 64) at 1 by discriminate. apply nbit_word, N.mod_lt. discriminate.
Qed.

Lemma mask_bitn: forall s w1 w2 j, s < 64 -> j < 64 ->
  N.testbit ((18446744073709551615 << s) mod 2^64 .& w1 .& N.lnot w2 64) j =
  (s <=? j) && (N.testbit w1 j && negb (N.testbit w2 j)).
Proof.
  intros s w1 w2 j S J. rewrite !N.land_spec, N.lnot_spec_low, N.mod_pow2_bits_low by assumption.
  change 18446744073709551615 with (N.ones 64).
  destruct (N.leb_spec s j).
    rewrite N.shiftl_spec_high', N.ones_spec_low by lia. reflexivity.
    rewrite N.shiftl_spec_low by assumption. reflexivity.
Qed.

Lemma lw: forall w1 w2 j, j < 64 ->
  N.testbit (N.lnot w2 64 .& w1) j = N.testbit w1 j && negb (N.testbit w2 j).
Proof. intros. rewrite N.land_spec, N.lnot_spec_low by assumption. apply Bool.andb_comm. Qed.

Definition fnn_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81620d9e => true
  | _ => false
  end | _ => false end.

Definition fnn_invs (m a1 a2 size start rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81620d30 => Some (s V_MEM64 = m /\ s R_RDI = a1 /\ s R_RSI = a2 /\ s R_RDX = size /\
                            s R_RCX = start /\ s R_RSP = rsp)
  | 0xffffffff81620d7b => Some (s V_MEM64 = m /\ s R_RDI = a1 /\ s R_RSI = a2 /\ s R_R8 = size /\ s R_RSP = rsp /\
                            start < size /\ exists k, s R_RDX = k /\ start < 64*k /\ 64*k < size /\
                            forall i, start <= i < 64*k -> nbit m a1 a2 i = false)
  | 0xffffffff81620d8c => Some (s V_MEM64 = m /\ s R_R8 = size /\ s R_RSP = rsp /\
                            start < size /\ exists k, s R_RDX = 64*k /\ 64*k < size /\
                            s R_RAX <> 0 /\ s R_RAX < 2^64 /\
                            (forall j, j < 64 -> N.testbit (s R_RAX) j = true ->
                               start <= 64*k + j /\ nbit m a1 a2 (64*k + j) = true) /\
                            (forall j, j < 64 -> N.testbit (s R_RAX) j = false -> start <= 64*k + j ->
                               nbit m a1 a2 (64*k + j) = false) /\
                            forall i, start <= i < 64*k -> nbit m a1 a2 i = false)
  | 0xffffffff81620d9e => Some (fnn_post m a1 a2 size start (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem fnn_correct_lift:
  forall s t s' x' m a1 a2 size start rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620d30,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (A1: s R_RDI = a1) (A2: s R_RSI = a2) (SIZE: s R_RDX = size)
         (START: s R_RCX = start) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all lk__find_next_andnot_bit_amd64 (fnn_invs m a1 a2 size start rsp) fnn_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SZ. rename t1 into t.
  destruct_inv 64 PRE.
  (* entry *)
  { destruct PRE as [MEM [A1 [A2 [SIZE [START RSP]]]]].
    assert (Q6: start >> 6 = start / 64) by (rewrite N.shiftr_div_pow2; reflexivity).
    assert (DM: start = 64 * (start/64) + start mod 64) by (apply N.div_mod; discriminate).
    assert (RM: start mod 64 < 64) by (apply N.mod_lt; discriminate).
    assert (Z0: (18446744073709551615 << start mod 64) mod 2^64 .& m Ⓠ[a1 + (start/64)*8] .& N.lnot (m Ⓠ[a2 + (start/64)*8]) 64 = 0 ->
                forall i, start <= i < 64 * (start/64 + 1) -> nbit m a1 a2 i = false).
      intros Z i I. rewrite nbit_split.
      replace (i/64) with (start/64) by (apply N.div_unique with (i - 64*(start/64)); lia).
      assert (B := mask_bitn (start mod 64) (m Ⓠ[a1 + (start/64)*8]) (m Ⓠ[a2 + (start/64)*8]) (i mod 64) RM (N.mod_lt i 64 ltac:(discriminate))).
      rewrite Z, N.bits_0 in B. replace (i mod 64) with (i - 64*(start/64)) in * by
        (apply N.mod_unique with (start/64); lia).
      rewrite (proj2 (N.leb_le _ _)) in B by lia. symmetry in B. exact B.
    repeat x64_step; rewrite ?Q6 in *; scan_subst; scan_bc;
      try assert (SS: start < size) by
        (destruct (N.ltb_spec size start), (N.eqb_spec size start); simpl in BC; try discriminate; lia).
    rewrite N.shiftl_mul_pow2, N.mod_small in BC1 by (change (2^6) with 64; lia).
      change (2^6) with 64 in BC1.
      repeat (split; [reflexivity || assumption|]).
      exists (1 + start/64). split. reflexivity. split. lia. split. lia.
      intros i I. apply Z0. assumption. lia.
    rewrite N.shiftl_mul_pow2, N.mod_small in BC1 by (change (2^6) with 64; lia).
      change (2^6) with 64 in BC1.
      split; [|reflexivity]. split. intro; reflexivity. intro. split. lia. split. lia.
      intros i I. apply Z0. assumption. lia.
    repeat (split; [reflexivity || assumption|]).
      exists (start/64). split. rewrite N.shiftl_mul_pow2. change (2^6) with 64. lia.
      split. lia. split. assumption.
      split. eapply N.le_lt_trans. apply N.land_le_l. eapply N.le_lt_trans. apply N.land_le_l. apply N.mod_lt. discriminate.
      split. intros j J T. rewrite mask_bitn in T by assumption. apply andb_prop in T. destruct T as [T1 T2].
        apply N.leb_le in T1. split. lia. rewrite nbit_word by assumption. exact T2.
      split. intros j J T S. rewrite mask_bitn in T by assumption.
        rewrite (proj2 (N.leb_le _ _)) in T by lia. rewrite nbit_word by assumption. exact T.
      intros i I. lia.
    split; [|reflexivity]. split. reflexivity. intro.
      destruct (N.ltb_spec size start), (N.eqb_spec size start); simpl in BC; try discriminate; lia. }
  (* whole-word loop *)
  { destruct PRE as [MEM [A1 [A2 [R8 [RSP [SS [k [AX [SK [KS ZK]]]]]]]]]].
    assert (ZW: N.lnot (m Ⓠ[a2 + k*8]) 64 .& m Ⓠ[a1 + k*8] = 0 -> forall i, 64*k <= i < 64*k + 64 -> nbit m a1 a2 i = false).
      intros Z i I. replace i with (64*k + (i - 64*k)) by lia. rewrite nbit_word, <- lw by lia.
      rewrite Z. apply N.bits_0.
    assert (K1: (1 + k) * 64 < 2^64) by lia.
    repeat x64_step; scan_subst; scan_bc;
      try rewrite N.shiftl_mul_pow2, N.mod_small in BC0 by (change (2^6) with 64; lia);
      change (2^6) with 64 in *.
    all: try (assert (BL: (1+k)*64 < size) by (clear - BC0; destruct (N.ltb_spec size ((1+k)*64)), (N.eqb_spec size ((1+k)*64)); simpl in BC0; try discriminate; lia); clear BC0).
    all: try (assert (BG: size <= (1+k)*64) by (clear - BC0; destruct (N.ltb_spec size ((1+k)*64)), (N.eqb_spec size ((1+k)*64)); simpl in BC0; try discriminate; lia); clear BC0).
    repeat (split; [reflexivity || assumption|]).
      exists (k+1). split. rewrite (N.mod_small (1+k)) by (clear - K1; lia). apply N.add_comm. split. lia. split. lia.
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia. apply ZW; [assumption|lia].
    split; [|reflexivity]. split. intro; reflexivity. intro. split. lia. split. lia.
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia. apply ZW; [assumption|lia].
    repeat (split; [reflexivity || assumption|]).
      exists k. split. rewrite N.shiftl_mul_pow2, N.mod_small; change (2^6) with 64; lia.
      split. assumption. split. assumption.
      split. eapply N.le_lt_trans. apply N.land_le_r. apply getmem_bound.
      split. intros j J T. split. lia. rewrite nbit_word, <- lw by assumption. exact T.
      split. intros j J T S. rewrite nbit_word, <- lw by assumption. exact T.
      exact ZK. }
  (* tzcnt on the nonzero word, then min with size *)
  { destruct PRE as [MEM [R8 [RSP [SS [k [DX [KS [NZ [RB [TB [FB ZK]]]]]]]]]]].
    destruct (tz_result 64 (s1 R_RAX) ltac:(lia) RB) as [_ TR]. destruct (TR NZ) as [R64 [RT RL]].
    set (r := fst (N.iter (N.succ 64) (tz_step 64) (0, s1 R_RAX))) in *.
    change (N.succ 64) with 65 in r.
    eapply NIStep; [reflexivity|reflexivity|].
    intros c1 s2 x1 XS.
    apply tzcnt64_exec in XS. cbv zeta in XS. destruct XS as [-> RST].
    rewrite RST, exitof_none. simpl (0xffffffff81620d8c + 5). fold r.
    assert (ADD: 64*k ⊕ r = 64*k + r) by (apply N.mod_small; lia).
    assert (Z: forall i, start <= i < 64*k + r -> nbit m a1 a2 i = false).
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia.
      replace i with (64*k + (i - 64*k)) by lia. apply FB. lia. apply RL. lia. lia.
    destruct (TB r R64 RT) as [SR BR].
    assert (SUB: msub 64 size (64*k) = size - 64*k) by mlia.
    repeat x64_step; rewrite ?ADD, ?SUB in *.
    destruct (N.ltb_spec size (64*k + r)), (N.eqb_spec (size - 64*k) r); simpl in BC; try discriminate.
      split; [|assumption]. split. intro; lia. intro. split. lia. split. intro; exact BR. exact Z.
    assert (size <= 64*k + r) by
      (destruct (N.ltb_spec size (64*k + r)), (N.eqb_spec (size - 64*k) r); simpl in BC; try lia;
       contradiction BC; reflexivity).
      split; [|assumption]. split. intro; reflexivity. intro. split. lia. split. intro; lia.
      intros i I. apply Z. lia. }
Qed.

Theorem fnn_correct:
  forall prog (SUB: lk__find_next_andnot_bit_amd64 ⊆2 prog)
         s t s' x' m a1 a2 size start rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620d30,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (A1: s R_RDI = a1) (A2: s R_RSI = a2) (SIZE: s R_RDX = size)
         (START: s R_RCX = start) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all prog (fnn_invs m a1 a2 size start rsp) fnn_exit ((x',s')::t).
Proof. intros. lift_to_prog lk__find_next_andnot_bit_amd64 fnn_invs fnn_correct_lift. Qed.
