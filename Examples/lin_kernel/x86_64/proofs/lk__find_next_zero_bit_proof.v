(* _find_next_zero_bit -- Returns the index of the first clear bit at or after start in the bitmap at addr, or size if there is none below size (FIND_NEXT_BIT on ~word)
   (Linux 6.18.67, lib/find_bit.c, x86_64)

   SEMANTICS
   ---------
   Returns the index of the first clear bit at or after start in the bitmap at addr, or size
   if there is none below size (FIND_NEXT_BIT on ~word).

   SPECIFICATION (see ../POSTCONDITIONS.md, "_find_next_zero_bit")
   ---------------------------------------------------------
   bit m addr i is bit i mod 64 of word i/64. fnz_post: if size <= start the result is size;
   otherwise start <= r <= size, bit r is clear if r < size, and bits start .. r-1 are set.
   Precondition: size + 64 <= 2^64.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol _find_next_zero_bit at 0xffffffff81620e10 (95 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk__find_next_zero_bit_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = addr, rsi = size, rdx = start. Output: rax.
   Proof:
     Word loop 0xffffffff81620e3a: rsi = k, start < 64k < size, and bits start .. 64k-1 are
     set. At the TZCNT (0xffffffff81620e5c) rax's set bits are exactly the clear bits at or
     above start of word k; tzcnt64_exec (amd64_avx2.v) and tz_result give the lowest one,
     and the result is min(64k + tz, size).
   fnz_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk__find_next_zero_bit_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_tzcnt.
Open Scope N.

Theorem fnz_nwc: forall s2 s1, lk__find_next_zero_bit_amd64 s1 = lk__find_next_zero_bit_amd64 s2.
Proof. reflexivity. Qed.

Theorem fnz_welltyped: welltyped_prog x64typctx lk__find_next_zero_bit_amd64.
Proof. exact welltyped. Qed.

Theorem fnz_preserves_memory:
  forall_endstates lk__find_next_zero_bit_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem fnz_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk__find_next_zero_bit_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* Bit i of the bitmap at addr: bit i mod 64 of word i/64. *)
Definition bit (m:memory) (addr i:N) := N.testbit (m Ⓠ[addr ⊕ 8*(i/64)]) (i mod 64).

(* find_next_zero_bit(addr, size, start) = r *)
Definition fnz_post (m:memory) (addr size start r:N) :=
  (size <= start -> r = size) /\
  (start < size -> start <= r <= size /\ (r < size -> bit m addr r = false) /\
                   forall i, start <= i < r -> bit m addr i = true).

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

Definition fnz_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81620e57 | 0xffffffff81620e6e => true
  | _ => false
  end | _ => false end.

Definition fnz_invs (m addr size start rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81620e10 => Some (s V_MEM64 = m /\ s R_RDI = addr /\ s R_RSI = size /\
                            s R_RDX = start /\ s R_RSP = rsp)
  (* scanning whole words: word k is next, bits start..64k-1 are set *)
  | 0xffffffff81620e3a => Some (s V_MEM64 = m /\ s R_RDI = addr /\ s R_R8 = size /\ s R_RSP = rsp /\
                            start < size /\ exists k, s R_RSI = k /\ start < 64*k /\ 64*k < size /\
                            forall i, start <= i < 64*k -> bit m addr i = true)
  (* found a nonzero word k: RAX's set bits are exactly the clear bits >= start of word k *)
  | 0xffffffff81620e5c => Some (s V_MEM64 = m /\ s R_R8 = size /\ s R_RSP = rsp /\
                            start < size /\ exists k, s R_RSI = 64*k /\ 64*k < size /\
                            s R_RAX <> 0 /\ s R_RAX < 2^64 /\
                            (forall j, j < 64 -> N.testbit (s R_RAX) j = true ->
                               start <= 64*k + j /\ bit m addr (64*k + j) = false) /\
                            (forall j, j < 64 -> N.testbit (s R_RAX) j = false -> start <= 64*k + j ->
                               bit m addr (64*k + j) = true) /\
                            forall i, start <= i < 64*k -> bit m addr i = true)
  | 0xffffffff81620e57 | 0xffffffff81620e6e => Some (fnz_post m addr size start (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem fnz_correct_lift:
  forall s t s' x' m addr size start rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620e10,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (ADDR: s R_RDI = addr) (SIZE: s R_RSI = size)
         (START: s R_RDX = start) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all lk__find_next_zero_bit_amd64 (fnz_invs m addr size start rsp) fnz_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SZ. rename t1 into t.
  destruct_inv 64 PRE.
  (* entry *)
  { destruct PRE as [MEM [ADDR [SIZE [START RSP]]]].
    assert (Q6: start >> 6 = start / 64) by (rewrite N.shiftr_div_pow2; reflexivity).
    assert (DM: start = 64 * (start/64) + start mod 64) by (apply N.div_mod; discriminate).
    assert (RM: start mod 64 < 64) by (apply N.mod_lt; discriminate).
    assert (Z0: N.lnot (m Ⓠ[addr + (start/64)*8]) 64 .& (18446744073709551615 << start mod 64) mod 2^64 = 0 ->
                forall i, start <= i < 64 * (start/64 + 1) -> bit m addr i = true).
      intros Z i I. rewrite bit_split.
      replace (i/64) with (start/64) by (apply N.div_unique with (i - 64*(start/64)); lia).
      assert (B := mask_bit2 (start mod 64) (m Ⓠ[addr + (start/64)*8]) (i mod 64) RM (N.mod_lt i 64 ltac:(discriminate))).
      rewrite Z, N.bits_0 in B. replace (i mod 64) with (i - 64*(start/64)) in * by
        (apply N.mod_unique with (start/64); lia).
      rewrite (proj2 (N.leb_le _ _)) in B by lia. symmetry in B. apply nb' in B. exact B.
    repeat x64_step; rewrite ?Q6 in *; scan_subst; scan_bc;
      try assert (SS: start < size) by
        (destruct (N.ltb_spec size start), (N.eqb_spec size start); simpl in BC; try discriminate; lia).
    (* first word all ones, more words: loop *)
    rewrite N.shiftl_mul_pow2, N.mod_small in BC1 by (change (2^6) with 64; lia).
      change (2^6) with 64 in BC1.
      repeat (split; [reflexivity || assumption|]).
      exists (1 + start/64). split. reflexivity. split. lia. split. lia.
      intros i I. apply Z0. assumption. lia.
    (* first word all ones, no more words: size *)
    rewrite N.shiftl_mul_pow2, N.mod_small in BC1 by (change (2^6) with 64; lia).
      change (2^6) with 64 in BC1.
      split; [|reflexivity]. split. intro; reflexivity. intro. split. lia. split. lia.
      intros i I. apply Z0. assumption. lia.
    (* first word has a clear bit at or above start *)
    repeat (split; [reflexivity || assumption|]).
      exists (start/64). split. rewrite N.shiftl_mul_pow2. change (2^6) with 64. lia.
      split. lia. split. assumption.
      split. eapply N.le_lt_trans. apply N.land_le_r. apply N.mod_lt. discriminate.
      split. intros j J T. rewrite mask_bit2 in T by assumption. apply andb_prop in T. destruct T as [T1 T2].
        apply N.leb_le in T1. split. lia. rewrite bit_word by assumption. apply nb. exact T2.
      split. intros j J T S. rewrite mask_bit2 in T by assumption.
        rewrite (proj2 (N.leb_le _ _)) in T by lia. rewrite bit_word by assumption. apply nb'. exact T.
      intros i I. lia.
    (* start >= size *)
    split; [|reflexivity]. split. reflexivity. intro.
      destruct (N.ltb_spec size start), (N.eqb_spec size start); simpl in BC; try discriminate; lia. }
  (* whole-word loop *)
  { destruct PRE as [MEM [ADDR [R8 [RSP [SS [k [SI [SK [KS ZK]]]]]]]]].
    assert (ZW: N.lxor (m Ⓠ[addr + k*8]) 18446744073709551615 = 0 -> forall i, 64*k <= i < 64*k + 64 -> bit m addr i = true).
      intros Z i I. replace i with (64*k + (i - 64*k)) by lia. rewrite bit_word by lia.
      assert (B := xb (m Ⓠ[addr + k*8]) (i - 64*k) ltac:(lia)). rewrite Z, N.bits_0 in B.
      symmetry in B. apply nb' in B. exact B.
    assert (K1: (1 + k) * 64 < 2^64) by lia.
    repeat x64_step; scan_subst; scan_bc;
      try rewrite N.shiftl_mul_pow2, N.mod_small in BC0 by (change (2^6) with 64; lia);
      change (2^6) with 64 in *.
    (* word k all ones, more words *)
    repeat (split; [reflexivity || assumption|]).
      exists (k+1). split. rewrite N.mod_small by lia. apply N.add_comm. split. lia. split. lia.
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia. apply ZW; [assumption|lia].
    (* word k all ones, last word: size *)
    split; [|reflexivity]. split. intro; reflexivity. intro. split. lia. split. lia.
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia. apply ZW; [assumption|lia].
    (* word k has a clear bit *)
    repeat (split; [reflexivity || assumption|]).
      exists k. split. rewrite N.shiftl_mul_pow2, N.mod_small; change (2^6) with 64; lia.
      split. assumption. split. assumption. split. apply lxor_bound. apply getmem_bound. reflexivity.
      split. intros j J T. split. lia. rewrite bit_word by assumption. rewrite xb in T by assumption. apply nb. exact T.
      split. intros j J T S. rewrite bit_word by assumption. rewrite xb in T by assumption. apply nb'. exact T.
      exact ZK. }
  (* tzcnt on the nonzero word, then min with size *)
  { destruct PRE as [MEM [R8 [RSP [SS [k [SI [KS [NZ [RB [TB [FB ZK]]]]]]]]]]].
    destruct (tz_result 64 (s1 R_RAX) ltac:(lia) RB) as [_ TR]. destruct (TR NZ) as [R64 [RT RL]].
    set (r := fst (N.iter (N.succ 64) (tz_step 64) (0, s1 R_RAX))) in *.
    change (N.succ 64) with 65 in r.
    eapply NIStep; [reflexivity|reflexivity|].
    intros c1 s2 x1 XS.
    apply tzcnt64_exec in XS. cbv zeta in XS. destruct XS as [-> RST].
    rewrite RST, exitof_none. simpl (0xffffffff81620e5c + 5). fold r.
    assert (ADD: 64*k ⊕ r = 64*k + r) by (apply N.mod_small; lia).
    assert (SUB: msub 64 size (64*k) = size - 64*k) by mlia.
    assert (Z: forall i, start <= i < 64*k + r -> bit m addr i = true).
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia.
      replace i with (64*k + (i - 64*k)) by lia. apply FB. lia. apply RL. lia. lia.
    destruct (TB r R64 RT) as [SR BR].
    repeat x64_step; rewrite ?ADD, ?SUB in *.
    destruct (N.ltb_spec size (64*k + r)), (N.eqb_spec (size - 64*k) r); simpl in BC; try discriminate.
      split; [|assumption]. split. intro; lia. intro. split. lia. split. intro; exact BR. exact Z.
    assert (size <= 64*k + r) by
      (destruct (N.ltb_spec size (64*k + r)), (N.eqb_spec (size - 64*k) r); simpl in BC; try lia;
       contradiction BC; reflexivity).
      split; [|assumption]. split. intro; reflexivity. intro. split. lia. split. intro; lia.
      intros i I. apply Z. lia. }
Qed.

Theorem fnz_correct:
  forall prog (SUB: lk__find_next_zero_bit_amd64 ⊆2 prog)
         s t s' x' m addr size start rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620e10,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (ADDR: s R_RDI = addr) (SIZE: s R_RSI = size)
         (START: s R_RDX = start) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all prog (fnz_invs m addr size start rsp) fnz_exit ((x',s')::t).
Proof. intros. lift_to_prog lk__find_next_zero_bit_amd64 fnz_invs fnz_correct_lift. Qed.
