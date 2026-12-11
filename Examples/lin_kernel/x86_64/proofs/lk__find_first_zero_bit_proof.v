(* _find_first_zero_bit -- Returns the index of the first clear bit in the bitmap at addr, or size if bits 0
   (Linux 6.18.67, lib/find_bit.c, x86_64)

   SEMANTICS
   ---------
   Returns the index of the first clear bit in the bitmap at addr, or size if bits 0 ..
   size-1 are all set (FIND_FIRST_BIT on ~word).

   SPECIFICATION (see ../POSTCONDITIONS.md, "_find_first_zero_bit")
   ----------------------------------------------------------
   bit m addr i is bit i mod 64 of word i/64. ffz_post: r <= size, bit r is clear if r <
   size, and every bit below r is set. Precondition: size + 64 <= 2^64.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol _find_first_zero_bit at 0xffffffff81620bd0 (51 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk__find_first_zero_bit_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = addr, rsi = size. Output: rax.
   Proof:
     Loop head 0xffffffff81620be9: words 0 .. k-1 are all ones, rcx = 64k < size, rdi = addr
     + 8k. At the TZCNT (0xffffffff81620bf2) rdx holds ~word k (nonzero); tzcnt64_rdx_exec
     (lk_tzcnt.v) and tz_result give its lowest set bit, and the result is min(64k + tz,
     size).
   ffz_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk__find_first_zero_bit_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_tzcnt.
Open Scope N.

Theorem ffz_nwc: forall s2 s1, lk__find_first_zero_bit_amd64 s1 = lk__find_first_zero_bit_amd64 s2.
Proof. reflexivity. Qed.

Theorem ffz_welltyped: welltyped_prog x64typctx lk__find_first_zero_bit_amd64.
Proof. exact welltyped. Qed.

Theorem ffz_preserves_memory:
  forall_endstates lk__find_first_zero_bit_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem ffz_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk__find_first_zero_bit_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* Bit i of the bitmap at addr: bit i mod 64 of word i/64. *)
Definition bit (m:memory) (addr i:N) := N.testbit (m Ⓠ[addr ⊕ 8*(i/64)]) (i mod 64).

(* find_first_zero_bit(addr, size) = r *)
Definition ffz_post (m:memory) (addr size r:N) :=
  r <= size /\ (r < size -> bit m addr r = false) /\ forall i, i < r -> bit m addr i = true.

Lemma bit_word: forall m addr k j, j < 64 ->
  bit m addr (64*k + j) = N.testbit (m Ⓠ[addr ⊕ 8*k]) j.
Proof.
  intros. unfold bit.
  replace ((64*k + j) / 64) with k by (apply N.div_unique with j; lia).
  replace ((64*k + j) mod 64) with j by (apply N.mod_unique with k; lia). reflexivity.
Qed.

Lemma xb: forall w j, j < 64 -> N.testbit (N.lxor w 18446744073709551615) j = negb (N.testbit w j).
Proof.
  intros. rewrite N.lxor_spec. change 18446744073709551615 with (N.ones 64). rewrite N.ones_spec_low by assumption.
  destruct (N.testbit w j); reflexivity.
Qed.

Definition ffz_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81620c01 | 0xffffffff81620c02 => true
  | _ => false
  end | _ => false end.

Definition ffz_invs (m addr size rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81620bd0 => Some (s V_MEM64 = m /\ s R_RDI = addr /\ s R_RSI = size /\ s R_RSP = rsp)
  | 0xffffffff81620be9 => Some (s V_MEM64 = m /\ s R_RAX = size /\ s R_RSP = rsp /\
                            exists k, s R_RCX = 64*k /\ s R_RDI = addr ⊕ 8*k /\ 64*k < size /\
                            forall i, i < 64*k -> bit m addr i = true)
  | 0xffffffff81620bf2 => Some (s V_MEM64 = m /\ s R_RAX = size /\ s R_RSP = rsp /\
                            exists k, s R_RCX = 64*k /\ 64*k < size /\ s R_RDX = N.lxor (m Ⓠ[addr ⊕ 8*k]) 18446744073709551615 /\
                            N.lxor (m Ⓠ[addr ⊕ 8*k]) 18446744073709551615 <> 0 /\ forall i, i < 64*k -> bit m addr i = true)
  | 0xffffffff81620c01 | 0xffffffff81620c02 => Some (ffz_post m addr size (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem ffz_correct_lift:
  forall s t s' x' m addr size rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620bd0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (ADDR: s R_RDI = addr) (SIZE: s R_RSI = size) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all lk__find_first_zero_bit_amd64 (ffz_invs m addr size rsp) ffz_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SZ. rename t1 into t.
  destruct_inv 64 PRE.

  (* entry *)
  { destruct PRE as [MEM [ADDR [SIZE RSP]]].
    assert (AB: addr < 2^64) by (rewrite <- ADDR; apply (MDL1 R_RDI 64); reflexivity).
    repeat x64_step; scan_subst; scan_bc.
    split; [|reflexivity]. split. lia. split. intro; lia. intros i I; lia.
    split. reflexivity. split. reflexivity. split. reflexivity. exists 0. split. reflexivity.
      split. rewrite N.mul_0_r, N.add_0_r. symmetry. apply N.mod_small. assumption.
      split. lia. intros i I; lia. }
  (* loop *)
  { destruct PRE as [MEM [RAX [RSP [k [CX [DI [KS ZK]]]]]]].
    assert (ZW: N.lxor (m Ⓠ[addr ⊕ 8*k]) 18446744073709551615 = 0 -> forall i, 64*k <= i < 64*k + 64 -> bit m addr i = true).
      intros Z i I. replace i with (64*k + (i - 64*k)) by lia. rewrite bit_word by lia.
      assert (B := xb (m Ⓠ[addr ⊕ 8*k]) (i - 64*k) ltac:(lia)). rewrite Z, N.bits_0 in B.
      destruct (N.testbit (m Ⓠ[addr ⊕ 8*k]) (i - 64*k)); [reflexivity|discriminate].
    repeat x64_step; scan_subst; scan_bc; rewrite <- (getmem_mod_l _ _ _ m (addr + 8*k)) in *;
      rewrite ?(N.mod_small (64 + 64*k)) in * by lia.
    split. reflexivity. split. reflexivity. split. reflexivity. exists (k+1).
      split. lia. split. mlia. split. lia.
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia. apply ZW; [assumption|lia].
    split; [|reflexivity]. split. lia. split. intro; lia.
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia. apply ZW; [assumption|lia].
    split. reflexivity. split. reflexivity. split. reflexivity. exists k.
      split. reflexivity. split. assumption. split. reflexivity. split; assumption. }
  (* tzcnt *)
  { destruct PRE as [MEM [RAX [RSP [k [CX [KS [DX [NZ ZK]]]]]]]].
    assert (RB: s1 R_RDX < 2^64) by (rewrite DX; apply lxor_bound; [apply getmem_bound|reflexivity]).
    destruct (tz_result 64 (s1 R_RDX) ltac:(lia) RB) as [_ TR].
    destruct (TR ltac:(rewrite DX; exact NZ)) as [R64 [RT RL]].
    set (r := fst (N.iter (N.succ 64) (tz_step 64) (0, s1 R_RDX))) in *.
    change (N.succ 64) with 65 in r.
    eapply NIStep; [reflexivity|reflexivity|].
    intros c1 s2 x1 XS.
    apply tzcnt64_rdx_exec in XS. cbv zeta in XS. destruct XS as [-> RST].
    rewrite RST, exitof_none. simpl (0xffffffff81620bf2 + 5). fold r.
    rewrite DX in RT, RL.
    assert (ADD: 64*k ⊕ r = 64*k + r) by (apply N.mod_small; lia).
    assert (SUB: size ⊖ 64*k = size - 64*k) by mlia.
    assert (Z: forall i, i < 64*k + r -> bit m addr i = true).
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia.
      replace i with (64*k + (i - 64*k)) by lia. rewrite bit_word by lia.
      assert (B := RL (i - 64*k) ltac:(lia)). rewrite xb in B by lia.
      destruct (N.testbit (m Ⓠ[addr ⊕ 8*k]) (i - 64*k)); [reflexivity|discriminate].
    assert (BR: bit m addr (64*k + r) = false).
      rewrite bit_word by lia. rewrite xb in RT by lia. destruct (N.testbit (m Ⓠ[addr ⊕ 8*k]) r); [discriminate|reflexivity].
    repeat x64_step; rewrite ?ADD, ?SUB, ?(N.mod_small r) in * by lia.
    destruct (N.ltb_spec size (64*k + r)), (N.eqb_spec (size - 64*k) r); simpl in BC; try discriminate.
      split; [|assumption]. split. lia. split. intro. exact BR. exact Z.
    assert (size <= 64*k + r) by
      (destruct (N.ltb_spec size (64*k + r)), (N.eqb_spec (size - 64*k) r); simpl in BC; try lia;
       contradiction BC; reflexivity).
      split; [|assumption]. split. lia. split. intro; lia. intros i I. apply Z. lia. }
Qed.

Theorem ffz_correct:
  forall prog (SUB: lk__find_first_zero_bit_amd64 ⊆2 prog)
         s t s' x' m addr size rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620bd0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (ADDR: s R_RDI = addr) (SIZE: s R_RSI = size) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all prog (ffz_invs m addr size rsp) ffz_exit ((x',s')::t).
Proof. intros. lift_to_prog lk__find_first_zero_bit_amd64 ffz_invs ffz_correct_lift. Qed.
