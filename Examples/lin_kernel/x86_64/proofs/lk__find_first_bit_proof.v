(* _find_first_bit -- Returns the index of the first set bit in the bitmap at addr, or size if bits 0
   (Linux 6.18.67, lib/find_bit.c, x86_64)

   SEMANTICS
   ---------
   Returns the index of the first set bit in the bitmap at addr, or size if bits 0 .. size-1
   are all clear (FIND_FIRST_BIT with no munging).

   SPECIFICATION (see ../POSTCONDITIONS.md, "_find_first_bit")
   -----------------------------------------------------
   bit m addr i is bit i mod 64 of word i/64. ffb_post: r <= size, bit r is set if r < size,
   and every bit below r is clear. Precondition: size + 64 <= 2^64.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol _find_first_bit at 0xffffffff81620ad0 (50 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk__find_first_bit_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = addr, rsi = size. Output: rax.
   Proof:
     Loop head 0xffffffff81620ae9: words 0 .. k-1 are zero, rdx = 64k < size, rdi = addr +
     8k. At the TZCNT (0xffffffff81620af1) rcx holds the nonzero word k; tzcnt64_rcx_exec
     (lk_tzcnt.v) and tz_result give its lowest set bit, and the result is min(64k + tz,
     size).
   ffb_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk__find_first_bit_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_tzcnt.
Open Scope N.

Theorem ffb_nwc: forall s2 s1, lk__find_first_bit_amd64 s1 = lk__find_first_bit_amd64 s2.
Proof. reflexivity. Qed.

Theorem ffb_welltyped: welltyped_prog x64typctx lk__find_first_bit_amd64.
Proof. exact welltyped. Qed.

Theorem ffb_preserves_memory:
  forall_endstates lk__find_first_bit_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem ffb_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk__find_first_bit_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* Bit i of the bitmap at addr: bit i mod 64 of word i/64. *)
Definition bit (m:memory) (addr i:N) := N.testbit (m Ⓠ[addr ⊕ 8*(i/64)]) (i mod 64).

(* find_first_bit(addr, size) = r *)
Definition ffb_post (m:memory) (addr size r:N) :=
  r <= size /\ (r < size -> bit m addr r = true) /\ forall i, i < r -> bit m addr i = false.

Lemma bit_word: forall m addr k j, j < 64 ->
  bit m addr (64*k + j) = N.testbit (m Ⓠ[addr ⊕ 8*k]) j.
Proof.
  intros. unfold bit.
  replace ((64*k + j) / 64) with k by (apply N.div_unique with j; lia).
  replace ((64*k + j) mod 64) with j by (apply N.mod_unique with k; lia). reflexivity.
Qed.

Definition ffb_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81620b00 | 0xffffffff81620b01 => true
  | _ => false
  end | _ => false end.

Definition ffb_invs (m addr size rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81620ad0 => Some (s V_MEM64 = m /\ s R_RDI = addr /\ s R_RSI = size /\ s R_RSP = rsp)
  | 0xffffffff81620ae9 => Some (s V_MEM64 = m /\ s R_RAX = size /\ s R_RSP = rsp /\
                            exists k, s R_RDX = 64*k /\ s R_RDI = addr ⊕ 8*k /\ 64*k < size /\
                            forall i, i < 64*k -> bit m addr i = false)
  | 0xffffffff81620af1 => Some (s V_MEM64 = m /\ s R_RAX = size /\ s R_RSP = rsp /\
                            exists k, s R_RDX = 64*k /\ 64*k < size /\ s R_RCX = m Ⓠ[addr ⊕ 8*k] /\
                            m Ⓠ[addr ⊕ 8*k] <> 0 /\ forall i, i < 64*k -> bit m addr i = false)
  | 0xffffffff81620b00 | 0xffffffff81620b01 => Some (ffb_post m addr size (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem ffb_correct_lift:
  forall s t s' x' m addr size rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620ad0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (ADDR: s R_RDI = addr) (SIZE: s R_RSI = size) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all lk__find_first_bit_amd64 (ffb_invs m addr size rsp) ffb_exit ((x',s')::t).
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
  { destruct PRE as [MEM [RAX [RSP [k [DX [DI [KS ZK]]]]]]].
    assert (ZW: m Ⓠ[addr ⊕ 8*k] = 0 -> forall i, 64*k <= i < 64*k + 64 -> bit m addr i = false).
      intros Z i I. replace i with (64*k + (i - 64*k)) by lia. rewrite bit_word by lia.
      rewrite Z. apply N.bits_0.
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
  { destruct PRE as [MEM [RAX [RSP [k [DX [KS [CX [NZ ZK]]]]]]]].
    assert (RB: s1 R_RCX < 2^64) by (rewrite CX; apply getmem_bound).
    destruct (tz_result 64 (s1 R_RCX) ltac:(lia) RB) as [_ TR].
    destruct (TR ltac:(rewrite CX; exact NZ)) as [R64 [RT RL]].
    set (r := fst (N.iter (N.succ 64) (tz_step 64) (0, s1 R_RCX))) in *.
    change (N.succ 64) with 65 in r.
    eapply NIStep; [reflexivity|reflexivity|].
    intros c1 s2 x1 XS.
    apply tzcnt64_rcx_exec in XS. cbv zeta in XS. destruct XS as [-> RST].
    rewrite RST, exitof_none. simpl (0xffffffff81620af1 + 5). fold r.
    rewrite CX in RT, RL.
    assert (ADD: 64*k ⊕ r = 64*k + r) by (apply N.mod_small; lia).
    assert (SUB: size ⊖ 64*k = size - 64*k) by mlia.
    assert (Z: forall i, i < 64*k + r -> bit m addr i = false).
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia.
      replace i with (64*k + (i - 64*k)) by lia. rewrite bit_word by lia. apply RL. lia.
    repeat x64_step; rewrite ?ADD, ?SUB, ?(N.mod_small r) in * by lia.
    destruct (N.ltb_spec size (64*k + r)), (N.eqb_spec (size - 64*k) r); simpl in BC; try discriminate.
      split; [|assumption]. split. lia. split. intro. rewrite bit_word by lia. exact RT. exact Z.
    assert (size <= 64*k + r) by
      (destruct (N.ltb_spec size (64*k + r)), (N.eqb_spec (size - 64*k) r); simpl in BC; try lia;
       contradiction BC; reflexivity).
      split; [|assumption]. split. lia. split. intro; lia. intros i I. apply Z. lia. }
Qed.

Theorem ffb_correct:
  forall prog (SUB: lk__find_first_bit_amd64 ⊆2 prog)
         s t s' x' m addr size rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620ad0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (ADDR: s R_RDI = addr) (SIZE: s R_RSI = size) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all prog (ffb_invs m addr size rsp) ffb_exit ((x',s')::t).
Proof. intros. lift_to_prog lk__find_first_bit_amd64 ffb_invs ffb_correct_lift. Qed.
