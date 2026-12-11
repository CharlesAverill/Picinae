(* reciprocal_value -- Computes the reciprocal-division constants for divisor d: l = fls(d - 1), m = 2^32 (2^l - d) / d + 1, and returns struct reciprocal_value {u32 m; u8 sh1 = min(l, 1); u8 sh2 = max(l - 1, 0)} packed in rax
   (Linux 6.18.67, lib/math/reciprocal_div.c, x86_64)

   SEMANTICS
   ---------
   Computes the reciprocal-division constants for divisor d: l = fls(d - 1), m = 2^32 (2^l -
   d) / d + 1, and returns struct reciprocal_value {u32 m; u8 sh1 = min(l, 1); u8 sh2 =
   max(l - 1, 0)} packed in rax.

   SPECIFICATION (see ../POSTCONDITIONS.md, "reciprocal_value")
   ------------------------------------------------------
   rv_result d = ((2^32 (2^l - d) / d + 1) mod 2^32) .| (min l 1 << 32) .| ((l - 1) << 40),
   with l = log2(d - 1) + 1. Precondition: 2 <= d (d = edi). d = 0 divides by zero; d = 1 is
   excluded because Ghidra models BSR of zero as writing 31, while the hardware leaves the
   destination (0xffffffff, giving l = 0) unchanged, see ../QUESTIONS.md Q3.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol reciprocal_value at 0xffffffff816276a0 (78 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_reciprocal_value_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   edi = d. Output: rax.
   Proof:
     Straight line. The BSR ESI,EAX at 0xffffffff816276ac is stepped with bsr32_eax_esi_exec
     (lk_bsr.v), which shows the lifted loop computes log2 of the nonzero d - 1. The
     cmovg/cmovs branches that would need l <= 0 or log2(d - 1) < 0 are refuted with
     slt32_0, since both values are below 32.
   rv_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_reciprocal_value_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_tzcnt lk_bsr.
Open Scope N.


Theorem rv_nwc: forall s2 s1, lk_reciprocal_value_amd64 s1 = lk_reciprocal_value_amd64 s2.
Proof. reflexivity. Qed.

Theorem rv_welltyped: welltyped_prog x64typctx lk_reciprocal_value_amd64.
Proof. exact welltyped. Qed.

Theorem rv_preserves_memory:
  forall_endstates lk_reciprocal_value_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem rv_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_reciprocal_value_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* reciprocal_value(d), d >= 2: l = fls(d - 1) = log2(d - 1) + 1; the struct
   {u32 m; u8 sh1; u8 sh2} is returned packed in rax. *)
Definition rv_l (d:N) := N.log2 (d - 1) + 1.
Definition rv_result (d:N) :=
  ((2^32 * (2^(rv_l d) - d) / d + 1) mod 2^32) .| (N.min (rv_l d) 1 << 32) .| ((rv_l d - 1) << 40).

Lemma small_bit31: forall y, y < 2^31 -> N.testbit y 31 = false.
Proof. intros y Y. rewrite <- (N.mod_small y (2^31)) by exact Y. apply N.mod_pow2_bits_high. lia. Qed.

Definition rv_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816276ed => true
  | _ => false
  end | _ => false end.

Definition rv_invs (d rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff816276a0 => Some (s R_RDI mod 2^32 = d /\ s R_RSP = rsp)
  | 0xffffffff816276ac => Some (s R_RDI = d /\ d < 2^32 /\ s R_RAX = d - 1 /\ s R_RDX = 0 /\ s R_RSP = rsp)
  | 0xffffffff816276ed => Some (s R_RAX = rv_result d /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem rv_correct_lift:
  forall s t s' x' d rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff816276a0,s))
         (MDL: models x64typctx s)
         (RDI: s R_RDI mod 2^32 = d) (RSP: s R_RSP = rsp)
         (D2: 2 <= d),
  satisfies_all lk_reciprocal_value_amd64 (rv_invs d rsp) rv_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 D2. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [RDI RSP].
    assert (DB: d < 2^32) by (rewrite <- RDI; apply N.mod_lt; discriminate).
    repeat x64_step.
    split. assumption. split. assumption. split.
      unfold msub. rewrite <- N.add_mod_idemp_l, RDI by discriminate. change (1 mod 2^32) with 1.
      symmetry. apply N.mod_unique with 1. lia. change (2^32) with 4294967296 in *. lia.
    split. reflexivity. assumption. }
  { destruct PRE as [RDI [DB [RAX [RDX RSP]]]].
    assert (NZ: s1 R_RAX mod 2^32 <> 0) by (rewrite RAX, N.mod_small; lia).
    eapply NIStep; [reflexivity|reflexivity|].
    intros c1 s2 x1 XS. apply bsr32_eax_esi_exec in XS; [|exact NZ]. destruct XS as [-> RST].
    rewrite RST, exitof_none. simpl (0xffffffff816276ac + 3).
    rewrite RAX, (N.mod_small (d - 1)) by lia.
    assert (LL: N.log2 (d - 1) < 32) by (apply N.log2_lt_pow2; lia).
    assert (DP: 0 < d - 1) by lia.
    destruct (N.log2_spec (d - 1) DP) as [LO HI]. rewrite N.pow_succ_r' in HI.
    set (g := N.log2 (d - 1)) in *.
    assert (P32: 2^(g+1) <= 2^32) by (apply N.pow_le_mono_r; lia).
    assert (PL: 2^(g+1) = 2 * 2^g) by (rewrite N.pow_add_r, N.pow_1_r; lia).
    repeat x64_step.
    all: try (match goal with H: slt 32 _ 0 = true |- _ =>
      rewrite N.shiftr_0_r, N.land_diag, N.mod_small in H by lia;
      rewrite slt32_0, small_bit31 in H by (change (2^31) with 2147483648; change (2^32) with 4294967296 in *; lia);
      discriminate end).
    split; [|assumption]. unfold rv_result, rv_l. fold g.
    rewrite N.shiftl_0_l, N.mod_0_l, N.lor_0_l by (apply N.pow_nonzero; discriminate).
    assert (MS: msub 32 (1 << (1 + g)) d = 2^(g+1) - d).
      rewrite N.shiftl_1_l, (N.add_comm 1 g). unfold msub.
      rewrite (N.mod_small d) by lia. symmetry. apply N.mod_unique with 1; lia.
    rewrite MS, N.shiftl_mul_pow2, (N.mul_comm _ (2^32)), (N.add_comm 1).
    replace (N.min (g + 1) 1) with 1 by lia. replace (g + 1 - 1) with g by lia. reflexivity. }
Qed.

Theorem rv_correct:
  forall prog (SUB: lk_reciprocal_value_amd64 ⊆2 prog)
         s t s' x' d rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff816276a0,s))
         (MDL: models x64typctx s)
         (RDI: s R_RDI mod 2^32 = d) (RSP: s R_RSP = rsp)
         (D2: 2 <= d),
  satisfies_all prog (rv_invs d rsp) rv_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_reciprocal_value_amd64 rv_invs rv_correct_lift. Qed.
