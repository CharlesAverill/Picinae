(* intlog2 -- msb = log2 v; significand = (v << (31 - msb)) mod 2^32; index e = significand >> 23 mod 256 into the u16 logtable[256] (read from memory at il2_T); result = (msb << 24) + (logtable[e] << 8) + interpolation, with u32 wraparound as in the C code
   (Linux 6.18.67, lib/math/int_log.c:51, x86_64)

   SEMANTICS
   ---------
   msb = log2 v; significand = (v << (31 - msb)) mod 2^32; index e = significand >> 23 mod
   256 into the u16 logtable[256] (read from memory at il2_T); result = (msb << 24) +
   (logtable[e] << 8) + interpolation, with u32 wraparound as in the C code

   SPECIFICATION (see ../POSTCONDITIONS.md, "intlog2")
   ---------------------------------------------
   For v <> 0 returns il2_result m v in rax; memory and rsp are unchanged

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol intlog2 at 0xffffffff816275c0 (89 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_intlog2_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   edi = value; result in eax
   Proof:
     entry: memory/edi/rsp; at BSR: rcx = 31; exit: rax = il2_result
   il2_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_intlog2_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_tzcnt lk_bsr.
Open Scope N.


Theorem il2_nwc: forall s2 s1, lk_intlog2_amd64 s1 = lk_intlog2_amd64 s2.
Proof. reflexivity. Qed.

Theorem il2_welltyped: welltyped_prog x64typctx lk_intlog2_amd64.
Proof. exact welltyped. Qed.

Theorem il2_preserves_memory:
  forall_endstates lk_intlog2_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem il2_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_intlog2_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* intlog2(v), v <> 0: msb = fls(v) - 1 = log2 v; significand = v << (31 - msb);
   the u16 logtable[256] lives at il2_T and is read from memory. *)
Definition il2_T := 0xffffffff82059be0.
Definition il2_lt (m:memory) k := m Ⓦ[il2_T + 2*k].
Definition il2_sig v := (v << (31 - N.log2 v)) mod 2^32.
Definition il2_e v := (il2_sig v >> 23) mod 256.
Definition il2_interp (m:memory) v :=
  (((il2_sig v .& 0x7fffff) * msub 16 (il2_lt m ((il2_e v + 1) mod 256)) (il2_lt m (il2_e v))) mod 2^32) >> 15.
Definition il2_result (m:memory) v :=
  ((N.log2 v << 24) + (il2_lt m (il2_e v) << 8) + il2_interp m v) mod 2^32.

Lemma shl_low32: forall x k i, i < 32 -> N.testbit (x << k) i = N.testbit ((x mod 2^32) << k) i.
Proof.
  intros x k i I. destruct (N.le_gt_cases k i).
  - rewrite !N.shiftl_spec_high' by lia. rewrite N.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !N.shiftl_spec_low by lia. reflexivity.
Qed.

Lemma il2_e_eq: forall x k, ((x << k) >> 23) mod 2^8 = ((((x mod 2^32) << k) mod 2^32) >> 23) mod 256.
Proof.
  intros. change 256 with (2^8). apply N.bits_inj. intro i. destruct (N.lt_ge_cases i 8).
  - rewrite !N.mod_pow2_bits_low, !N.shiftr_spec' by lia. rewrite N.mod_pow2_bits_low by lia.
    apply shl_low32. lia.
  - rewrite !N.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma il2_m_eq: forall x k, (x << k) mod 2^23 = (((x mod 2^32) << k) mod 2^32) .& 0x7fffff.
Proof.
  intros. change 0x7fffff with (N.ones 23). rewrite N.land_ones. apply N.bits_inj. intro i.
  destruct (N.lt_ge_cases i 23).
  - rewrite !N.mod_pow2_bits_low by lia. apply shl_low32. lia.
  - rewrite !N.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma il2_addr: forall j, j < 2^8 -> j ⊖ 2113561632 + j = il2_T + 2*j.
Proof.
  intros j J. unfold msub, il2_T. change (2^64) with 18446744073709551616. change (2^8) with 256 in J.
  rewrite (N.mod_small 2113561632) by lia. rewrite N.mod_small; lia.
Qed.

Definition il2_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81627611 => true
  | _ => false
  end | _ => false end.

Definition il2_invs (m v rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff816275c0 => Some (s V_MEM64 = m /\ s R_RDI mod 2^32 = v /\ s R_RSP = rsp)
  | 0xffffffff816275ce => Some (s V_MEM64 = m /\ s R_RDI mod 2^32 = v /\ s R_RCX = 31 /\ s R_RSP = rsp)
  | 0xffffffff81627611 => Some (s V_MEM64 = m /\ s R_RAX = il2_result m v /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem il2_correct_lift:
  forall s t s' x' m v rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff816275c0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI mod 2^32 = v) (RSP: s R_RSP = rsp)
         (NZ: v <> 0),
  satisfies_all lk_intlog2_amd64 (il2_invs m v rsp) il2_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 NZ. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [RDI RSP]].
    repeat x64_step. all: try (repeat split; assumption). rewrite RDI in BC. apply NZ. apply N.eqb_eq. exact BC. }
  { destruct PRE as [MEM [RDI [RCX RSP]]].
    assert (NZ': s1 R_RDI mod 2^32 <> 0) by (rewrite RDI; exact NZ).
    eapply NIStep; [reflexivity|reflexivity|].
    intros c1 s2 x1 XS. apply bsr32_edi_edx_exec in XS; [|exact NZ']. destruct XS as [-> RST].
    rewrite RST, exitof_none. simpl (0xffffffff816275ce + 3).
    rewrite RDI.
    assert (L31: N.log2 v <= 31).
      apply N.lt_succ_r, N.log2_lt_pow2. lia. rewrite <- RDI. apply N.mod_lt. discriminate.
    repeat x64_step.
    split. reflexivity. split; [|assumption].
    replace (msub 5 31 (N.log2 v)) with (31 - N.log2 v)
      by (unfold msub; change (2^5) with 32; rewrite (N.mod_small (N.log2 v)) by lia; apply N.mod_unique with 1; lia).
    assert (EB: forall y, (1 + y) mod 2^8 < 2^8) by (intro; apply N.mod_lt; discriminate).
    assert (EA: forall y, y mod 2^8 < 2^8) by (intro; apply N.mod_lt; discriminate).
    rewrite !il2_addr by apply EB || apply EA.
    rewrite <- (N.add_mod_idemp_r 1 ((s1 R_RDI << (31 - N.log2 v)) >> 23) (2^8)) by discriminate.
    rewrite !il2_e_eq, il2_m_eq, RDI.
    rewrite !N.shiftr_0_r.
    assert (DB: forall a b, msub 16 a b mod 2^32 = msub 16 a b)
      by (intros; apply N.mod_small; eapply N.lt_trans; [apply msub_lt|reflexivity]).
    assert (MB: forall x, (x .& 8388607) mod 2^32 = x .& 8388607)
      by (intros; apply N.mod_small; eapply N.le_lt_trans; [apply N.land_le_r|reflexivity]).
    rewrite !DB, !MB.
    rewrite !scast_32_64_small
      by (first [eapply N.lt_trans; [apply msub_lt|reflexivity] | eapply N.le_lt_trans; [apply N.land_le_r|reflexivity]]).
    unfold il2_result, il2_interp, il2_e, il2_sig, il2_lt.
    change (2^8) with 256. rewrite (N.add_comm 1). rewrite (N.mul_comm (msub 16 _ _)).
    f_equal. lia. }
Qed.

Theorem il2_correct:
  forall prog (SUB: lk_intlog2_amd64 ⊆2 prog)
         s t s' x' m v rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff816275c0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI mod 2^32 = v) (RSP: s R_RSP = rsp)
         (NZ: v <> 0),
  satisfies_all prog (il2_invs m v rsp) il2_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_intlog2_amd64 il2_invs il2_correct_lift. Qed.
