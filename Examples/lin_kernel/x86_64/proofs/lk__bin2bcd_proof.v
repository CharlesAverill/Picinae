(* _bin2bcd -- convert a binary value 0..99 to packed BCD  (Linux 6.18.67, lib/bcd.c)

   SEMANTICS
   ---------
   _bin2bcd(val) = ((val / 10) << 4) | (val % 10), with val / 10 computed as
   (val * 103) >> 10.  That multiply-shift equals val / 10 exactly for val <= 178
   (first failure: 179); this proof covers the documented range val <= 99, where the
   result is the two decimal digits of val as nibbles.

   SPECIFICATION (see ../POSTCONDITIONS.md, "_bin2bcd")
   ------------------------------------------------
     lib/bcd.c (no kernel-doc comment):
         unsigned char _bin2bcd(unsigned val)
         {
                 const unsigned int t = (val * 103) >> 10;
                 return (t << 4) | (val - t * 10);
         }
     include/linux/bcd.h: bin2bcd(x) calls _bin2bcd for non-constant x.  The only
     meaningful inputs are 0..99 (two BCD digits fit in the unsigned char result).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol _bin2bcd at 0xffffffff81617660 (19 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk__bin2bcd_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   EDI (low 32 bits of RDI) holds val, with val < 100.
   Output:  On return, RAX = (val / 10) * 16 + val mod 10 (so the unsigned char
            result in AL is the packed BCD of val, and bits 8-63 are zero).
   Frame:   RSP is unchanged at the RET.  Memory and callee-saved registers are
            not modified.
   bin2bcd_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk__bin2bcd_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common.
Open Scope N.

Theorem bin2bcd_nwc: forall s2 s1, lk__bin2bcd_amd64 s1 = lk__bin2bcd_amd64 s2.
Proof. reflexivity. Qed.

Theorem bin2bcd_welltyped: welltyped_prog x64typctx lk__bin2bcd_amd64.
Proof. exact welltyped. Qed.

Theorem bin2bcd_preserves_memory:
  forall_endstates lk__bin2bcd_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem bin2bcd_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk__bin2bcd_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition bin2bcd_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81617672 => true
  | _ => false
  end | _ => false end.

Definition bin2bcd_spec (v:N) := (v / 10) * 16 + v mod 10.

Definition bin2bcd_invs (v rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81617660 => Some (s R_RDI mod 2^32 = v /\ s R_RSP = rsp)
  | 0xffffffff81617672 => Some (s R_RAX = bin2bcd_spec v /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem bin2bcd_correct_lift:
  forall s t s' x' v rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81617660,s))
         (MDL: models x64typctx s)
         (V: s R_RDI mod 2^32 = v) (V100: v < 100) (RSP: s R_RSP = rsp),
  satisfies_all lk__bin2bcd_amd64 (bin2bcd_invs v rsp) bin2bcd_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 V100. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [V RSP].
  repeat x64_step.
  split; [|assumption].
  rewrite N.shiftr_0_r, V, scast_32_64_small by lia.
  replace (scast 32 64 103) with 103 by reflexivity.
  rewrite (N.mod_small (v * 103)) by lia.
  (* the multiply-shift is division by 10 on this range *)
  assert (T: v * 103 >> 10 = v / 10) by (rewrite N.shiftr_div_pow2; change (2^10) with 1024; lia).
  rewrite T.
  (* EDI - t - 4t - t - 4t, each step mod 2^32, is val - 10t = val mod 10 *)
  assert (M: msub 32 (msub 32 (msub 32 (msub 32 (s1 R_RDI) (v / 10)) (v / 10 * 4)) (v / 10)) (v / 10 * 4)
             = v mod 10).
    unfold msub. rewrite <- V. change (2^32) with 4294967296 in *. lia.
  rewrite M, lor_shiftl_low by (change (2^4) with 16; lia).
  unfold bin2bcd_spec. rewrite N.shiftl_mul_pow2. reflexivity.
Qed.

Theorem bin2bcd_correct:
  forall prog (SUB: lk__bin2bcd_amd64 ⊆2 prog)
         s t s' x' v rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81617660,s))
         (MDL: models x64typctx s)
         (V: s R_RDI mod 2^32 = v) (V100: v < 100) (RSP: s R_RSP = rsp),
  satisfies_all prog (bin2bcd_invs v rsp) bin2bcd_exit ((x',s')::t).
Proof. intros. lift_to_prog lk__bin2bcd_amd64 bin2bcd_invs bin2bcd_correct_lift. Qed.

(* The result is the packed BCD of val: high nibble = tens digit, low nibble = units. *)
Theorem bin2bcd_digits:
  forall v, v < 100 -> bin2bcd_spec v / 16 = v / 10 /\ bin2bcd_spec v mod 16 = v mod 10.
Proof. intros v V. unfold bin2bcd_spec. split; lia. Qed.
