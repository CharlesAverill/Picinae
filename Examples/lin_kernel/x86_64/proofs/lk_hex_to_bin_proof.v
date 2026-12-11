(* hex_to_bin -- convert a hex digit to its value  (Linux 6.18.67, lib/hexdump.c)

   SEMANTICS
   ---------
   hex_to_bin(ch) returns 0..9 for '0'..'9', 10..15 for 'a'..'f' and 'A'..'F', and -1
   for every other byte.  The code is branch-free (it was rewritten to run in constant
   time for use on secrets): it builds masks from the signs of differences.

   SPECIFICATION (see ../POSTCONDITIONS.md, "hex_to_bin")
   --------------------------------------------------
     lib/hexdump.c:
         /**
          * hex_to_bin - convert a hex digit to its real value
          * @ch: ascii character represents hex digit
          *
          * hex_to_bin() converts one hex digit to its actual value or -1 in case of bad
          * input.
          *
          * This function is used to load cryptographic secrets and so it must be run in
          * constant time to avoid side-channel attacks.  ...
          */
         int hex_to_bin(unsigned char ch)

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol hex_to_bin at 0xffffffff81626540 (55 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_hex_to_bin_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI, as GCC uses it)
   ---------------------------------------------------------------
   Input:   EDI = ch zero-extended to 32 bits, i.e. RDI mod 2^32 < 256.  The code
            zero-extends DIL for one half of the computation but applies "and $0xdf"
            to all of EDI for the other, so it relies on the caller having
            zero-extended the unsigned char argument to 32 bits.  The psABI leaves
            those bits unspecified; GCC and Clang callers do extend them.
   Output:  RAX = hex_to_bin_spec ch: the digit value, or 2^32 - 1 (int -1, upper
            32 bits zero) for a non-hex byte.
   Frame:   RSP is unchanged at the RET.  Memory and callee-saved registers are
            not modified.
   hex_to_bin_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_hex_to_bin_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common.
Open Scope N.

Theorem hex_to_bin_nwc: forall s2 s1, lk_hex_to_bin_amd64 s1 = lk_hex_to_bin_amd64 s2.
Proof. reflexivity. Qed.

Theorem hex_to_bin_welltyped: welltyped_prog x64typctx lk_hex_to_bin_amd64.
Proof. exact welltyped. Qed.

Theorem hex_to_bin_preserves_memory:
  forall_endstates lk_hex_to_bin_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem hex_to_bin_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_hex_to_bin_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition hex_to_bin_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81626576 => true
  | _ => false
  end | _ => false end.

Definition hex_to_bin_spec (c:N) :=
  if (48 <=? c) && (c <=? 57) then c - 48
  else if (97 <=? c) && (c <=? 102) then c - 87
  else if (65 <=? c) && (c <=? 70) then c - 55
  else 2^32 - 1.

Definition hex_to_bin_invs (v rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81626540 => Some (s R_RDI mod 2^32 = v /\ s R_RSP = rsp)
  | 0xffffffff81626576 => Some (s R_RAX = hex_to_bin_spec v /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem hex_to_bin_correct_lift:
  forall s t s' x' v rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81626540,s))
         (MDL: models x64typctx s)
         (V: s R_RDI mod 2^32 = v) (V256: v < 256) (RSP: s R_RSP = rsp),
  satisfies_all lk_hex_to_bin_amd64 (hex_to_bin_invs v rsp) hex_to_bin_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 V256. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [V RSP].
  repeat x64_step.
  split; [|assumption].
  assert (L: s1 R_RDI .& 223 = v .& 223)
    by (rewrite <- V; symmetry; apply land_mod32; reflexivity).
  assert (L8: s1 R_RDI mod 2^8 = v)
    by (rewrite <- V in V256 |- *; change (2^8) with 256; change (2^32) with 4294967296 in *; lia).
  rewrite L, L8. clear - V256.
  (* The result now depends only on the byte v: check all 256 values. *)
  assert (IN: In v (map N.of_nat (seq 0 256))).
    apply in_map_iff. exists (N.to_nat v). split. apply N2Nat.id. apply in_seq. lia.
  repeat destruct IN as [<-|IN]; [vm_compute; reflexivity..|destruct IN].
Qed.

Theorem hex_to_bin_correct:
  forall prog (SUB: lk_hex_to_bin_amd64 ⊆2 prog)
         s t s' x' v rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81626540,s))
         (MDL: models x64typctx s)
         (V: s R_RDI mod 2^32 = v) (V256: v < 256) (RSP: s R_RSP = rsp),
  satisfies_all prog (hex_to_bin_invs v rsp) hex_to_bin_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_hex_to_bin_amd64 hex_to_bin_invs hex_to_bin_correct_lift. Qed.

(* Read as a C int, the result is -1 or a digit value 0..15. *)
Theorem hex_to_bin_range:
  forall c, toZ 32 (hex_to_bin_spec c) = (-1)%Z \/ hex_to_bin_spec c < 16.
Proof.
  intros c. unfold hex_to_bin_spec.
  repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end;
    rewrite ?Bool.andb_true_iff, ?N.leb_le in *; try (right; lia).
  left. reflexivity.
Qed.
