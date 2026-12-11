(* crc16 -- crc16(crc, buffer, len) folds crc16_byte(crc, b) = (crc >> 8) ^ crc16_table[(crc ^ b) & 0xff] over the len bytes at buffer; the u16 table is read from memory at c16_T
   (Linux 6.18.67, lib/crc/crc16.c, x86_64)

   SEMANTICS
   ---------
   crc16(crc, buffer, len) folds crc16_byte(crc, b) = (crc >> 8) ^ crc16_table[(crc ^ b) &
   0xff] over the len bytes at buffer; the u16 table is read from memory at c16_T

   SPECIFICATION (see ../POSTCONDITIONS.md, "crc16")
   -------------------------------------------
   returns (low 16 bits of rax) c16_crc m crc buffer len; memory unchanged

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol crc16 at 0xffffffff81627920 (42 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_crc16_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   di = crc, rsi = buffer, rdx = len; result in ax
   Proof:
     entry; loop head with k < len bytes done; exit
   c16_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_crc16_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common.
Open Scope N.


Theorem c16_nwc: forall s2 s1, lk_crc16_amd64 s1 = lk_crc16_amd64 s2.
Proof. reflexivity. Qed.

Theorem c16_welltyped: welltyped_prog x64typctx lk_crc16_amd64.
Proof. exact welltyped. Qed.

Theorem c16_preserves_memory:
  forall_endstates lk_crc16_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem c16_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_crc16_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* crc16_byte(crc, data) = (crc >> 8) ^ crc16_table[(crc ^ data) & 0xff]; the u16 table
   is read from memory at c16_T. *)
Definition c16_T := 0xffffffff82059e00.
Definition c16_byte (m:memory) c b := N.lxor (c >> 8) (m Ⓦ[c16_T + 2 * (N.lxor c b mod 256)]).
Definition c16_step (m:memory) (cq:N*N) := (c16_byte m (fst cq) (m Ⓑ[snd cq]), snd cq + 1).
Definition c16_crc (m:memory) c p k := fst (N.iter k (c16_step m) (c, p)).

Lemma c16_snd: forall m c p k, snd (N.iter k (c16_step m) (c, p)) = p + k.
Proof.
  intros. induction k using N.peano_ind. simpl. lia.
  rewrite N.iter_succ. simpl. rewrite IHk. lia.
Qed.

Lemma c16_succ: forall m c p k, c16_crc m c p (N.succ k) = c16_byte m (c16_crc m c p k) (m Ⓑ[p + k]).
Proof. intros. unfold c16_crc. rewrite N.iter_succ. simpl. rewrite c16_snd. reflexivity. Qed.

Lemma c16_lt: forall m c p k, c < 2^16 -> c16_crc m c p k < 2^16.
Proof.
  intros. induction k using N.peano_ind. assumption.
  rewrite c16_succ. unfold c16_byte. apply lxor_bound.
  rewrite N.shiftr_div_pow2. apply N.div_lt_upper_bound. discriminate. eapply N.lt_le_trans. eassumption. discriminate.
  apply getmem_bound.
Qed.

Lemma xor_low: forall x b, (x .^ b) mod 2^8 = N.lxor (x mod 2^16) b mod 256.
Proof.
  intros. change 256 with (2^8). apply N.bits_inj. intro i. destruct (N.lt_ge_cases i 8).
  - rewrite !N.mod_pow2_bits_low, !N.lxor_spec by lia. rewrite N.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !N.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma c16_addr: forall j, j < 2^8 -> j ⊖ 2113561088 + j = c16_T + 2*j.
Proof.
  intros j J. unfold msub, c16_T. change (2^64) with 18446744073709551616. change (2^8) with 256 in J.
  rewrite (N.mod_small 2113561088) by lia. rewrite N.mod_small; lia.
Qed.

Definition c16_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81627949 => true
  | _ => false
  end | _ => false end.

Definition c16_invs (m c p len rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81627920 => Some (s V_MEM64 = m /\ s R_RDI mod 2^16 = c /\ s R_RSI = p /\ s R_RDX = len /\ s R_RSP = rsp)
  | 0xffffffff8162792a => Some (exists k, k < len /\ s V_MEM64 = m /\ s R_RSI = p + k /\ s R_RDX = p + len /\
                                 s R_RAX mod 2^16 = c16_crc m c p k /\ s R_RSP = rsp)
  | 0xffffffff81627949 => Some (s V_MEM64 = m /\ s R_RAX mod 2^16 = c16_crc m c p len /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem c16_correct_lift:
  forall s t s' x' m c p len rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627920,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI mod 2^16 = c) (RSI: s R_RSI = p) (RDX: s R_RDX = len)
         (RSP: s R_RSP = rsp) (NOWRAP: p + len < 2^64),
  satisfies_all lk_crc16_amd64 (c16_invs m c p len rsp) c16_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 NOWRAP. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [RDI [RSI [RDX RSP]]]].
    repeat x64_step.
    - apply N.eqb_eq in BC. subst len. split. assumption. split; [|assumption]. rewrite BC. exact RDI.
    - apply N.eqb_neq in BC. exists 0. repeat split; try assumption; try lia.
      }
  { destruct PRE as [k [K [MEM [RSI [RDX [RAX RSP]]]]]].
    repeat x64_step.
    all: rewrite c16_addr by (apply N.mod_lt; discriminate).
    all: rewrite xor_low, RAX; fold (c16_byte m (c16_crc m c p k) (m Ⓑ[p + k])); rewrite <- c16_succ.
    - apply N.eqb_eq in BC. rewrite !N.mod_small in BC by lia.
      split. reflexivity. split; [|assumption]. f_equal. lia.
    - apply N.eqb_neq in BC. rewrite !N.mod_small in BC by lia.
      exists (N.succ k). repeat split; try assumption. lia. rewrite N.mod_small; lia. }
Qed.

Theorem c16_correct:
  forall prog (SUB: lk_crc16_amd64 ⊆2 prog)
         s t s' x' m c p len rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627920,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI mod 2^16 = c) (RSI: s R_RSI = p) (RDX: s R_RDX = len)
         (RSP: s R_RSP = rsp) (NOWRAP: p + len < 2^64),
  satisfies_all prog (c16_invs m c p len rsp) c16_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_crc16_amd64 c16_invs c16_correct_lift. Qed.
