(* __bitmap_subset -- Test bitmap inclusion
   (Linux 6.18.67, lib/bitmap.c, x86_64)

   SEMANTICS
   ---------
   Test bitmap inclusion. __bitmap_subset(b1, b2, nbits) returns true iff every bit below
   nbits set in b1 is also set in b2.

   SPECIFICATION (see ../POSTCONDITIONS.md, "__bitmap_subset")
   -----------------------------------------------------
   bitmap_subset_post at each RET: AL = 1 and bsub, or AL = 0 and not bsub, where bsub holds
   iff w1 & ~w2 = 0 for the q full words and (w1 & ~w2) & ones(r) = 0 in word q. Word k of a
   bitmap is the 8-byte little-endian word at b + 8k; q = n/64, r = n mod 64 with n = nbits
   mod 2^32 (the argument is unsigned int). Only AL is specified: the kernel returns bool.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol __bitmap_subset at 0xffffffff81618690 (106 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk___bitmap_subset_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = b1, RSI = b2, RDX = nbits, RSP = rsp, memory m. No preconditions. Output:
   bitmap_subset_post and RSP = rsp at the RETs 0xffffffff816186c8 and ...86f9. Memory and
   the callee-saved registers are unchanged.
   Proof:
     invariants at the word test 0xffffffff816186b3 (RSI = k + 1) and the tail
     0xffffffff816186c9 (EAX = q).
   bitmap_subset_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk___bitmap_subset_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem bitmap_subset_nwc: forall s2 s1, lk___bitmap_subset_amd64 s1 = lk___bitmap_subset_amd64 s2.
Proof. reflexivity. Qed.

Theorem bitmap_subset_welltyped: welltyped_prog x64typctx lk___bitmap_subset_amd64.
Proof. exact welltyped. Qed.

Theorem bitmap_subset_preserves_memory:
  forall_endstates lk___bitmap_subset_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem bitmap_subset_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk___bitmap_subset_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* bsub *)
Definition bsub (m:memory) b1 b2 n :=
  (forall k, k < n/64 -> word m b1 k .& N.lnot (word m b2 k) 64 = 0) /\
  word m b1 (n/64) .& N.lnot (word m b2 (n/64)) 64 .& N.ones (n mod 64) = 0.

Definition bitmap_subset_post (m:memory) b1 b2 n rax :=
  rax mod 2^8 = 1 /\ bsub m b1 b2 n \/ rax mod 2^8 = 0 /\ ~ bsub m b1 b2 n.

Definition bitmap_subset_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816186c8 | 0xffffffff816186f9 => true
  | _ => false
  end | _ => false end.

Definition bitmap_subset_invs (m b1 b2 n rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81618690 => Some (s V_MEM64 = m /\ s R_RDI = b1 /\ s R_RSI = b2 /\ s R_RDX mod 2^32 = n /\ s R_RSP = rsp)
  | 0xffffffff816186b3 => Some (s V_MEM64 = m /\ s R_R8 = b1 /\ s R_RDI = b2 /\ s R_RDX mod 2^32 = n /\ s R_RSP = rsp /\
       s R_R9 = n/64 + 1 /\ exists k, k < n/64 /\ s R_RSI = k + 1 /\ forall j, j < k -> word m b1 j .& N.lnot (word m b2 j) 64 = 0)
  | 0xffffffff816186c9 => Some (s V_MEM64 = m /\ s R_R8 = b1 /\ s R_RDI = b2 /\ s R_RDX mod 2^32 = n /\ s R_RSP = rsp /\
       s R_RAX = n/64 /\ forall j, j < n/64 -> word m b1 j .& N.lnot (word m b2 j) 64 = 0)
  | 0xffffffff816186c8 | 0xffffffff816186f9 => Some (bitmap_subset_post m b1 b2 n (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma low8_if': forall x (c:bool), (x << 8 .| (if c then 0 else 1)) mod 2^8 = if c then 0 else 1.
Proof. intros. apply low8_or. destruct c; reflexivity. Qed.

Theorem bitmap_subset_correct_lift:
  forall s t s' x' m b1 b2 n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81618690,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (B1: s R_RDI = b1) (B2: s R_RSI = b2) (Hn: s R_RDX mod 2^32 = n) (RSP: s R_RSP = rsp),
  satisfies_all lk___bitmap_subset_amd64 (bitmap_subset_invs m b1 b2 n rsp) bitmap_subset_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [B1 [B2 [Hn RSP]]]].
    repeat x64_step; scan_subst; rewrite ?Hn in *; change (6 .& 31 =? 0) with false in *; simpl negb in *;
      rewrite ?N.lor_0_l, ?N.shiftr_div_pow2 in *; change (2^6) with 64 in *.
      destruct (N.eqb_spec (n/64) 0). discriminate.
        scan_refl. exists 0. split. lia. split. reflexivity. intros; lia.
      destruct (N.eqb_spec (n/64) 0); [|discriminate].
        scan_refl. intros; lia. }
  { destruct PRE as [MEM [B1 [B2 [Hn [RSP [R9 [k [KQ [AX EQ]]]]]]]]].
    assert (QL: n / 64 < 2^26) by (assert (n < 2^32) by (rewrite <- Hn; apply N.mod_lt; discriminate); apply N.Div0.div_lt_upper_bound; lia).
    repeat x64_step; scan_subst; rewrite ?Hn in *; scan_bc; rewrite ?word_m8 in *; rewrite ?(N.land_comm (N.lnot _ _)) in *.
      assert (K1: k + 1 = n/64). kfix BC0. lia.
        scan_refl. split. rewrite N.mod_small; lia.
        intros j J. destruct (N.lt_ge_cases j k). apply EQ; assumption. replace j with k by lia. assumption.
      assert (K1: k + 1 <> n/64). intro E. apply BC0. kfixg. lia.
        scan_refl. exists (k+1). split. lia. split. rewrite N.mod_small by lia. lia.
        intros j J. destruct (N.lt_ge_cases j k). apply EQ; assumption. replace j with k by lia. assumption.
      split; [|reflexivity]. right. split. reflexivity. intros [H _]. apply BC. apply H. assumption. }
  { destruct PRE as [MEM [B1 [B2 [Hn [RSP [R8 EQ]]]]]].
    assert (QL: n / 64 < 2^26) by (assert (n < 2^32) by (rewrite <- Hn; apply N.mod_lt; discriminate); apply N.Div0.div_lt_upper_bound; lia).
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. left. split. reflexivity. split. assumption.
        rewrite (r64_mod _ n Hn) in BC. rewrite BC. apply ones_0_land.
      rewrite (r64_mod _ n Hn) in BC. unfold bitmap_subset_post, bsub. rewrite (tailmask _ n Hn BC), !word_plus.
        rewrite <- (N.land_assoc (N.ones _)), (N.land_comm (N.ones _)).
        split; [|reflexivity]. destruct (N.eqb_spec (word m b1 (n/64) .& N.lnot (word m b2 (n/64)) 64 .& N.ones (n mod 64)) 0).
          left. split. reflexivity. split; assumption.
          right. split. reflexivity. intros [_ H]. contradiction. }
Qed.

Theorem bitmap_subset_correct:
  forall prog (SUB: lk___bitmap_subset_amd64 ⊆2 prog)
         s t s' x' m b1 b2 n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81618690,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (B1: s R_RDI = b1) (B2: s R_RSI = b2) (Hn: s R_RDX mod 2^32 = n) (RSP: s R_RSP = rsp),
  satisfies_all prog (bitmap_subset_invs m b1 b2 n rsp) bitmap_subset_exit ((x',s')::t).
Proof. intros. lift_to_prog lk___bitmap_subset_amd64 bitmap_subset_invs bitmap_subset_correct_lift. Qed.
