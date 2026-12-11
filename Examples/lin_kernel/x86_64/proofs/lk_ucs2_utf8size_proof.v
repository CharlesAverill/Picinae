(* ucs2_utf8size -- Compute the UTF-8 length of a UCS-2 string
   (Linux 6.18.67, lib/ucs2_string.c, x86_64)

   SEMANTICS
   ---------
   Compute the UTF-8 length of a UCS-2 string. ucs2_utf8size(src) sums 1, 2 or 3 bytes per
   character (below 0x80, below 0x800, else) up to the NUL.

   SPECIFICATION (see ../POSTCONDITIONS.md, "ucs2_utf8size")
   ---------------------------------------------------
   ucs2_utf8size_post: there is a k such that characters 0..k-1 (16-bit words at s + 2j) are
   nonzero, character k is NUL, and RAX = u8size m s k mod 2^64, the sum of u8len over the
   first k characters. Addresses mod 2^64; partial correctness.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol ucs2_utf8size at 0xffffffff81674f30 (81 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_ucs2_utf8size_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s, RSP = rsp, memory m. No preconditions. Output: ucs2_utf8size_post and RSP
   = rsp at the RETs 0xffffffff81674f79 and ...4f80. Memory and callee-saved registers are
   unchanged.
   Proof:
     invariant at the loop 0xffffffff81674f51: RDI = s + 2k + 2, RAX = character k (nonzero,
     as are all before it), R8 = u8size .. k.
   ucs2_utf8size_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_ucs2_utf8size_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem u8_nwc: forall s2 s1, lk_ucs2_utf8size_amd64 s1 = lk_ucs2_utf8size_amd64 s2.
Proof. reflexivity. Qed.

Theorem u8_welltyped: welltyped_prog x64typctx lk_ucs2_utf8size_amd64.
Proof. exact welltyped. Qed.

Theorem u8_preserves_memory:
  forall_endstates lk_ucs2_utf8size_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem u8_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_ucs2_utf8size_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* UTF-8 length of one UCS-2 character *)
Definition u8len (c:N) := if c <? 0x80 then 1 else if c <? 0x800 then 2 else 3.

(* total UTF-8 length of the first k characters at s *)
Fixpoint u8size (m:memory) s (k:nat) : N :=
  match k with O => 0 | S k' => u8size m s k' + u8len (m Ⓦ[s + 2 * N.of_nat k']) end.

Definition ucs2_utf8size_post (m:memory) s rax :=
  exists k, (forall j, j < k -> m Ⓦ[s + 2*j] <> 0) /\ m Ⓦ[s + 2*k] = 0 /\ rax = u8size m s (N.to_nat k) mod 2^64.

Definition u8_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81674f79 | 0xffffffff81674f80 => true
  | _ => false
  end | _ => false end.

Definition u8_invs (m s rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81674f30 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSP = rsp)
  | 0xffffffff81674f51 => Some (st V_MEM64 = m /\ st R_RSP = rsp /\
       exists k, st R_RDI = s ⊕ (2*k + 2) /\ st R_RAX = m Ⓦ[s + 2*k] /\ (forall j, j <= k -> m Ⓦ[s + 2*j] <> 0) /\
         st R_R8 = u8size m s (N.to_nat k) mod 2^64)
  | 0xffffffff81674f79 | 0xffffffff81674f80 => Some (ucs2_utf8size_post m s (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma u8size_succ: forall m s k, u8size m s (N.to_nat (k+1)) = u8size m s (N.to_nat k) + u8len (m Ⓦ[s + 2*k]).
Proof. intros. rewrite N.add_1_r, N2Nat.inj_succ. cbn [u8size]. rewrite N2Nat.id. reflexivity. Qed.

Lemma ja_le: forall x K, ((if x <? K then 1 else 0) .| (if x =? K then 1 else 0)) .^ 1 = 0 -> x <= K.
Proof. intros x K H. destruct (N.ltb_spec x K), (N.eqb_spec x K); simpl in H; try discriminate; lia. Qed.

Lemma ja_gt: forall x K p, ((if x <? K then 1 else 0) .| (if x =? K then 1 else 0)) .^ 1 = N.pos p -> K < x.
Proof. intros x K p H. destruct (N.ltb_spec x K), (N.eqb_spec x K); simpl in H; try discriminate; lia. Qed.

Lemma u8len_12: forall c, c <= 2047 -> 1 + (((if c <? 127 then 1 else 0) .| (if c =? 127 then 1 else 0)) .^ 1) = u8len c.
Proof. intros c C. unfold u8len. destruct (N.ltb_spec c 127), (N.eqb_spec c 127), (N.ltb_spec c 128), (N.ltb_spec c 2048); simpl; lia. Qed.

Lemma u8len_3: forall c, 2047 < c -> u8len c = 3.
Proof. intros c C. unfold u8len. destruct (N.ltb_spec c 128), (N.ltb_spec c 2048); lia. Qed.

Lemma w_next: forall (m:memory) s k, m Ⓦ[2 + s + 2*k] = m Ⓦ[s + 2*(k+1)].
Proof. intros. f_equal. lia. Qed.

Ltac m64 := change (2^64) with 18446744073709551616 in *; lia.

Theorem u8_correct_lift:
  forall st t st' x' m s rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81674f30,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (RSP: st R_RSP = rsp),
  satisfies_all lk_ucs2_utf8size_amd64 (u8_invs m s rsp) u8_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [S RSP]].
    repeat x64_step; scan_subst; scan_bc.
      split;[|reflexivity]. exists 0. split. intros; lia. split. rewrite N.add_0_r. assumption. reflexivity.
      scan_refl. exists 0. split. m64. split. rewrite N.add_0_r. reflexivity.
        split. intros j J. replace j with 0 by lia. rewrite N.add_0_r. assumption. reflexivity. }
  { destruct PRE as [MEM [RSP [k [DI [AX [NZ R8]]]]]].
    repeat x64_step; scan_subst; scan_bc; rewrite ?w_next in *;
      try (apply ja_le in BC; rewrite u8len_12 by assumption); try (apply ja_gt in BC; rewrite <- (u8len_3 _ BC)).
    all: first
      [ split;[|reflexivity]; exists (k+1); split;
          [ intros j J; apply NZ; lia | split; [assumption | rewrite u8size_succ; m64]]
      | scan_refl; exists (k+1); split; [m64 | split; [reflexivity | split;
          [ intros j J; destruct (N.le_gt_cases j k); [apply NZ; assumption | replace j with (k+1) by lia; assumption]
          | rewrite u8size_succ; m64 ]]] ]. }
Qed.

Theorem u8_correct:
  forall prog (SUB: lk_ucs2_utf8size_amd64 ⊆2 prog)
         st t st' x' m s rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81674f30,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (RSP: st R_RSP = rsp),
  satisfies_all prog (u8_invs m s rsp) u8_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_ucs2_utf8size_amd64 u8_invs u8_correct_lift. Qed.
