(* __bitmap_intersects -- Test whether two bitmaps share a set bit among their first nbits bits
   (Linux 6.18.67, lib/bitmap.c, x86_64)

   SEMANTICS
   ---------
   Test whether two bitmaps share a set bit among their first nbits bits.
   __bitmap_intersects(b1, b2, nbits) returns true iff some bit below nbits is set in both.

   SPECIFICATION (see ../POSTCONDITIONS.md, "__bitmap_intersects")
   ---------------------------------------------------------
   bitmap_intersects_post at each RET: AL = 1 and bisect, or AL = 0 and not bisect, where
   bisect holds iff some full word k < q has w1 & w2 <> 0 or the low r bits of w1 & w2 in
   word q are not all 0. Word k of a bitmap is the 8-byte little-endian word at b + 8k; q =
   n/64, r = n mod 64 with n = nbits mod 2^32 (the argument is unsigned int). Only AL is
   specified: the kernel returns bool.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol __bitmap_intersects at 0xffffffff81618630 (92 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk___bitmap_intersects_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = b1, RSI = b2, RDX = nbits, RSP = rsp, memory m. No preconditions. Output:
   bitmap_intersects_post and RSP = rsp at the RETs 0xffffffff81618661 and ...868b. Memory
   and the callee-saved registers are unchanged.
   Proof:
     invariants at the word test 0xffffffff81618650 (RAX = k + 1, w1 & w2 = 0 below k) and
     the tail 0xffffffff81618662.
   bitmap_intersects_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk___bitmap_intersects_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem bitmap_intersects_nwc: forall s2 s1, lk___bitmap_intersects_amd64 s1 = lk___bitmap_intersects_amd64 s2.
Proof. reflexivity. Qed.

Theorem bitmap_intersects_welltyped: welltyped_prog x64typctx lk___bitmap_intersects_amd64.
Proof. exact welltyped. Qed.

Theorem bitmap_intersects_preserves_memory:
  forall_endstates lk___bitmap_intersects_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem bitmap_intersects_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk___bitmap_intersects_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* the first n bits of the bitmaps at b1 and b2 share a set bit *)
Definition bisect (m:memory) b1 b2 n :=
  (exists k, k < n/64 /\ word m b1 k .& word m b2 k <> 0) \/
  word m b1 (n/64) .& word m b2 (n/64) .& N.ones (n mod 64) <> 0.

Definition bitmap_intersects_post (m:memory) b1 b2 n rax :=
  rax mod 2^8 = 1 /\ bisect m b1 b2 n \/ rax mod 2^8 = 0 /\ ~ bisect m b1 b2 n.

Definition bitmap_intersects_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81618661 | 0xffffffff8161868b => true
  | _ => false
  end | _ => false end.

Definition bitmap_intersects_invs (m b1 b2 n rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81618630 => Some (s V_MEM64 = m /\ s R_RDI = b1 /\ s R_RSI = b2 /\ s R_RDX mod 2^32 = n /\ s R_RSP = rsp)
  | 0xffffffff81618650 => Some (s V_MEM64 = m /\ s R_RDI = b1 /\ s R_RSI = b2 /\ s R_RDX mod 2^32 = n /\ s R_RSP = rsp /\
       s R_R9 = n/64 + 1 /\ exists k, k < n/64 /\ s R_RAX = k + 1 /\ forall j, j < k -> word m b1 j .& word m b2 j = 0)
  | 0xffffffff81618662 => Some (s V_MEM64 = m /\ s R_RDI = b1 /\ s R_RSI = b2 /\ s R_RDX mod 2^32 = n /\ s R_RSP = rsp /\
       s R_R8 = n/64 /\ forall j, j < n/64 -> word m b1 j .& word m b2 j = 0)
  | 0xffffffff81618661 | 0xffffffff8161868b => Some (bitmap_intersects_post m b1 b2 n (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma low8_if': forall x (c:bool), (x << 8 .| (if c then 0 else 1)) mod 2^8 = if c then 0 else 1.
Proof. intros. apply low8_or. destruct c; reflexivity. Qed.

Theorem bitmap_intersects_correct_lift:
  forall s t s' x' m b1 b2 n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81618630,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (B1: s R_RDI = b1) (B2: s R_RSI = b2) (Hn: s R_RDX mod 2^32 = n) (RSP: s R_RSP = rsp),
  satisfies_all lk___bitmap_intersects_amd64 (bitmap_intersects_invs m b1 b2 n rsp) bitmap_intersects_exit ((x',s')::t).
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
    repeat x64_step; scan_subst; rewrite ?Hn in *; scan_bc; rewrite ?word_m8 in *.
      assert (K1: k + 1 = n/64). kfix BC0. lia.
        scan_refl. split. rewrite N.mod_small; lia.
        intros j J. destruct (N.lt_ge_cases j k). apply EQ; assumption. replace j with k by lia. assumption.
      assert (K1: k + 1 <> n/64). intro E. apply BC0. kfixg. lia.
        scan_refl. exists (k+1). split. lia. split. rewrite N.mod_small by lia. lia.
        intros j J. destruct (N.lt_ge_cases j k). apply EQ; assumption. replace j with k by lia. assumption.
      split; [|reflexivity]. left. split. reflexivity. left. exists k. split; assumption. }
  { destruct PRE as [MEM [B1 [B2 [Hn [RSP [R8 EQ]]]]]].
    assert (QL: n / 64 < 2^26) by (assert (n < 2^32) by (rewrite <- Hn; apply N.mod_lt; discriminate); apply N.Div0.div_lt_upper_bound; lia).
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. right. split. reflexivity.
        rewrite (r64_mod _ n Hn) in BC. unfold bisect. rewrite BC, ones_0_land.
        intros [[j [J H]]|H]. apply H, EQ, J. apply H. reflexivity.
      rewrite (r64_mod _ n Hn) in BC. unfold bitmap_intersects_post, bisect. rewrite low8_if', (tailmask _ n Hn BC), !word_plus by lia.
        split; [|reflexivity]. destruct (N.eqb_spec (word m b1 (n/64) .& word m b2 (n/64) .& N.ones (n mod 64)) 0).
          right. split. reflexivity. intros [[j [J H]]|H]. apply H, EQ, J. contradiction.
          left. split. reflexivity. right. assumption. }
Qed.

Theorem bitmap_intersects_correct:
  forall prog (SUB: lk___bitmap_intersects_amd64 ⊆2 prog)
         s t s' x' m b1 b2 n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81618630,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (B1: s R_RDI = b1) (B2: s R_RSI = b2) (Hn: s R_RDX mod 2^32 = n) (RSP: s R_RSP = rsp),
  satisfies_all prog (bitmap_intersects_invs m b1 b2 n rsp) bitmap_intersects_exit ((x',s')::t).
Proof. intros. lift_to_prog lk___bitmap_intersects_amd64 bitmap_intersects_invs bitmap_intersects_correct_lift. Qed.
