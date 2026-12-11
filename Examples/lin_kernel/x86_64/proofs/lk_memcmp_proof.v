(* memcmp -- Compare two memory areas
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Compare two memory areas. memcmp(cs, ct, count) compares count bytes; this build (no
   __HAVE_ARCH_MEMCMP) compares 8-byte words while at least 8 bytes remain, then bytes, and
   returns the difference of the first differing bytes as unsigned char.

   SPECIFICATION (see ../POSTCONDITIONS.md, "memcmp")
   --------------------------------------------
   memcmp_post: there is an i such that bytes 0..i-1 of p and q are equal (eq_upto), and
   either i = n and RAX = 0, or i < n, p[i] <> q[i] and RAX = (p[i] - q[i]) mod 2^32 (the
   int difference, upper half zero). Addresses are taken mod 2^64; no termination claim
   (partial correctness).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol memcmp at 0xffffffff81ec5740 (64 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_memcmp_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = p, RSI = q, RDX = n (size_t), RSP = rsp, memory m. No preconditions. Output:
   memcmp_post and RSP = rsp at the RETs 0xffffffff81ec577c and ...577f. Memory and callee-
   saved registers are unchanged.
   Proof:
     invariants at the word-loop test 0xffffffff81ec5756 (RDI = p + o, RSI = q + o, RDX = n
     - o, first o bytes equal) and the byte loop 0xffffffff81ec576e (RCX = c, o + c < n).
     Equal 8-byte words give 8 equal bytes (eq_upto_8, via load8_byte).
   memcmp_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_memcmp_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap lk_swar.
Open Scope N.

Theorem memcmp_nwc: forall s2 s1, lk_memcmp_amd64 s1 = lk_memcmp_amd64 s2.
Proof. reflexivity. Qed.

Theorem memcmp_welltyped: welltyped_prog x64typctx lk_memcmp_amd64.
Proof. exact welltyped. Qed.

Theorem memcmp_preserves_memory:
  forall_endstates lk_memcmp_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem memcmp_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_memcmp_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition eq_upto (m:memory) p q k := forall j, j < k -> m Ⓑ[p + j] = m Ⓑ[q + j].

Definition memcmp_post (m:memory) p q n rax :=
  exists i, eq_upto m p q i /\
   (i = n /\ rax = 0 \/
    i < n /\ m Ⓑ[p + i] <> m Ⓑ[q + i] /\ rax = msub 32 (m Ⓑ[p + i]) (m Ⓑ[q + i])).

Definition memcmp_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec577c | 0xffffffff81ec577f => true
  | _ => false
  end | _ => false end.

Definition memcmp_invs (m p q n rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81ec5740 => Some (s V_MEM64 = m /\ s R_RDI = p /\ s R_RSI = q /\ s R_RDX = n /\ s R_RSP = rsp)
  | 0xffffffff81ec5756 => Some (s V_MEM64 = m /\ s R_RSP = rsp /\ n < 2^64 /\
       exists o, o <= n /\ s R_RDI = p ⊕ o /\ s R_RSI = q ⊕ o /\ s R_RDX = n - o /\ eq_upto m p q o)
  | 0xffffffff81ec576e => Some (s V_MEM64 = m /\ s R_RSP = rsp /\ n < 2^64 /\
       exists o c, o + c < n /\ s R_RDI = p ⊕ o /\ s R_RSI = q ⊕ o /\ s R_RDX = n - o /\ s R_RCX = c /\ eq_upto m p q (o + c))
  | 0xffffffff81ec577c | 0xffffffff81ec577f => Some (memcmp_post m p q n (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma ja7_le: forall x, ((if x <? 7 then 1 else 0) .| (if x =? 7 then 1 else 0)) .^ 1 = 0 -> x <= 7.
Proof. intros x H. destruct (N.ltb_spec x 7), (N.eqb_spec x 7); simpl in H; try discriminate; lia. Qed.

Lemma ja7_gt: forall x p, ((if x <? 7 then 1 else 0) .| (if x =? 7 then 1 else 0)) .^ 1 = N.pos p -> 7 < x.
Proof. intros x p H. destruct (N.ltb_spec x 7), (N.eqb_spec x 7); simpl in H; try discriminate; lia. Qed.

Lemma msub8: forall x, 8 <= x -> x < 2^64 -> msub 64 x 8 = x - 8.
Proof. intros. replace x with ((x-8)+8) at 1 by lia. rewrite add_msub_r. apply N.mod_small. lia. Qed.

Lemma msub32_diag: forall (m:memory) a, msub 32 (m Ⓑ[a]) (m Ⓑ[a]) = 0.
Proof. intros. pose proof (byte_lt m a). unfold msub. change (2^32) with 4294967296 in *. change (2^8) with 256 in *. lia. Qed.

Lemma eq_upto_S: forall m p q k, eq_upto m p q k -> m Ⓑ[p + k] = m Ⓑ[q + k] -> eq_upto m p q (k+1).
Proof. intros m p q k EU E j J. destruct (N.lt_ge_cases j k). apply EU; assumption. replace j with k by lia. assumption. Qed.

Lemma eq_upto_8: forall m p q o, eq_upto m p q o -> m Ⓠ[p + o] = m Ⓠ[q + o] -> eq_upto m p q (o+8).
Proof.
  intros m p q o EU E j J. destruct (N.lt_ge_cases j o). apply EU; assumption.
  replace (p + j) with (p + o + (j - o)) by lia. replace (q + j) with (q + o + (j - o)) by lia.
  rewrite <- !load8_byte by lia. rewrite E. reflexivity.
Qed.

Theorem memcmp_correct_lift:
  forall s t s' x' m p q n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5740,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (P: s R_RDI = p) (Q: s R_RSI = q) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp),
  satisfies_all lk_memcmp_amd64 (memcmp_invs m p q n rsp) memcmp_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [P [Q [Hn RSP]]]].
    assert (NB: n < 2^64) by (rewrite <- Hn; apply MDL1 with (v:=R_RDX); reflexivity).
    assert (PB: p < 2^64) by (rewrite <- P; apply MDL1 with (v:=R_RDI); reflexivity).
    assert (QB: q < 2^64) by (rewrite <- Q; apply MDL1 with (v:=R_RSI); reflexivity).
    repeat x64_step; scan_subst; scan_bc.
    scan_refl. exists 0. split. lia. split. mlia. split. mlia. split. lia. intros j J; lia. }
  { destruct PRE as [MEM [RSP [NB [o [ON [P [Q [Hn EU]]]]]]]].
    repeat x64_step; scan_subst; scan_bc.
      split; [|reflexivity]. exists n. replace n with o at 1 by lia. split. assumption. left. split; reflexivity.
      apply ja7_le in BC. scan_refl. exists o, 0. split. lia. split. reflexivity. split. reflexivity. split. reflexivity.
        split. reflexivity. rewrite N.add_0_r. assumption.
      apply ja7_gt in BC. scan_refl. exists (o+8). split. lia. split. mlia. split. mlia. split. rewrite msub8 by lia. lia.
        apply eq_upto_8; assumption.
      apply ja7_gt in BC. scan_refl. exists o, 0. split. lia. split. reflexivity. split. reflexivity. split. reflexivity.
        split. reflexivity. rewrite N.add_0_r. assumption. }
  { destruct PRE as [MEM [RSP [NB [o [c [OC [P [Q [Hn [CX EU]]]]]]]]]].
    repeat x64_step; scan_subst; scan_bc; rewrite <- ?N.add_assoc in *.
      rewrite scan_msub1 in BC0 by lia. rewrite BC, msub32_diag.
        split; [|reflexivity]. exists n. split. replace n with (o + c + 1) by lia. apply eq_upto_S; assumption.
        left. split; reflexivity.
      assert (C1: o + c + 1 < n). assert (n - o - 1 <> c) by (intro E; apply BC0; rewrite scan_msub1 by lia; assumption). lia.
        scan_refl. exists o, (c+1). split. lia. split. reflexivity. split. reflexivity. split. reflexivity.
        split. rewrite N.add_comm. apply N.mod_small. lia. rewrite N.add_assoc. apply eq_upto_S; assumption.
      split; [|reflexivity]. exists (o+c). split. assumption. right. split. assumption. split. assumption. reflexivity. }
Qed.

Theorem memcmp_correct:
  forall prog (SUB: lk_memcmp_amd64 ⊆2 prog)
         s t s' x' m p q n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5740,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (P: s R_RDI = p) (Q: s R_RSI = q) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp),
  satisfies_all prog (memcmp_invs m p q n rsp) memcmp_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_memcmp_amd64 memcmp_invs memcmp_correct_lift. Qed.
