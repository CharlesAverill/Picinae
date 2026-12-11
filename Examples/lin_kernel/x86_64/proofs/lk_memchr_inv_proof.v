(* memchr_inv -- find the first byte that is not a given value
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   memchr_inv(start, c, bytes) returns the address of the first byte of
   start[0, bytes) that differs from (u8)c, or NULL if there is none.  Buffers of at
   most 16 bytes are scanned bytewise.  Longer ones are scanned bytewise up to an
   8-byte boundary, then one qword at a time against c * 0x0101010101010101, then
   bytewise over the tail.  A qword that differs is rescanned bytewise.

   SPECIFICATION (see ../POSTCONDITIONS.md, "memchr_inv")
   ------------------------------------------------------
     lib/string.c:
         /**
          * memchr_inv - Find an unmatching character in an area of memory.
          * ...
          * returns the address of the first character other than @c, or %NULL
          * if the whole buffer contains just @c.
          */
   Postcondition mci_post, with v = c mod 2^8: either RAX = start ⊕ i for the least
   i < bytes with start[i] <> v, or every byte of start[0, bytes) is v and RAX = 0.
   Addresses wrap mod 2^64; if the buffer does not wrap, a found address is never 0.
   No precondition is needed.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol memchr_inv at 0xffffffff81ec58c0 (199 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_memchr_inv_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = start, RSI = c, RDX = bytes.
   Output:  At each RET, mci_post (RAX).
   Frame:   Memory and the callee-saved registers are not modified.
   Invariants: short loop 0xffffffff81ec5973, unaligned head 0xffffffff81ec58e6,
     qword loop 0xffffffff81ec591a, rescan 0xffffffff81ec594a, tail
     0xffffffff81ec5940.  Lemmas qword_all and qword_bytes relate a qword compare
     against v * 0x0101010101010101 to its eight bytes.
   memchr_inv_correct holds in any program that contains this function at its
   address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_memchr_inv_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset.
Open Scope N.

Theorem memchr_inv_nwc: forall s2 s1, lk_memchr_inv_amd64 s1 = lk_memchr_inv_amd64 s2.
Proof. reflexivity. Qed.

Theorem memchr_inv_welltyped: welltyped_prog x64typctx lk_memchr_inv_amd64.
Proof. exact welltyped. Qed.

Theorem memchr_inv_preserves_memory:
  forall_endstates lk_memchr_inv_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem memchr_inv_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_memchr_inv_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* p[0..k) all equal v *)
Definition allv (m:memory) (p k v:N) := forall j, j < k -> m Ⓑ[p ⊕ j] = v.

Definition rep8 := 0x0101010101010101.

Definition mci_post (m:memory) (p n v r:N) :=
  (exists i, i < n /\ allv m p i v /\ m Ⓑ[p ⊕ i] <> v /\ r = p ⊕ i) \/
  (allv m p n v /\ r = 0).

Ltac ex256 c :=
  let IN := fresh "IN" in
  assert (IN: In c (map N.of_nat (seq 0 256))) by
    (apply in_map_iff; exists (N.to_nat c); split; [apply N2Nat.id | apply in_seq; lia]);
  repeat destruct IN as [<-|IN]; [vm_compute; reflexivity..|destruct IN].

(* eight bytes equal to v make the qword v * 0x0101..01 *)
Lemma qword_all: forall m p v, v < 256 -> allv m p 8 v -> m Ⓠ[p] = v * rep8.
Proof.
  intros m p v VL AV.
  assert (G: forall k, k < 8 -> getbyte m (p+k) 64 = v).
    intros k K. rewrite <- (getmem_1 64 LittleE), byte_plus. apply AV, K.
  change (getmem 64 LittleE 8 m p) with
    (getmem 64 LittleE (N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (N.succ 0)))))))) m p).
  rewrite !getmem_succ, getmem_0.
  repeat match goal with |- context [N.succ ?x] => replace (N.succ x) with (x+1) by lia end.
  rewrite <- !N.add_assoc. rewrite !G by lia.
  rewrite <- (N.add_0_r p), G by lia.
  clear G AV. unfold rep8. ex256 v.
Qed.

Lemma land_m8: forall x, x < 2^64 -> N.land x 18446744073709551608 = x - x mod 8.
Proof.
  intros x X.
  replace (x - x mod 8) with (N.shiftl (N.shiftr x 3) 3) by
    (rewrite N.shiftl_mul_pow2, N.shiftr_div_pow2; change (2^3) with 8;
     pose proof (N.div_mod x 8 ltac:(discriminate)); lia).
  replace 18446744073709551608 with (N.shiftl (N.ones 61) 3) by reflexivity.
  apply N.bits_inj; intro i. rewrite N.land_spec.
  destruct (N.lt_ge_cases i 3).
    rewrite !N.shiftl_spec_low by lia. apply Bool.andb_false_r.
    rewrite !N.shiftl_spec_high by lia. rewrite N.shiftr_spec'. replace (i-3+3) with i by lia.
    destruct (N.lt_ge_cases (i-3) 61).
      rewrite N.ones_spec_low by lia. apply Bool.andb_true_r.
      rewrite N.ones_spec_high by lia. rewrite Bool.andb_false_r. symmetry.
      apply (bound_hibits_zero 64); [assumption|lia].
Qed.

Lemma cmp_gt: forall n k, (if n <? k then 1 else 0) .| (if n =? k then 1 else 0) = 0 -> k < n.
Proof. intros n k H. destruct (N.ltb_spec n k), (N.eqb_spec n k); try discriminate. lia. Qed.

Lemma cmp_le: forall n k q, (if n <? k then 1 else 0) .| (if n =? k then 1 else 0) = N.pos q -> n <= k.
Proof. intros n k q H. destruct (N.ltb_spec n k), (N.eqb_spec n k); try lia. discriminate. Qed.

(* and conversely: a qword equal to v * 0x0101..01 has every byte equal to v *)
Lemma qword_bytes: forall m p v, v < 256 -> m Ⓠ[p] = v * rep8 -> allv m p 8 v.
Proof.
  intros m p v VL Q.
  change (getmem 64 LittleE 8 m p) with
    (getmem 64 LittleE (N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (N.succ 0)))))))) m p) in Q.
  rewrite !getmem_succ, getmem_0 in Q.
  assert (E: v * rep8 = cbits (cbits (cbits (cbits (cbits (cbits (cbits (cbits 0 8 v) 8 v) 8 v) 8 v) 8 v) 8 v) 8 v) 8 v)
    by (unfold rep8; ex256 v).
  rewrite E in Q. clear E.
  assert (GB: forall x, getbyte m x 64 < 2^8) by (intro x; rewrite <- (getmem_1 64 LittleE); apply getmem_bound).
  assert (V8: v < 2^8) by (change (2^8) with 256; assumption).
  repeat match goal with H: cbits _ 8 _ = cbits _ 8 _ |- _ =>
    let H' := fresh "B" in destruct (cbits_equals _ _ _ _ _ H (GB _) V8) as [? H']; clear H end.
  intros j J.
  assert (JC: j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7) by lia.
  rewrite <- byte_plus, getmem_1.
  repeat destruct JC as [-> | JC]; try (exfalso; lia);
    match goal with H: getbyte m ?x 64 = v |- getbyte m ?y 64 = v => replace y with x by lia; exact H end.
Qed.

Lemma qword_plus: forall (m:memory) a b, m Ⓠ[a + b] = m Ⓠ[a ⊕ b].
Proof. intros. symmetry. apply getmem_mod_l. Qed.

Lemma rep_lt: forall v, v < 256 -> v * rep8 < 2^64.
Proof. intros. unfold rep8. change (2^64) with 18446744073709551616. lia. Qed.

Lemma allv_add8: forall m p i v, allv m p i v -> allv m (p ⊕ i) 8 v -> allv m p (i+8) v.
Proof.
  intros m p i v A B j J. destruct (N.lt_ge_cases j i). apply A; assumption.
  rewrite <- (B (j-i)) by lia. f_equal. rewrite N.Div0.add_mod_idemp_l. f_equal. lia.
Qed.

Lemma allv_shift: forall m p i k v, allv m p (i+k) v -> allv m (p ⊕ i) k v.
Proof.
  intros m p i k v A j J. rewrite <- (A (i+j)) by lia.
  f_equal. rewrite N.Div0.add_mod_idemp_l. f_equal. lia.
Qed.

Lemma modM_inj: forall x y, 0 < x <= 2^64 -> 0 < y <= 2^64 -> x mod 2^64 = y mod 2^64 -> x = y.
Proof.
  intros x y X Y E.
  destruct (N.eq_dec x (2^64)) as [->|NX], (N.eq_dec y (2^64)) as [->|NY].
    reflexivity.
    rewrite N.mod_same, (N.mod_small y) in E by (discriminate || lia). lia.
    rewrite N.mod_same, (N.mod_small x) in E by (discriminate || lia). lia.
    rewrite !N.mod_small in E by lia. assumption.
Qed.

Lemma head_bound: forall p, p < 2^64 -> p + (8 - p mod 8) <= 2^64.
Proof.
  intros p PL. pose proof (N.div_mod p 8 ltac:(discriminate)) as D.
  pose proof (N.mod_lt p 8 ltac:(discriminate)).
  assert (p / 8 < 2^61) by (apply N.Div0.div_lt_upper_bound; change (8*2^61) with (2^64); assumption).
  change (2^64) with (8*2^61). lia.
Qed.

Lemma allv_succ: forall m p k v, allv m p k v -> m Ⓑ[p ⊕ k] = v -> allv m p (k+1) v.
Proof.
  intros m p k v A E j J. destruct (N.lt_ge_cases j k). apply A; assumption.
  replace j with k by lia. assumption.
Qed.

Definition mci_exit (t:trace) :=
  match t with (Addr x,_)::_ => match x with
  | 0xffffffff81ec5945 | 0xffffffff81ec595a | 0xffffffff81ec5978
  | 0xffffffff81ec5982 | 0xffffffff81ec5986 => true
  | _ => false
  end | _ => false end.

Definition mci_invs (m p c n:N) (t:trace) :=
  let v := c mod 2^8 in
  match t with (Addr x,s)::_ => match x with
  | 0xffffffff81ec58c0 => Some (s V_MEM64 = m /\ s R_RDI = p /\ s R_RSI = c /\ s R_RDX = n)
  (* short buffer (n <= 16), byte loop *)
  | 0xffffffff81ec5973 => Some (s V_MEM64 = m /\ s R_RDI = c mod 2^32 /\ s R_RDX = p ⊕ n /\
                            exists i, s R_RAX = p ⊕ i /\ i < n /\ n <= 16 /\ allv m p i v)
  (* unaligned head *)
  | 0xffffffff81ec58e6 => Some (s V_MEM64 = m /\ s R_RDI = c mod 2^32 /\ s R_RSI = c /\
                            s R_RDX = n /\ s R_RCX = p /\ 16 < n /\ 0 < p mod 8 /\
                            s R_R9 = 8 - p mod 8 /\ s R_R8 = p ⊕ (8 - p mod 8) /\
                            exists i, s R_RAX = p ⊕ i /\ i < 8 - p mod 8 /\ allv m p i v)
  (* aligned qword loop; q = length of the head *)
  | 0xffffffff81ec591a => Some (s V_MEM64 = m /\ s R_RDI = c mod 2^32 /\ s R_RSI = v * rep8 /\
                            exists q w, q < 8 /\ 16 < n /\ s R_RDX = n - q /\
                            s R_RAX = p ⊕ (n - (n - q) mod 8) /\
                            s R_RCX = p ⊕ (q + 8*w) /\ q + 8*w + 8 <= n - (n - q) mod 8 /\
                            allv m p (q + 8*w) v)
  (* rescan of the qword at i that differs *)
  | 0xffffffff81ec594a => Some (s V_MEM64 = m /\ s R_RDI = c mod 2^32 /\
                            exists i j, s R_RCX = p ⊕ (i + j) /\ s R_RAX = p ⊕ (i + 8) /\ j < 8 /\
                            i + 8 <= n /\ allv m p (i + j) v /\ m Ⓠ[p ⊕ i] <> v * rep8)
  (* tail bytes after the qwords *)
  | 0xffffffff81ec5940 => Some (s V_MEM64 = m /\ s R_RDI = c mod 2^32 /\ s R_RDX = p ⊕ n /\
                            exists i, s R_RAX = p ⊕ i /\ i < n /\ allv m p i v)
  | 0xffffffff81ec595a | 0xffffffff81ec5945 | 0xffffffff81ec5978
  | 0xffffffff81ec5982 | 0xffffffff81ec5986 => Some (mci_post m p n v (s R_RAX))
  | _ => None
  end | _ => None end.

(* lia without the register equations and the c mod 2^k terms, which make it slow *)
Ltac lia2 :=
  repeat match goal with
  | H: ?s _ = _ |- _ => match type of s with store => clear H end
  | H: context [N.modulo _ (2^8)] |- _ => clear H
  | H: context [N.modulo _ (2^32)] |- _ => clear H
  | H: context [getmem _ _ _ _ _] |- _ => clear H
  | H: models _ _ |- _ => clear H
  end; lia.

Theorem memchr_inv_correct_lift:
  forall s t s' x' m p c n
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec58c0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (P: s R_RDI = p) (C: s R_RSI = c) (N: s R_RDX = n),
  satisfies_all lk_memchr_inv_amd64 (mci_invs m p c n) mci_exit ((x',s')::t).
Proof.
  intros.
  assert (PL: p < 2^64) by (rewrite <- P; apply (MDL R_RDI 64), eq_refl).
  assert (NL: n < 2^64) by (rewrite <- N; apply (MDL R_RDX 64), eq_refl).
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 PL NL. rename t1 into t.
  destruct_inv 64 PRE.

  (* entry *)
  destruct PRE as [MEM [P [C N]]].
  assert (P0: p ⊕ 0 = p) by (rewrite N.add_0_r; apply N.mod_small, PL).
  repeat x64_step; eqb_to_prop_lk;
    try match goal with H: _ .| _ = 0 |- _ => apply cmp_gt in H
                      | H: _ .| _ = N.pos _ |- _ => apply cmp_le in H end.
    (* long, aligned *)
    repeat (split; [reflexivity || assumption|]). exists 0, 0.
    split. lia2. split. assumption. split. symmetry. apply N.sub_0_r. split.
      rewrite land_m8 by assumption. rewrite N.sub_0_r, N.add_comm. reflexivity.
    split. symmetry. assumption. split. lia2. intros j J; lia2.
    (* long, unaligned *)
    assert (R9: msub 32 8 (p mod 8) = 8 - p mod 8) by
      (unfold msub; change (2^32) with 4294967296; pose proof (N.mod_lt p 8); lia2).
    repeat (split; [reflexivity || assumption|]). split. lia2. split. assumption.
    split. rewrite R9. f_equal. pose proof (N.mod_lt p 8); lia2.
    exists 0. split. symmetry. assumption. split. lia2. intros j J; lia2.
    (* n = 0 *)
    right. split. intros j J; lia2. reflexivity.
    (* short *)
    repeat (split; [reflexivity || assumption|]).
    split. rewrite (N.mod_small n) by lia2. rewrite N.add_comm. reflexivity.
    exists 0. split. symmetry. assumption. split. lia2. split. assumption. intros j J; lia2.

  (* unaligned head *)
  destruct PRE as [MEM [RDI [RSI [RDX [RCX [N16 [PM [R9 [R8 [i [RAX [IL AV]]]]]]]]]]]].
  assert (PR: p mod 8 < 8) by (apply N.mod_lt; discriminate).
  assert (HB: p + (8 - p mod 8) <= 2^64) by (apply head_bound, PL).
  assert (PI: p ⊕ i = p + i) by (apply N.mod_small; lia2).
  rewrite PI in RAX.
  repeat x64_step; eqb_to_prop_lk; rewrite ?byte_plus, ?PI in *.
    (* head done: enter the qword loop with q = 8 - p mod 8 *)
    assert (SUB: n ⊖ (8 - p mod 8) = n - (8 - p mod 8)) by (clear - NL N16 PR; mlia).
    assert (I1: i + 1 = 8 - p mod 8).
      apply modM_inj in BC0; [lia2|lia2|lia2].
    repeat (split; [reflexivity|]). exists (8 - p mod 8), 0.
    split. lia2. split. assumption. split. assumption. split.
      rewrite SUB, land_m8 by lia2. f_equal. clear - PR N16 NL. lia2.
    split. f_equal. lia2. split. clear - PR N16. lia2.
    rewrite N.add_0_r, <- I1. apply allv_succ. assumption. rewrite PI. symmetry. assumption.
    (* next head byte *)
    repeat (split; [reflexivity || assumption|]). exists (i+1).
    split. f_equal. lia2. split. assert (i + 1 <> 8 - p mod 8) by (intro E; apply BC0; f_equal; lia2). lia2.
    apply allv_succ. assumption. rewrite PI. symmetry. assumption.
    (* mismatch at an address that is 0: impossible *)
    exfalso. rewrite (proj1 (proj1 (N.eq_add_0 _ _) BC0)) in PM. vm_compute in PM. discriminate.
    (* mismatch *)
    left. exists i. split. lia2. split. assumption. split. rewrite PI. intro E; apply BC; symmetry; assumption.
    symmetry. assumption.

  (* aligned qword loop *)
  destruct PRE as [MEM [RDI [RSI [q [w [QL [N16 [RDX [RAX [RCX [WB AV]]]]]]]]]]].
  assert (VL: c mod 2^8 < 256) by (apply N.mod_lt; discriminate).
  pose proof (rep_lt _ VL) as RL.
  pose proof (N.div_mod (n - q) 8 ltac:(discriminate)) as DM.
  pose proof (N.mod_lt (n - q) 8 ltac:(discriminate)) as DML.
  repeat x64_step; eqb_to_prop_lk;
    try rewrite <- N.add_assoc, (N.mod_small (c mod 2^8 * rep8)) in BC by exact RL;
    rewrite ?qword_plus in BC.
    (* qwords end exactly at n: all bytes equal *)
    assert (E: 8 + q + 8*w = n - (n - q) mod 8) by (rewrite !N.mod_small in BC0 by lia2; assumption).
    right. split; [|reflexivity].
    replace n with (q + 8*w + 8) by lia2. apply allv_add8. assumption. apply qword_bytes; assumption.
    (* tail bytes remain *)
    assert (E: 8 + q + 8*w = n - (n - q) mod 8) by (rewrite !N.mod_small in BC0 by lia2; assumption).
    split. reflexivity. split. assumption. split. f_equal. lia2.
    exists (q + 8*w + 8). split. f_equal. lia2. split. lia2.
    apply allv_add8. assumption. apply qword_bytes; assumption.
    (* next qword *)
    assert (NE: 8 + q + 8*w <> n - (n - q) mod 8) by (intro E; apply BC0; rewrite E; apply N.mod_small; lia2).
    repeat (split; [reflexivity || assumption|]). exists q, (w+1).
    split. assumption. split. assumption. split. assumption. split. reflexivity.
    split. f_equal. lia2. split. lia2.
    replace (q + 8*(w+1)) with (q + 8*w + 8) by lia2.
    apply allv_add8. assumption. apply qword_bytes; assumption.
    (* this qword differs *)
    repeat (split; [reflexivity || assumption|]). exists (q + 8*w), 0.
    split. f_equal. lia2. split. f_equal. lia2. split. lia2. split. lia2.
    split. rewrite N.add_0_r. assumption. assumption.

  (* tail bytes *)
  destruct PRE as [MEM [RDI [RDX [i [RAX [IL AV]]]]]].
  repeat x64_step; eqb_to_prop_lk; rewrite ?byte_plus in *.
    (* last byte matched *)
    right. split; [|reflexivity].
    replace n with (i+1) by (rewrite N.mod_small in BC0 by lia2; lia2).
    apply allv_succ. assumption. symmetry. assumption.
    (* next byte *)
    repeat (split; [reflexivity || assumption|]). exists (i+1). split. f_equal. lia2. split.
    assert (i+1 <> n) by (intro E; apply BC0; rewrite N.mod_small; lia2). lia2.
    apply allv_succ. assumption. symmetry. assumption.
    (* mismatch *)
    left. exists i. split. assumption. split. assumption. split.
    intro E; apply BC; symmetry; assumption. reflexivity.

  (* rescan of a differing qword *)
  destruct PRE as [MEM [RDI [i [j [RCX [RAX [JL [IN [AV NQ]]]]]]]]].
  assert (VL: c mod 2^8 < 256) by (apply N.mod_lt; discriminate).
  repeat x64_step; eqb_to_prop_lk; rewrite ?byte_plus in *;
    try rewrite <- N.add_assoc in BC.
    (* all eight bytes equal v: contradicts the qword compare *)
    exfalso. apply NQ. apply qword_all. assumption. apply allv_shift.
    replace (i+8) with (i+j+1) by lia2. apply allv_succ. assumption. symmetry. assumption.
    (* next byte *)
    repeat (split; [reflexivity || assumption|]). exists i, (j+1).
    split. f_equal. lia2. split. f_equal. lia2. split. lia2. split. assumption. split.
    replace (i+(j+1)) with (i+j+1) by lia2. apply allv_succ. assumption. symmetry. assumption.
    assumption.
    (* the differing byte *)
    left. exists (i+j). split. lia2. split. assumption. split.
    intro E; apply BC; symmetry; assumption. f_equal. lia2.

  (* short buffer *)
  destruct PRE as [MEM [RDI [RDX [i [RAX [IL [N16 AV]]]]]]].
  repeat x64_step; eqb_to_prop_lk; rewrite ?byte_plus in *.
    (* last byte matched *)
    right. split; [|reflexivity].
    replace n with (i+1) by (rewrite N.mod_small in BC0 by lia2; lia2).
    apply allv_succ. assumption. symmetry. assumption.
    (* next byte *)
    repeat (split; [reflexivity || assumption|]). exists (i+1). split. f_equal. lia2. split.
    assert (i+1 <> n) by (intro E; apply BC0; rewrite N.mod_small; lia2). lia2. split. assumption.
    apply allv_succ. assumption. symmetry. assumption.
    (* mismatch *)
    left. exists i. split. assumption. split. assumption. split.
    intro E; apply BC; symmetry; assumption. reflexivity.
Qed.

Theorem memchr_inv_correct:
  forall prog (SUB: lk_memchr_inv_amd64 ⊆2 prog)
         s t s' x' m p c n
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec58c0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (P: s R_RDI = p) (C: s R_RSI = c) (N: s R_RDX = n),
  satisfies_all prog (mci_invs m p c n) mci_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_memchr_inv_amd64 mci_invs memchr_inv_correct_lift. Qed.
