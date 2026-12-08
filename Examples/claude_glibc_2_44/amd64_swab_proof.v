(* swab -- swap adjacent bytes

   SEMANTICS
   ---------
   swab(from, to, n) copies the first n bytes of from to to with each adjacent
   pair of bytes swapped: to[2i] = from[2i+1] and to[2i+1] = from[2i].  glibc
   rounds n down to an even number (n & ~1) and does nothing if the result is
   <= 1 as a signed value, which covers n negative, 0 or 1.  It copies the
   pairs from the last one back to the first.  When n is odd, glibc's
   "something unspecified with the last byte" is in fact nothing: the last
   byte is never written.

   glibc 2.44 (GCC vectorized the loop) has two paths.  The scalar path, taken
   when len - 2 <= 5 or when to lies 1 to 15 bytes below from (the vector
   loads could overlap the stores), is the old loop: at 0x1c16a4 it reads
   from[j-1] and from[j-2] and writes to[j-2] and to[j-1], for j = len,
   len-2, ..., 2, then returns at 0x1c16be.  Otherwise, from 0x1c149a, it saves RBP, RBX and
   R12-R15, swaps 16 bytes at a time with SIMD shuffles (loop at 0x1c14f0),
   then one 8-byte block (0x1c15f7) and scalar tail pairs, and returns at
   0x1c168e.  This proof covers the scalar path only (see Precondition).

   SPECIFICATION (man 3 swab, Linux man-pages, Ubuntu 22.04)
   -------------------------------------------------------------

     SYNOPSIS
            #define _XOPEN_SOURCE       /* See feature_test_macros(7) */
            #include <unistd.h>
            void swab(const void *from, void *to, ssize_t n);

     DESCRIPTION
            The swab() function copies n bytes from the array pointed to by from to
            the array pointed to by to, exchanging adjacent  even  and  odd  bytes.
            This  function is used to exchange data between machines that have dif-
            ferent low/high byte ordering.

            This function does nothing when n is negative.  When n is positive  and
            odd, it handles n-1 bytes as above, and does something unspecified with
            the last byte.  (In other words, n should be even.)

     RETURN VALUE
            The swab() function returns no value.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_swab_proof.v (the glibc 2.35 proof of swab_amd64)
   by repair/port_proof.py.  Unchanged instructions: 6 of 12.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x1c1460, 38 -> 0x1c16be
   Not mapped automatically (changed code): 16
   Hand changes: rewrite of the invariants and loop script, scoped
     to the scalar path; swab_done and swab_len are unchanged.  2.44 adds a
     vectorized path (0x1c149a-0x1c168e) and moves the scalar loop to
     0x1c16a0-0x1c16bc, with the index in RAX and RDX (2.35: RDX only).
     * new scope precondition SMALL: swab_len n <= 6.  The entry case refutes
       the JBE fall-through (Some False at 0x1c1483) from it: n2 - 2 <= 4 < 5.
       That is the skill's False-invariant scoping; the vector path is not
       verified.
     * loop invariant at 0x1c16a4 (old offset 16 not mapped): adds RAX = j - 2
       and callee_saved s = cs.
     * swab_preserves_callee_saved removed (the vector path pushes and pops
       RBX, RBP, R12-R15, so noassign does not hold).  callee_saved s = cs is
       carried in every invariant and the postcondition instead.
     * swab_step replaced by swab_step2, which takes the store and load
       addresses (to + (j-2), 1 + to + (j-2), from ⊖ 1 + j, from + (j-2)) as
       hypotheses on their values mod 2^64.  It clears those hypotheses before
       any lia, and decides the address comparisons with add_mod_inj
       (addr_neq / addr_eq) instead of mlia; both mlia and lia ran out of
       time with the mod 2^64 hypotheses in context.  New lemma msub1_add.
     * entry case: x64_step is followed by set x := n & ~1; the JLE
       conditions go through cmp1_jle and toZ64_le1 as in 2.35.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol swab at Ghidra address 0x1c1460 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see swab_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = from, RSI = to (pointers), RDX = n (ssize_t, 64-bit signed);
            m = memory on entry.  Let n2 = n & ~1, and let len = n2 if n2 > 1
            (signed), else len = 0.
   Precondition (scope):  len <= 6 (swab_len n <= 6).  Then len - 2 <= 4, so
            the code always takes the scalar loop; the vector path entry at
            0x1c149a is cut by a False invariant at 0x1c1483 (the instruction
            after the JBE), which the proof refutes from this precondition.
            The vector path for len > 6 is not verified.
   Precondition:  no byte of from[0, len) lies in to[0, len).  (The man page
            doesn't say what happens when the arrays overlap.  glibc reads each
            source pair just before writing the destination pair, so for
            overlapping arrays the result depends on the copy order.)
   Output:  swab returns void.  On return, for every i with 2i+1 < len,
              m'[to+2i] = m[from+2i+1]  and  m'[to+2i+1] = m[from+2i],
            and every byte outside to[0, len) is unchanged.  In particular,
            memory is unchanged when n <= 1, and to[n-1] is not written when n
            is odd.  Addresses are taken mod 2^64.
   Frame:   RSP is unchanged at the RET, so control returns to the caller's
            return address.  RBX, RBP and R12-R15 hold their entry values at
            the RET (callee_saved s = cs, part of the postcondition; 2.35
            proved this with a separate noassign theorem, which no longer
            applies because the 2.44 vector path writes these registers).
 *)

Require Import Picinae_amd64.
Require Import swab_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import amd64_common.
Open Scope N.

Theorem swab_nwc: forall s2 s1, swab_amd64 s1 = swab_amd64 s2.
Proof. reflexivity. Qed.

Theorem swab_welltyped: welltyped_prog x64typctx swab_amd64.
Proof. Picinae_typecheck. Qed.

(* The scalar path's RET is at 0x1c16be; its loop head is at 0x1c16a4. *)
Definition swab_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x1c16be => true
  | _ => false
  end | _ => false end.

Definition swab_len (n:N) :=
  let n2 := N.land n 18446744073709551614 in
  if Z.leb (toZ 64 n2) 1 then 0 else n2.

(* Pairs at offsets [j, len) are done, and nothing outside to[j, len) changed. *)
Definition swab_done (m m':memory) (from to j len:N) :=
  (forall i, j <= 2*i -> 2*i+1 < len ->
     m' Ⓑ[to ⊕ 2*i] = m Ⓑ[from ⊕ (2*i+1)] /\ m' Ⓑ[to ⊕ (2*i+1)] = m Ⓑ[from ⊕ 2*i]) /\
  (forall a, ~ (j <= msub 64 a to < len) -> m' Ⓑ[a] = m Ⓑ[a]).

Lemma swab_len_lt: forall n, swab_len n < 2^63.
Proof.
  intro n. unfold swab_len.
  assert (X64: n .& 18446744073709551614 < 2^64).
    eapply N.le_lt_trans. apply N.land_le_r. reflexivity.
  destruct (Z.leb (toZ 64 (n .& 18446744073709551614)) 1) eqn:LE. reflexivity.
  rewrite toZ64_le1 in LE by assumption. apply Bool.orb_false_iff in LE.
  destruct LE as [_ LE]. apply N.leb_gt in LE. assumption.
Qed.

Lemma add_mod_inj:
  forall b x y, x < 2^64 -> y < 2^64 -> (b + x) mod 2^64 = (b + y) mod 2^64 -> x = y.
Proof.
  intros b x y X Y E.
  rewrite <- (msub_add_l (b + x) b x X eq_refl). apply msub_add_l; assumption.
Qed.

Ltac addr_neq := symmetry; apply N.eqb_neq; rewrite ?N.mod_mod by discriminate;
  let EQ := fresh "EQ" in intro EQ; apply add_mod_inj in EQ; lia.
Ltac addr_eq := symmetry; apply N.eqb_eq; rewrite ?N.mod_mod by discriminate; f_equal; lia.

Lemma swab_step2:
  forall m mm from to j len a0 a1 r0 r1,
  2 <= j -> j <= len -> len < 2^63 -> j mod 2 = 0 ->
  (forall i, i < len -> ~ (msub 64 (from ⊕ i) to < len)) ->
  a0 mod 2^64 = to ⊕ (j-2) -> a1 mod 2^64 = to ⊕ (j-1) ->
  r1 mod 2^64 = from ⊕ (j-1) -> r0 mod 2^64 = from ⊕ (j-2) ->
  swab_done m mm from to j len ->
  swab_done m (mm [Ⓑ a0 := mm Ⓑ[r1]] [Ⓑ a1 := mm Ⓑ[r0]]) from to (j - 2) len.
Proof.
  intros m mm from to j len a0 a1 r0 r1 J2 JL LEN EV NOV A0 A1 R1 R0 [PAIRS FRAME].
  rewrite <- (getmem_mod_l _ _ _ _ r1), <- (getmem_mod_l _ _ _ _ r0), R1, R0.
  rewrite <- (setmem_mod_l _ _ _ _ a1), <- (setmem_mod_l _ _ _ _ a0), A0, A1.
  clear A0 A1 R0 R1 a0 a1 r0 r1.
  assert (S1: mm Ⓑ[from ⊕ (j-1)] = m Ⓑ[from ⊕ (j-1)]).
    apply FRAME. intros [_ H]. apply (NOV (j-1)); [lia | exact H].
  assert (S0: mm Ⓑ[from ⊕ (j-2)] = m Ⓑ[from ⊕ (j-2)]).
    apply FRAME. intros [_ H]. apply (NOV (j-2)); [lia | exact H].
  rewrite S1, S0. split.
  - intros i I1 I2. rewrite !getmem1_setmem1.
    assert (B1: m Ⓑ[from ⊕ (j-1)] < 2^8) by apply getmem_bound.
    assert (B0: m Ⓑ[from ⊕ (j-2)] < 2^8) by apply getmem_bound.
    destruct (N.eq_dec (2*i) (j-2)) as [E|NE].
    + rewrite E.
      replace ((to ⊕ (j-2)) mod 2^64 =? (to ⊕ (j-1)) mod 2^64) with false by addr_neq.
      replace ((to ⊕ (j-2)) mod 2^64 =? (to ⊕ (j-2)) mod 2^64) with true by addr_eq.
      replace ((to ⊕ (j-2+1)) mod 2^64 =? (to ⊕ (j-1)) mod 2^64) with true by addr_eq.
      rewrite (N.mod_small (m Ⓑ[from ⊕ (j-1)])), (N.mod_small (m Ⓑ[from ⊕ (j-2)])) by assumption.
      replace (j-2+1) with (j-1) by lia. split; reflexivity.
    + assert (I3: j <= 2*i) by lia.
      replace ((to ⊕ 2*i) mod 2^64 =? (to ⊕ (j-1)) mod 2^64) with false by addr_neq.
      replace ((to ⊕ 2*i) mod 2^64 =? (to ⊕ (j-2)) mod 2^64) with false by addr_neq.
      replace ((to ⊕ (2*i+1)) mod 2^64 =? (to ⊕ (j-1)) mod 2^64) with false by addr_neq.
      replace ((to ⊕ (2*i+1)) mod 2^64 =? (to ⊕ (j-2)) mod 2^64) with false by addr_neq.
      apply PAIRS; assumption.
  - intros a NA. rewrite !getmem1_setmem1.
    replace (a mod 2^64 =? (to ⊕ (j-1)) mod 2^64) with false.
    replace (a mod 2^64 =? (to ⊕ (j-2)) mod 2^64) with false.
    apply FRAME. intro H. apply NA. lia.
    symmetry. apply N.eqb_neq. intro E. apply NA. rewrite (msub_add_l a to (j-2)); [clear E; lia|clear E; lia|rewrite E; apply N.mod_mod; discriminate].
    symmetry. apply N.eqb_neq. intro E. apply NA. rewrite (msub_add_l a to (j-1)); [clear E; lia|clear E; lia|rewrite E; apply N.mod_mod; discriminate].
Qed.

Lemma msub1_add: forall f j, 1 <= j -> (f ⊖ 1 + j) mod 2^64 = f ⊕ (j-1).
Proof.
  intros f j J. unfold msub. rewrite N.add_mod_idemp_l by discriminate. change (1 mod 2^64) with 1.
  rewrite <- (N.mod_add (f + (j-1)) 1 (2^64)) by discriminate.
  f_equal. lia.
Qed.

Definition callee_saved (s:store) := [s R_RBX; s R_RBP; s R_R12; s R_R13; s R_R14; s R_R15].

Definition postcondition (m from to n rsp:N) (cs:list N) (s:store) :=
  swab_done m (s V_MEM64) from to 0 (swab_len n) /\ s R_RSP = rsp /\ callee_saved s = cs.

Definition swab_invs (m from to n rsp:N) (cs:list N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x1c1460 => Some (s V_MEM64 = m /\ s R_RDI = from /\ s R_RSI = to /\ s R_RDX = n /\
               s R_RSP = rsp /\ callee_saved s = cs)
  | 0x1c16a4 => Some (s R_RDI = from /\ s R_RSI = to /\ s R_RSP = rsp /\ callee_saved s = cs /\
                exists j, s R_RDX = j /\ s R_RAX = j - 2 /\ j mod 2 = 0 /\ 2 <= j <= swab_len n /\
                          swab_done m (s V_MEM64) from to j (swab_len n))
  | 0x1c1483 => Some False
  | 0x1c16be => Some (postcondition m from to n rsp cs s)
  | _ => None
  end | _ => None end.

Theorem swab_correct:
  forall s t s' x' m from to n rsp cs
         (ENTRY: startof t (x',s') = (Addr 0x1c1460,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (FROM: s R_RDI = from) (TO: s R_RSI = to)
         (NN: s R_RDX = n) (RSP: s R_RSP = rsp) (CS: callee_saved s = cs)
         (SMALL: swab_len n <= 6)
         (NOV: forall i, i < swab_len n -> ~ (msub 64 (from ⊕ i) to < swab_len n)),
  satisfies_all swab_amd64 (swab_invs m from to n rsp cs) swab_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply swab_welltyped. intro MDL1.
  clear - PRE MDL1 NOV SMALL. rename t1 into t.
  destruct_inv 64 PRE.

  - (* entry *)
    destruct PRE as [MEM [FROM [TO [NN [RSP CS]]]]].
    assert (X64: n .& 18446744073709551614 < 2^64).
      eapply N.le_lt_trans. apply N.land_le_r. reflexivity.
    assert (XE: (n .& 18446744073709551614) mod 2 = 0).
      rewrite <- (N.land_ones _ 1), <- N.land_assoc. apply N.land_0_r.
    repeat x64_step.
    all: set (x := n .& 18446744073709551614) in *.
    + (* 0x1c1483: len > 6, excluded by SMALL *)
      rewrite cmp1_jle in BC by assumption.
      destruct (Z.leb (toZ 64 x) 1) eqn:LE; [simpl in BC; discriminate|].
      assert (SL: swab_len n = x) by (unfold swab_len; cbv zeta; fold x; rewrite LE; reflexivity).
      rewrite toZ64_le1 in LE by assumption. apply Bool.orb_false_iff in LE.
      destruct LE as [LE1 _]. apply N.ltb_ge in LE1.
      assert (M2: x ⊖ 2 = x - 2) by (apply msub_add_l; [lia | f_equal; lia]).
      rewrite M2 in BC0. replace (x - 2 <? 5) with true in BC0 by (symmetry; apply N.ltb_lt; lia).
      destruct (x =? 7); discriminate.
    + (* loop entry *)
      rewrite cmp1_jle in BC by assumption.
      destruct (Z.leb (toZ 64 x) 1) eqn:LE; [simpl in BC; discriminate|].
      assert (SL: swab_len n = x) by (unfold swab_len; cbv zeta; fold x; rewrite LE; reflexivity).
      rewrite toZ64_le1 in LE by assumption. apply Bool.orb_false_iff in LE.
      destruct LE as [LE1 LE2]. apply N.ltb_ge in LE1. apply N.leb_gt in LE2.
      split; [assumption|]. split; [assumption|]. split; [assumption|].
      split; [rewrite <- CS; reflexivity|].
      exists x. rewrite SL, MEM. split; [reflexivity|]. split.
        apply msub_add_l; [lia | f_equal; lia].
      split; [assumption|]. split; [lia|].
      split; [intros i I1 I2; lia | intros a _; reflexivity].
    + (* n2 <= 1: nothing to do *)
      rewrite cmp1_jle in BC by assumption.
      destruct (Z.leb (toZ 64 x) 1) eqn:LE; [|simpl in BC; discriminate].
      assert (SL: swab_len n = 0) by (unfold swab_len; cbv zeta; fold x; rewrite LE; reflexivity).
      rewrite SL, MEM. split; [|split; [assumption | rewrite <- CS; reflexivity]].
      split; [intros i I1 I2; lia | intros a _; reflexivity].

  - (* loop *)
    destruct PRE as [FROM [TO [RSP [CS [j [RDX [RAX [EVEN [J DONE]]]]]]]]].
    pose proof (swab_len_lt n) as LEN.
    repeat x64_step.
    + (* exit: j = 2 *)
      apply N.eqb_eq in BC.
      split; [|split; [assumption | rewrite <- CS; reflexivity]].
      rewrite <- BC. apply swab_step2; first [assumption | reflexivity | apply msub1_add; lia | f_equal; lia | lia].
    + (* next pair *)
      apply N.eqb_neq in BC.
      split; [reflexivity|]. split; [reflexivity|]. split; [assumption|].
      split; [rewrite <- CS; reflexivity|].
      exists (j - 2). split; [reflexivity|]. split.
        apply msub_add_l; [lia | f_equal; lia].
      split; [lia|]. split; [lia|].
      apply swab_step2; first [assumption | reflexivity | apply msub1_add; lia | f_equal; lia | lia].
Qed.
