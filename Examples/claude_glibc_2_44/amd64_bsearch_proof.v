(* bsearch -- binary search of a sorted array

   SEMANTICS
   ---------
   bsearch(key, base, nmemb, size, compar) binary-searches the array
   base[0..nmemb) of size-byte elements.  It keeps a half-open window [l, u),
   initially [0, nmemb), and repeatedly calls compar(key, &base[(l+u)/2]).  A
   negative result shrinks the window to [l, mid), a positive one to
   [mid+1, u), and zero returns &base[mid].  An empty window returns NULL.

   bsearch is a NON-LEAF function that calls compar through a function pointer
   (CALL R14), so the comparator is arbitrary code.  We model it as an
   arbitrary program cmpprog placed at a fixed address C outside bsearch.  The
   verified program is bsearch_with cmpprog (bsearch's lifted code, plus
   cmpprog everywhere else).  The comparator is specified by a contract,
   cmp_contract: called from bsearch's call site, it returns there with RSP
   restored, the callee-saved registers and memory unchanged, and EAX (read as
   a signed int) equal to cmp key elt, for a fixed function cmp.  Following the
   call-return machinery of ../arm8_strcasecmp_proof.v, the comparator is
   subroutine 0 and bsearch is subroutine 1; perform_call applies the
   contract at the call site.

   SPECIFICATION (man 3 bsearch, Linux man-pages, Ubuntu 22.04)
   -------------------------------------------------------------

     SYNOPSIS
            #include <stdlib.h>
            void *bsearch(const void *key, const void *base,
                          size_t nmemb, size_t size,
                          int (*compar)(const void *, const void *));

     DESCRIPTION
            The  bsearch() function searches an array of nmemb objects, the initial
            member of which is pointed to by base, for a member  that  matches  the
            object  pointed  to  by  key.   The size of each member of the array is
            specified by size.

            The contents of the array should be in ascending sorted order according
            to the comparison function referenced by compar.  The compar routine is
            expected to have two arguments which point to the key object and to  an
            array  member,  in  that order, and should return an integer less than,
            equal to, or greater than zero if the  key  object  is  found,  respec-
            tively, to be less than, to match, or be greater than the array member.

     RETURN VALUE
            The  bsearch()  function  returns a pointer to a matching member of the
            array, or NULL if no match is found.  If there  are  multiple  elements
            that match the key, the element returned is unspecified.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_bsearch_proof.v (the glibc 2.35 proof of bsearch_amd64)
   by repair/port_proof.py.  Unchanged instructions: 18 of 44.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0x143680 -> 0x1472d0, 0x1436f9 -> 0x14735b
   Moved data / external addresses (from aligned instructions):
     0x1436bb -> 0x147300
   Not mapped automatically (changed code): 1324731, 1324761, 268435456
   Hand changes: full rewrite of the invariants and the proof script; the
     result spec (result_ok: a matching element, or NULL and no match) and the
     comparator contract are unchanged.  2.44 compiles a different loop: it
     builds a frame pointer, pushes all six callee-saved registers, spills key
     and compar to [RBP-0x38] / [RBP-0x40] (the call is CALL [RBP-0x40]), and
     keeps the window as a base element pointer R12 = elt lo and a count
     R14 = n (2.35: lo/hi indices), with mid = n >> 1 and the right window
     (n - 1) >> 1.
     * RET_SITE: 1324761 -> 0x14731a (the return address of CALL [RBP-0x40]).
     * outside: the frame is 80 bytes (2.35: 64); frame_ok holds the compar
       and key spills and the six saved registers.
     * loop invariant at 0x147300 (the 2.35 cut 1324731 is not mapped):
       exists lo n, RSP = sp-72, RBP = sp-8, R12 = elt lo, R13 = size,
       R14 = n, 0 < n, lo + n <= nmemb, everything below lo compares
       positive and everything in [lo+n, nmemb) compares negative.
     * the theorem drops the 2.35 bound on nmemb (NMB): the 2.44 loop never
       forms lo + hi, so no overflow bound is needed.
     * new lemmas elt_add, half_lt, half_sum, elt_succ (window arithmetic).

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol bsearch at Ghidra address 0x1472d0 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see bsearch_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = key, RSI = base, RDX = nmemb, RCX = size, R8 = compar = C;
            RSP = sp.  Let elt i = base + i*size (mod 2^64).
   Preconditions:  nmemb < 2^63 (so l+u never overflows); the array is
            "sorted according to compar" in the C standard's sense:
            cmp key (elt i) is sign-non-increasing in i (elements less than the
            key, then equal, then greater); and cmpprog meets cmp_contract.
   Output:  On return, RSP = sp; RBX, RBP and R12-R15 have their entry values;
            memory differs from entry memory only in bsearch's 80-byte stack
            frame below sp; and either
              RAX = elt i for some i < nmemb with cmp key (elt i) = 0, or
              RAX = 0 (NULL) and cmp key (elt i) <> 0 for every i < nmemb.
            (Partial correctness.)
 *)

Require Import Picinae_amd64.
Require Import bsearch_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common.
Import ListNotations.
Open Scope N.

Theorem bsearch_nwc: forall s2 s1, bsearch_amd64 s1 = bsearch_amd64 s2.
Proof. reflexivity. Qed.

Theorem bsearch_welltyped: welltyped_prog x64typctx bsearch_amd64.
Proof. Picinae_typecheck. Qed.

(* bsearch saves and restores the callee-saved registers; see the Post 1 invariant. *)

Definition C := 0x10000000.   (* the comparator's (arbitrary, fixed) entry address *)
Definition RET_SITE := 0x14731a.  (* return address of the CALL [RBP-0x40] *)

(* bsearch's code, with arbitrary code (cp) at every other address.  cp is
   total: any address outside bsearch holds some instruction, possibly a
   faulting one (an executable that leaves an address unmapped is modeled by
   an instruction raising an exception, which ends the trace without reaching
   an exit, so partial correctness is unaffected). *)
Definition bsearch_with (cp: store -> addr -> N * stmt) : program := fun s a =>
  match bsearch_amd64 s a with Some x => Some x | None => Some (cp s a) end.

Definition welltyped_code (cp: store -> addr -> N * stmt) :=
  forall s a, exists c', hastyp_stmt x64typctx x64typctx (snd (cp s a)) c'.

Lemma bsearch_with_welltyped:
  forall cp, welltyped_code cp -> welltyped_prog x64typctx (bsearch_with cp).
Proof.
  intros cp WT s a. unfold bsearch_with.
  pose proof (bsearch_amd64.welltyped s a) as H.
  destruct (bsearch_amd64 s a). exact H. destruct (cp s a) eqn:E. specialize (WT s a). rewrite E in WT. exact WT.
Qed.

Section Invariants.
  Variable cmp : N -> N -> Z.
  Variable sp : N.
  Variable mem : memory.
  Variable key base nmemb size : N.
  Variable rbx rbp r12 r13 r14 r15 : N.   (* callee-saved values on entry *)

  Definition elt (i:N) := base ⊕ i * size.

  (* Memory agrees with the entry memory outside bsearch's 80-byte stack frame
     (glibc 2.44: RBP and five more pushes, 24 bytes of locals holding key and
     compar, and the CALL's return-address slot). *)
  Definition outside (M:memory) :=
    forall a, ~ (msub 64 a (sp ⊖ 80) < 80) -> M Ⓑ[a] = mem Ⓑ[a].

  (* The frame's contents that bsearch relies on: key at [RBP-0x38] = sp-64,
     compar at [RBP-0x40] = sp-72, and the six saved registers. *)
  Definition frame_ok (M:memory) :=
    M Ⓠ[sp ⊖ 72] = C /\ M Ⓠ[sp ⊖ 64] = key /\
    M Ⓠ[sp ⊖ 48] = rbx /\ M Ⓠ[sp ⊖ 40] = r12 /\ M Ⓠ[sp ⊖ 32] = r13 /\
    M Ⓠ[sp ⊖ 24] = r14 /\ M Ⓠ[sp ⊖ 16] = r15 /\ M Ⓠ[sp ⊖ 8] = rbp /\ outside M.

  Definition result_ok (r:N) :=
    (exists i, i < nmemb /\ r = elt i /\ cmp key (elt i) = 0%Z) \/
    (r = 0 /\ forall i, i < nmemb -> cmp key (elt i) <> 0%Z).

  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    (* comparator (subroutine 0): entry at C, returns to RET_SITE *)
    | 268435456 => Inv 0 (s R_RDI = key /\ s R_RSI = base /\ s R_RSP = sp /\
                          s V_MEM64 = mem /\ mem Ⓠ[sp] = RET_SITE /\
                          s R_RBX = rbx /\ s R_RBP = rbp /\ s R_R12 = r12 /\
                          s R_R13 = r13 /\ s R_R14 = r14 /\ s R_R15 = r15)
    | 0x14731a => Post 0 (toZ 32 (s R_RAX mod 2^32) = cmp key base /\ s R_RSP = sp ⊕ 8 /\
                         s V_MEM64 = mem /\
                         s R_RBX = rbx /\ s R_RBP = rbp /\ s R_R12 = r12 /\
                         s R_R13 = r13 /\ s R_R14 = r14 /\ s R_R15 = r15)
    (* bsearch (subroutine 1) *)
    | 0x1472d0 => Inv 1 (s R_RSP = sp /\ s V_MEM64 = mem /\ s R_RDI = key /\ s R_RSI = base /\
                        s R_RDX = nmemb /\ s R_RCX = size /\ s R_R8 = C /\
                        s R_RBX = rbx /\ s R_RBP = rbp /\ s R_R12 = r12 /\
                        s R_R13 = r13 /\ s R_R14 = r14 /\ s R_R15 = r15)
    (* loop head: the window is [lo, lo+n), R12 = elt lo, R14 = n *)
    | 0x147300 => Inv 1 (exists lo n,
                   s R_RSP = sp ⊖ 72 /\ s R_RBP = sp ⊖ 8 /\
                   s R_R12 = elt lo /\ s R_R13 = size /\ s R_R14 = n /\
                   0 < n /\ lo + n <= nmemb /\
                   (forall i, i < lo -> (0 < cmp key (elt i))%Z) /\
                   (forall i, lo + n <= i < nmemb -> (cmp key (elt i) < 0)%Z) /\
                   frame_ok (s V_MEM64))
    | 0x14735b => Post 1 (outside (s V_MEM64) /\ s R_RSP = sp /\
                   s R_RBX = rbx /\ s R_RBP = rbp /\ s R_R12 = r12 /\
                   s R_R13 = r13 /\ s R_R14 = r14 /\ s R_R15 = r15 /\
                   result_ok (s R_RAX))
    | _ => NoInv
    end.

  Definition exits0 cp := make_exits 0 (bsearch_with cp) invs.
  Definition invs0 cp := make_invs 0 (bsearch_with cp) invs.
  Definition exits1 cp := make_exits 1 (bsearch_with cp) invs.
  Definition invs1 cp := make_invs 1 (bsearch_with cp) invs.
End Invariants.

Section FrameLemmas.
  Variable sp : N.
  Variable mem : memory.

  Lemma outside_refl: outside sp mem mem.
  Proof. intros a _. reflexivity. Qed.

  Lemma outside_setmem8:
    forall M x v, outside sp mem M -> 8 <= x <= 80 ->
    outside sp mem (M [Ⓠ sp ⊖ x := v]).
  Proof.
    intros M x v O X a NA. rewrite byte_setmem_cases by (discriminate || reflexivity).
    destruct (N.ltb_spec (msub 64 a (sp ⊖ x)) 8) as [H|H].
      exfalso. apply NA. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
      apply O, NA.
  Qed.
  (* The CALL's return-address slot is disjoint from the other frame slots. *)
  Lemma slot80_frame:
    forall (M:memory) v k, sp < 2^64 -> 8 <= k <= 72 ->
    (M [Ⓠ sp ⊖ 80 := v]) Ⓠ[sp ⊖ k] = M Ⓠ[sp ⊖ k].
  Proof.
    intros M v k SPB K. apply getmem_noverlap. intros [i [j [I [J E]]]].
    unfold msub in E. change (2^64) with 18446744073709551616 in *. lia.
  Qed.
End FrameLemmas.

Lemma toZ32_zero: forall y, y < 2^32 -> (toZ 32 y = 0%Z <-> y = 0).
Proof.
  intros y Y. split; intro H.
  - destruct (N.lt_ge_cases y (2^31)) as [L|L].
      rewrite (proj1 (toZ_nonneg 32 y)) in H by (rewrite N.mod_small; assumption).
      rewrite N.mod_small in H by assumption. lia.
      assert (NEG: Z.lt (toZ 32 y) 0).
        apply Z.nle_gt. intro H1. apply toZ_sign in H1. rewrite N.mod_small in H1 by assumption. simpl in H1. lia.
      lia.
  - subst. reflexivity.
Qed.

(* Distinct 8-byte stack slots below sp don't overlap. *)
Ltac slot_nov :=
  intros [i [j [I [J E]]]]; unfold msub in E; change (2^64) with 18446744073709551616 in *; lia.

(* Read 8-byte frame slots through a chain of 8-byte slot stores. *)
Ltac frame_read :=
  repeat match goal with
  | |- context [getmem 64 LittleE 8 (setmem 64 LittleE 8 ?m ?a ?v) ?a] =>
      rewrite (getmem_setmem 64 LittleE 8 m a v) by discriminate
  | |- context [getmem 64 LittleE 8 (setmem 64 LittleE 8 ?m ?a2 ?v) ?a1] =>
      rewrite (getmem_noverlap 64 LittleE LittleE 8 8 m a1 a2 v) by slot_nov
  end.

(* The comparator contract: from its entry at C (called by bsearch, so the
   return address RET_SITE is on top of the stack), it reaches RET_SITE in a
   state satisfying its postcondition.  Here "elt" is the address passed in
   RSI (the invariant family's "base" slot is reused for the element). *)
Definition cmp_contract (cp: store -> addr -> N * stmt) (cmp:N -> N -> Z) :=
  forall s t xs' sp mem key elt rbx rbp r12 r13 r14 r15,
  startof t xs' = (Addr C, s) -> models x64typctx s ->
  s R_RSP = sp -> s V_MEM64 = mem -> s R_RDI = key -> s R_RSI = elt ->
  s R_RBX = rbx -> s R_RBP = rbp -> s R_R12 = r12 -> s R_R13 = r13 ->
  s R_R14 = r14 -> s R_R15 = r15 -> mem Ⓠ[sp] = RET_SITE ->
  satisfies_all (bsearch_with cp)
    (invs0 cmp sp mem key elt 0 0 rbx rbp r12 r13 r14 r15 cp)
    (exits0 cmp sp mem key elt 0 0 rbx rbp r12 r13 r14 r15 cp) (xs'::t).

(* The element at index lo + h, from the element at lo (2.44 computes it as
   h*size + elt lo). *)
Lemma elt_add: forall base size lo h,
  (h * size + elt base size lo) mod 2^64 = elt base size (lo + h).
Proof. intros. unfold elt. rewrite N.add_mod_idemp_r by discriminate. f_equal. ring. Qed.

Lemma half_lt: forall n, 0 < n -> n >> 1 < n.
Proof.
  intros n N0. rewrite N.shiftr_div_pow2. change (2^1) with 2.
  apply N.div_lt_upper_bound; lia.
Qed.

(* The window split: [lo, lo+h) | lo+h | [lo+h+1, lo+n). *)
Lemma half_sum: forall n, 0 < n -> (n >> 1) + 1 + ((n - 1) >> 1) = n.
Proof.
  intros n N0. rewrite !N.shiftr_div_pow2. change (2^1) with 2.
  pose proof (N.div_mod n 2 ltac:(discriminate)). pose proof (N.mod_lt n 2 ltac:(discriminate)).
  pose proof (N.div_mod (n - 1) 2 ltac:(discriminate)). pose proof (N.mod_lt (n - 1) 2 ltac:(discriminate)).
  lia.
Qed.

Lemma elt_succ: forall base size i,
  (elt base size i + size) mod 2^64 = elt base size (i + 1).
Proof. intros. unfold elt. rewrite N.add_mod_idemp_l by discriminate. f_equal. ring. Qed.

Theorem bsearch_correct:
  forall cp cmp s t xs' sp mem key base nmemb size
         (WT: welltyped_code cp) (CMP: cmp_contract cp cmp)
         (ENTRY: startof t xs' = (Addr 0x1472d0, s))
         (MDL: models x64typctx s)
         (SP: s R_RSP = sp) (MEM: s V_MEM64 = mem) (KEY: s R_RDI = key) (BASE: s R_RSI = base)
         (NM: s R_RDX = nmemb) (SZ: s R_RCX = size) (R8: s R_R8 = C)
         (SPB: sp < 2^64)
         (SORTED: forall i j, i <= j < nmemb ->
                  ((0 < cmp key (elt base size j))%Z -> (0 < cmp key (elt base size i))%Z) /\
                  ((cmp key (elt base size i) < 0)%Z -> (cmp key (elt base size j) < 0)%Z)),
  satisfies_all (bsearch_with cp)
    (invs1 cmp sp mem key base nmemb size (s R_RBX) (s R_RBP) (s R_R12) (s R_R13) (s R_R14) (s R_R15) cp)
    (exits1 cmp sp mem key base nmemb size (s R_RBX) (s R_RBP) (s R_R12) (s R_R13) (s R_R14) (s R_R15) cp)
    (xs'::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply bsearch_with_welltyped, WT. intro MDL1.
  set (rbx0 := s R_RBX) in *. set (rbp0 := s R_RBP) in *. set (r120 := s R_R12) in *.
  set (r130 := s R_R13) in *. set (r140 := s R_R14) in *. set (r150 := s R_R15) in *.
  clearbody rbx0 rbp0 r120 r130 r140 r150.
  clear - PRE MDL1 WT CMP SORTED SPB. rename t1 into t. rename s1 into s. rename MDL1 into MDL.
  destruct_inv 64 PRE.

  - (* entry *)
    destruct PRE as (SP & MEM & KEY & BASE & NM & SZ & R8 & RBX & RBP & R12 & R13 & R14 & R15).
    assert (B0: key < 2^64) by (rewrite <- KEY; apply (MDL R_RDI 64), eq_refl).
    assert (B1: base < 2^64) by (rewrite <- BASE; apply (MDL R_RSI 64), eq_refl).
    assert (B3: rbx0 < 2^64) by (rewrite <- RBX; apply (MDL R_RBX 64), eq_refl).
    assert (B4: rbp0 < 2^64) by (rewrite <- RBP; apply (MDL R_RBP 64), eq_refl).
    assert (B5: r120 < 2^64) by (rewrite <- R12; apply (MDL R_R12 64), eq_refl).
    assert (B6: r130 < 2^64) by (rewrite <- R13; apply (MDL R_R13 64), eq_refl).
    assert (B7: r140 < 2^64) by (rewrite <- R14; apply (MDL R_R14 64), eq_refl).
    assert (B8: r150 < 2^64) by (rewrite <- R15; apply (MDL R_R15 64), eq_refl).
    repeat x64_step.
    + (* nmemb = 0: return NULL *)
      apply N.eqb_eq in BC.
      repeat split; try reflexivity.
        repeat apply outside_setmem8; try apply outside_refl; lia.
        right. split. reflexivity. intros i I. lia.
    + (* enter the loop with lo = 0, n = nmemb *)
      apply N.eqb_neq in BC.
      exists 0, nmemb. repeat split; try reflexivity; try lia.
      all: try (intros i I; lia).
      all: try (unfold elt; rewrite N.mul_0_l, N.add_0_r; symmetry; apply N.mod_small, B1).
      all: try (frame_read; apply N.mod_small; change (2^(8*8)) with (2^64);
                first [assumption | unfold C; reflexivity]).
      all: repeat apply outside_setmem8; try apply outside_refl; lia.
  - (* loop head: mid = lo + n/2; call compar(key, elt mid) *)
    destruct PRE as (lo & n & RSP & RBP & R12 & R13 & R14 & N0 & LN & LOW & HIGH & FR).
    destruct FR as (FC & FK & F1 & F2 & F3 & F4 & F5 & F6 & OUT).
    repeat x64_step.
    rewrite FC, FK, (elt_add base size lo (n >> 1)).
    set (s1 := update _ _ _).
    eapply models_after_steps. eassumption. apply bsearch_with_welltyped, WT. intro MDL1.
    eapply (perform_call 0). reflexivity.
    intros. eapply CMP; try (eassumption || reflexivity).
      (* the return address CALL pushed *)
      unfold s1. cbn [update iseq vareq]. psimpl. reflexivity.
    reflexivity.
    intros. unfold s1 in PRE. psimpl in PRE.
    destruct_inv 64 PRE.
    destruct PRE as (RAXc & RSPc & MEMc & RBXc & RBPc & R12c & R13c & R14c & R15c).
    pose proof (half_lt n N0) as HL.
    set (h := n >> 1) in *.
    assert (MN: lo + h < nmemb) by lia.
    assert (MDL': models x64typctx s').
      eapply preservation_exec_prog; try eassumption. apply bsearch_with_welltyped, WT.
    assert (HD: h = n >> 1) by reflexivity.
    set (t' := t2++t0++_::t) in *. clearbody s1 t' h.
    assert (OUT': outside sp mem (s' V_MEM64)) by (rewrite MEMc; apply outside_setmem8; [exact OUT|lia]).
    assert (FR': frame_ok sp mem key rbx0 rbp0 r120 r130 r140 r150 (s' V_MEM64)).
      unfold frame_ok. rewrite MEMc. rewrite !slot80_frame by (assumption || lia).
      refine (conj FC (conj FK (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 _)))))))).
      rewrite <- MEMc. exact OUT'.
    clear - RAXc RSPc RBXc RBPc R12c R13c R14c R15c MDL' FR' N0 LN LOW HIGH HL MN HD SORTED SPB.
    rename s' into s. rename MDL' into MDL. rename t' into t.
    destruct FR' as (FC & FK & F1 & F2 & F3 & F4 & F5 & F6 & OUT).
    repeat x64_step.
    (* the sign of the comparator's result (JLE after TEST EAX,EAX) *)
    all: try (rewrite ?N.shiftr_0_r, ?N.land_diag in BC0;
              destruct (slt 32 (s R_RAX mod 2^32) 0) eqn:SG in BC0; cbn in BC0; try discriminate;
              unfold slt in SG; change (toZ 32 0) with 0%Z in SG; rewrite RAXc in SG;
              first [apply Z.ltb_lt in SG | apply Z.ltb_ge in SG]).
    (* the zero test on the comparator's result *)
    all: try (apply N.eqb_eq in BC; rewrite BC in RAXc; change (toZ 32 0) with 0%Z in RAXc).
    all: try (apply N.eqb_neq in BC;
              assert (NZ: cmp key (elt base size (lo + h)) <> 0%Z)
                by (rewrite <- RAXc; intro Z0; apply BC; apply toZ32_zero; [apply mp2_mod_lt|exact Z0])).
    all: try first [apply N.eqb_eq in BC1 | apply N.eqb_neq in BC1].
    all: assert (NB: n < 2^64) by (rewrite <- R14c; apply (MDL R_R14 64), eq_refl).
    all: try rewrite (msub_sub 64 n 1), (N.mod_small (n - 1)) in * by lia.
    all: pose proof (half_sum n N0) as HS; rewrite <- HD in HS.
    (* exits: RSP, the saved registers *)
    all: try (split; [exact OUT|]; split; [reflexivity|]; do 6 (split; [assumption|])).
    + (* found *)
      left. exists (lo + h). split. exact MN. split. reflexivity. symmetry. exact RAXc.
    + (* negative and h = 0: n = 1, nothing matches *)
      right. split. reflexivity. intros q Q.
      destruct (N.lt_ge_cases q lo) as [Ql|Ql]. specialize (LOW q Ql). lia.
      destruct (N.lt_ge_cases q (lo + n)) as [Qn|Qn]; [|specialize (HIGH q (conj Qn Q)); lia].
      assert (N2: n < 2).
        rewrite HD, N.shiftr_div_pow2 in BC1. change (2^1) with 2 in BC1.
        apply N.div_small_iff in BC1; [exact BC1|discriminate].
      assert (q = lo + h) by lia. subst q. lia.
    + (* negative: window [lo, lo+h) *)
      exists lo, h. split. rewrite RSPc. unfold msub. change (2^64) with 18446744073709551616 in *. lia.
      do 3 (split; [assumption|]).
      split. first [assumption | reflexivity | rewrite HD; reflexivity |
                    rewrite HD; assumption].
      split. lia. split. lia. split. exact LOW.
      split.
        intros q Q. destruct (N.lt_ge_cases q (lo + n)) as [Qn|Qn]; [|apply HIGH; lia].
        destruct (SORTED (lo + h) q ltac:(lia)) as [_ S2]. apply S2. lia.
      exact (conj FC (conj FK (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 OUT)))))))).
    + (* positive and (n-1)/2 = 0: nothing matches *)
      right. split. reflexivity. intros q Q.
      destruct (N.lt_ge_cases q lo) as [Ql|Ql]. specialize (LOW q Ql). lia.
      destruct (N.le_gt_cases q (lo + h)) as [Qh|Qh].
        destruct (SORTED q (lo + h) ltac:(lia)) as [S1 _]. specialize (S1 ltac:(lia)). lia.
        specialize (HIGH q ltac:(lia)). lia.
    + (* positive: window [lo+h+1, lo+n) *)
      exists (lo + h + 1), ((n - 1) >> 1).
      split. rewrite RSPc. unfold msub. change (2^64) with 18446744073709551616 in *. lia.
      split. assumption. split. apply elt_succ.
      split. reflexivity. split. reflexivity.
      split. lia. split. lia.
      split.
        intros q Q. destruct (N.lt_ge_cases q lo) as [Ql|Ql]; [apply LOW, Ql|].
        destruct (SORTED q (lo + h) ltac:(lia)) as [S1 _]. apply S1. lia.
      split.
        intros q Q. apply HIGH. lia.
      exact (conj FC (conj FK (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 OUT)))))))).
Qed.

(* Non-vacuity: the comparator contract is satisfiable.  The witness places,
   at C, a comparator that returns 0 immediately (cmp = fun _ _ => 0) and a
   Nop everywhere else.  This rules out a contract that is false for every
   cp, which would make bsearch_correct hold trivially. *)
Definition ret0 : stmt :=
  Move R_RAX (Word 0 64) $;
  Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
  Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 8 64)) $;
  Jmp (Var R_RIP).
Definition cp0 (_:store) (a:addr) : N * stmt := if a =? C then (1, ret0) else (1, Nop).

Theorem cmp_contract_satisfiable:
  exists cp cmp, welltyped_code cp /\ cmp_contract cp cmp.
Proof.
  exists cp0, (fun _ _ => 0%Z). split.
    intros s a. unfold cp0. destruct (a =? C); apply typchk_stmt_compute; vm_compute; exact I.
  intros s t xs' sp mem key elt rbx rbp r12 r13 r14 r15
    ENTRY MDL RSP MEM KEY ELT RBX RBP R12 R13 R14 R15 RET. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption.
    apply bsearch_with_welltyped. intros s0 a0. unfold cp0. destruct (a0 =? C); apply typchk_stmt_compute; vm_compute; exact I.
  intro MDL1. clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as (RDI & RSI & RSP & MEM & RET & RBX & RBP & R12 & R13 & R14 & R15).
  x64_step. rewrite RET. unfold RET_SITE. x64_step.
  split. reflexivity. split. reflexivity. split. reflexivity.
  repeat split; assumption.
Qed.
