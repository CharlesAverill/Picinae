(* strcspn_c2 -- strcspn with a two-character reject set

   SEMANTICS
   ---------
   __strcspn_c2(s, reject1, reject2) is the exported helper that older glibc <string.h>
   headers emit for strcspn(s, "ab") with a two-character literal reject string.
   It returns the length of the initial segment of s that contains neither the
   terminating NUL nor either reject character, i.e. strcspn(s, reject_str)
   for reject_str = {reject1, reject2}.  Bytes are compared as signed
   chars (MOVSX) against the int arguments.  There is no man page for
   __strcspn_c2, so the specification below quotes strcspn(3).

   SPECIFICATION (man 3 strcspn, Linux man-pages, Ubuntu 22.04)
   -------------------------------------------------------------

     SYNOPSIS
            #include <string.h>
            size_t strcspn(const char *s, const char *reject);

     DESCRIPTION
            The strcspn() function calculates the length of the initial segment  of
            s which consists entirely of bytes not in reject.

     RETURN VALUE
            The strcspn() function returns the number of bytes in the initial  seg-
            ment of s which are not in the string reject.

   REPAIR NOTES (glibc 2.35 -> 2.44)
   ---------------------------------
   Ported from ../claude/amd64_strcspn_c2_proof.v (the glibc 2.35 proof of strcspn_c2_amd64)
   by repair/port_proof.py.  Unchanged instructions: 6 of 16.
   Mechanical change (addresses only): the code addresses in the invariant,
   exit and table matches and the entry point were moved to the 2.44 lift:
     0 -> 0x1bbb30, 40 -> 0x1bbb80
   Not mapped automatically (changed code): 33
   Hand changes: full rewrite of the invariants and the proof script; the
     spec (postcondition, avoids) is unchanged.  2.44 compiles a different
     loop: it tests each byte against both rejects first (SETNZ, TEST) and
     against NUL second, keeps the index in RAX (2.35: R8) and the rejects
     in R8D/R9D, and has three RETs.
     * exits: 0x1bbb57 (s[0] = 0), 0x1bbb80 (reject found), 0x1bbb88 (later
       NUL), all with the old postcondition.
     * loop invariant at 0x1bbb64 (the old offset 33 is not mapped):
       R8 = c1, R9 = c2, c1, c2 < 2^32, and avoids m p c1 c2 (RAX + 1).
     * new tactic disj closes a disjunction of (possibly flipped) equations.
     * proof: case split on the comparisons in the branch conditions, then
       avoids_le / avoids_snoc as in 2.35.

   PROVENANCE
   ----------
   Binary:  /usr/lib/x86_64-linux-gnu/libc.so.6, glibc 2.44-1ubuntu2 (Ubuntu 26.10)
            sha256 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
            symbol __strcspn_c2 at Ghidra address 0x1bbb30 (image base 0x100000)
   Lifter:  Ghidra 12.1 (headless, PyGhidra) with the x86 SLEIGH patch in
            lifter/sleigh, + the pcode2coq copy in lifter/pcode2coq (l35 IL style,
            which reproduces the IL of the 2.35 lifts), driven by lifter/lift.ps1;
            see __strcspn_c2_amd64.v (global addresses).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s; ESI = reject1, EDX = reject2 (ints, the chars promoted to int);
            m = memory.  Let sx(b) = the byte b sign-extended to 32 bits.
   Output:  On return, RAX = k where for all i < k, s[i] <> 0 and sx(s[i]) is
            neither reject1 nor reject2; and s[k] = 0, or sx(s[k]) = reject1, or
            sx(s[k]) = reject2.  Here s[i] = m[s + i] (1-byte loads, addresses
            mod 2^64).  So k is strcspn(s, {reject1, reject2}).  (Partial
            correctness.)
   Frame:   RSP is unchanged at the RET, so control returns to the caller's
            return address.  Memory is not modified.  No callee-saved register
            (RBX, RBP, R12-R15) is modified.
 *)

Require Import Picinae_amd64.
Require Import __strcspn_c2_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import amd64_common.
Import ListNotations.
Open Scope N.

Theorem strcspn_c2_nwc: forall s2 s1, __strcspn_c2_amd64 s1 = __strcspn_c2_amd64 s2.
Proof. reflexivity. Qed.

Theorem strcspn_c2_welltyped: welltyped_prog x64typctx __strcspn_c2_amd64.
Proof. Picinae_typecheck. Qed.

Theorem strcspn_c2_preserves_memory:
  forall_endstates __strcspn_c2_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strcspn_c2_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates __strcspn_c2_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* glibc 2.44 has three RETs: 0x1bbb57 (s[0] = 0), 0x1bbb80 (a reject
   character found) and 0x1bbb88 (a later NUL).  0x1bbb64 is the loop head. *)
Definition strcspn_c2_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x1bbb57 | 0x1bbb80 | 0x1bbb88 => true
  | _ => false
  end | _ => false end.

Definition avoids (m:memory) (p c1 c2 k:N) :=
  forall i, i < k -> m Ⓑ[p ⊕ i] <> 0 /\ sx (m Ⓑ[p ⊕ i]) <> c1 /\ sx (m Ⓑ[p ⊕ i]) <> c2.

Lemma avoids_le: forall m p c1 c2 n k, avoids m p c1 c2 n -> k <= n -> avoids m p c1 c2 k.
Proof. intros m p c1 c2 n k A LE i I. apply A. lia. Qed.

Lemma avoids_snoc:
  forall m p c1 c2 k, avoids m p c1 c2 k -> m Ⓑ[p ⊕ k] <> 0 ->
  sx (m Ⓑ[p ⊕ k]) <> c1 -> sx (m Ⓑ[p ⊕ k]) <> c2 -> avoids m p c1 c2 (k + 1).
Proof.
  intros m p c1 c2 k A NZ N1 N2 i I. destruct (N.lt_ge_cases i k). apply A. assumption.
  replace i with k by lia. repeat split; assumption.
Qed.

Definition postcondition (m p c1 c2 rsp:N) (s:store) :=
  avoids m p c1 c2 (s R_RAX) /\
  (m Ⓑ[p ⊕ s R_RAX] = 0 \/ sx (m Ⓑ[p ⊕ s R_RAX]) = c1 \/ sx (m Ⓑ[p ⊕ s R_RAX]) = c2) /\
  s R_RSP = rsp.

Definition strcspn_c2_invs (m p c1 c2 rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x1bbb30 => Some (s V_MEM64 = m /\ s R_RDI = p /\ s R_RSI mod 2^32 = c1 /\
               s R_RDX mod 2^32 = c2 /\ s R_RSP = rsp)
  | 0x1bbb64 => Some (s V_MEM64 = m /\ s R_RDI = p /\ s R_R8 = c1 /\
                s R_R9 = c2 /\ c1 < 2^32 /\ c2 < 2^32 /\ s R_RSP = rsp /\
                avoids m p c1 c2 (s R_RAX + 1))
  | 0x1bbb57 | 0x1bbb80 | 0x1bbb88 => Some (postcondition m p c1 c2 rsp s)
  | _ => None
  end | _ => None end.

(* Close a disjunction of (possibly flipped) equations by assumption. *)
Ltac disj := first [ assumption | symmetry; assumption | left; disj | right; disj ].

Theorem strcspn_c2_correct:
  forall s t s' x' m p c1 c2 rsp
         (ENTRY: startof t (x',s') = (Addr 0x1bbb30,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (P: s R_RDI = p) (C1: s R_RSI mod 2^32 = c1)
         (C2: s R_RDX mod 2^32 = c2) (RSP: s R_RSP = rsp),
  satisfies_all __strcspn_c2_amd64 (strcspn_c2_invs m p c1 c2 rsp) strcspn_c2_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply strcspn_c2_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.

  - (* entry: test s[0] against both rejects, then against NUL *)
    destruct PRE as [MEM [P [C1 [C2 RSP]]]].
    assert (PL: p < 2^64) by (rewrite <- P; apply (MDL1 R_RDI 64), eq_refl).
    assert (P0: p ⊕ 0 = p) by (rewrite N.add_0_r; apply N.mod_small; exact PL).
    repeat x64_step.
    all: repeat (rewrite update_frame by discriminate); try rewrite update_updated.
    all: repeat match goal with H: context [scast 8 32 ?b] |- _ => fold (sx b) in H end.
    all: repeat match goal with |- context [scast 8 32 ?b] => fold (sx b) end.
    all: rewrite ?C1, ?C2, ?sx_mod in BC; try rewrite sx_low8 in BC0 by apply getmem_bound.
    all: repeat match goal with H: context [if ?x =? ?y then _ else _] |- _ =>
           destruct (N.eqb_spec x y) end.
    all: repeat match goal with H: context [?x =? ?y] |- _ => destruct (N.eqb_spec x y) end.
    all: try discriminate; try (match goal with H: ?x <> ?x |- _ => contradiction (H eq_refl) end).
    all: rewrite ?P0 in *.
    (* RET with RAX = 0 *)
    all: try (split; [intros j J; lia|]; split; [|assumption]; disj).
    (* enter the loop with RAX = 0 *)
    repeat match goal with |- _ /\ _ => split end.
    all: try first [ reflexivity | assumption |
                     rewrite <- C1; apply mp2_mod_lt | rewrite <- C2; apply mp2_mod_lt ].
    intros j J. replace j with 0 by lia. rewrite P0.
    repeat match goal with |- _ /\ _ => split end; congruence.
  - (* loop: step to the next byte, test it against both rejects and NUL *)
    destruct PRE as [MEM [P [C1 [C2 [C1L [C2L [RSP AV]]]]]]].
    repeat x64_step.
    all: repeat (rewrite update_frame by discriminate); try rewrite update_updated.
    all: rewrite ?mul1_mod in * by apply mp2_mod_lt.
    all: repeat match goal with H: context [scast 8 32 ?b] |- _ => fold (sx b) in H end.
    all: repeat match goal with |- context [scast 8 32 ?b] => fold (sx b) end.
    all: rewrite ?sx_mod, ?(N.mod_small c1), ?(N.mod_small c2) in BC by assumption.
    all: try rewrite sx_low8 in BC0 by apply getmem_bound.
    all: rewrite ?byte_addr_succ in *.
    all: repeat match goal with H: context [if ?x =? ?y then _ else _] |- _ =>
           destruct (N.eqb_spec x y) end.
    all: repeat match goal with H: context [?x =? ?y] |- _ => destruct (N.eqb_spec x y) end.
    all: try discriminate; try (match goal with H: ?x <> ?x |- _ => contradiction (H eq_refl) end).
    (* RET: a reject character or NUL at index 1 ⊕ RAX *)
    all: try (split; [eapply avoids_le; [exact AV | apply succ_le]|]; split; [|assumption]; disj).
    (* next iteration *)
    repeat match goal with |- _ /\ _ => split end; try first [reflexivity | assumption].
    rewrite N.add_comm. apply avoids_snoc. eapply avoids_le; [exact AV | apply succ_le].
    all: congruence.
Qed.
