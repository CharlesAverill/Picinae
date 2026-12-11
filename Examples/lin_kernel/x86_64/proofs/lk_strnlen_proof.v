(* strnlen -- length of a C string, bounded  (Linux 6.18.67, lib/string.c, generic C)

   SEMANTICS
   ---------
   strnlen(s, count) returns the least r <= count such that r = count or s[r] = 0.
   It reads s[0..r] (not s[r] when r = count) and writes nothing.  The loop keeps an
   end pointer s + count (mod 2^64) and stops when the cursor reaches it.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strnlen")
   -----------------------------------------------
     lib/string.c:
         /**
          * strnlen - Find the length of a length-limited string
          * @s: The string to be sized
          * @count: The maximum number of bytes to search
          */
         size_t strnlen(const char *s, size_t count)
   POSIX (man 3 strnlen): returns strlen(s) if that is less than maxlen, or maxlen
   if there is no null byte among the first maxlen bytes.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strnlen at 0xffffffff81ec5600 (42 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strnlen_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s, RSI = count; no precondition (any count, any memory).
   Output:  At every RET, strnlen_post m s count RAX: RAX <= count, the bytes
            s[0..RAX) are nonzero, and RAX = count or s[RAX] = 0.  These conditions
            determine RAX uniquely (strnlen_post_unique).
   Frame:   RSP is unchanged at the RET.  Memory and callee-saved registers are
            not modified.
   Loop invariant (0xffffffff81ec5617): RDX = s ⊕ count, RAX = s ⊕ k, k < count,
     and s[0..k) are nonzero.
   strnlen_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strnlen_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common.
Open Scope N.

Theorem strnlen_nwc: forall s2 s1, lk_strnlen_amd64 s1 = lk_strnlen_amd64 s2.
Proof. reflexivity. Qed.

Theorem strnlen_welltyped: welltyped_prog x64typctx lk_strnlen_amd64.
Proof. exact welltyped. Qed.

Theorem strnlen_preserves_memory:
  forall_endstates lk_strnlen_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strnlen_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strnlen_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition strnlen_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec561f | 0xffffffff81ec5626 | 0xffffffff81ec5629 => true
  | _ => false
  end | _ => false end.

Definition strnlen_post (m p c r:N) :=
  r <= c /\ (forall j, j < r -> m Ⓑ[p ⊕ j] <> 0) /\ (r = c \/ m Ⓑ[p ⊕ r] = 0).

Theorem strnlen_post_unique:
  forall m p c r1 r2, strnlen_post m p c r1 -> strnlen_post m p c r2 -> r1 = r2.
Proof.
  intros m p c r1 r2 [L1 [N1 E1]] [L2 [N2 E2]].
  destruct (N.lt_trichotomy r1 r2) as [LT|[EQ|GT]]; [|assumption|].
    destruct E1 as [E1|E1]. lia. exfalso. exact (N2 r1 LT E1).
    destruct E2 as [E2|E2]. lia. exfalso. exact (N1 r2 GT E2).
Qed.

Definition strnlen_invs (m p c rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81ec5600 => Some (s V_MEM64 = m /\ s R_RDI = p /\ s R_RSI = c /\ s R_RSP = rsp)
  | 0xffffffff81ec5617 => Some (s V_MEM64 = m /\ s R_RDI = p /\ s R_RSP = rsp /\
                            s R_RDX = p ⊕ c /\ c < 2^64 /\
                            exists k, s R_RAX = p ⊕ k /\ k < c /\
                                      forall j, j < k -> m Ⓑ[p ⊕ j] <> 0)
  | 0xffffffff81ec561f | 0xffffffff81ec5626 | 0xffffffff81ec5629 =>
      Some (strnlen_post m p c (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Lemma byte_plus: forall (m:memory) p k, m Ⓑ[p + k] = m Ⓑ[p ⊕ k].
Proof. intros. symmetry. apply getmem_mod_l. Qed.

Theorem strnlen_correct_lift:
  forall s t s' x' m p c rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5600,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (P: s R_RDI = p) (C: s R_RSI = c) (RSP: s R_RSP = rsp),
  satisfies_all lk_strnlen_amd64 (strnlen_invs m p c rsp) strnlen_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.

  (* entry *)
  destruct PRE as [MEM [P [C RSP]]].
  assert (PL: p < 2^64) by (rewrite <- P; apply (MDL1 R_RDI 64), eq_refl).
  assert (CL: c < 2^64) by (rewrite <- C; apply (MDL1 R_RSI 64), eq_refl).
  repeat x64_step.
    (* count = 0 *)
    apply N.eqb_eq in BC. split; [|assumption].
    split. lia. split. intros j J. lia. left. lia.
    (* count <> 0: enter the loop at k = 0 *)
    apply N.eqb_neq in BC. repeat (split; [reflexivity || assumption|]).
    exists 0. split. rewrite N.add_0_r. symmetry. apply N.mod_small. assumption.
    split. lia. intros j J. lia.

  (* loop head *)
  destruct PRE as [MEM [P [RSP [RDX [CL [k [RAX [KC NZ]]]]]]]].
  repeat x64_step; rewrite ?byte_plus in BC.
    (* s[k] = 0: return k *)
    apply N.eqb_eq in BC. split; [|assumption].
    try rewrite N.mod_small by lia. split. lia. split. assumption. right. assumption.
    (* s[k] <> 0 and k + 1 = count: return count *)
    apply N.eqb_neq in BC. apply N.eqb_eq in BC0. split; [|assumption].
    assert (K1: k + 1 = c) by (change (2^64) with 18446744073709551616 in *; lia).
    try rewrite N.mod_small by assumption. split. reflexivity. split; [|left; reflexivity].
    intros j J. destruct (N.lt_ge_cases j k). apply NZ. assumption.
    replace j with k by lia. assumption.
    (* s[k] <> 0 and k + 1 < count: continue *)
    apply N.eqb_neq in BC. apply N.eqb_neq in BC0.
    repeat (split; [reflexivity || assumption|]).
    exists (k+1). split. f_equal. lia.
    split. destruct (N.lt_trichotomy (k+1) c) as [LT|[EQ|GT]]; [assumption| |lia].
      exfalso. apply BC0. subst c. f_equal. lia.
    intros j J. destruct (N.lt_ge_cases j k). apply NZ. assumption.
    replace j with k by lia. assumption.
Qed.

Theorem strnlen_correct:
  forall prog (SUB: lk_strnlen_amd64 ⊆2 prog)
         s t s' x' m p c rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec5600,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (P: s R_RDI = p) (C: s R_RSI = c) (RSP: s R_RSP = rsp),
  satisfies_all prog (strnlen_invs m p c rsp) strnlen_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_strnlen_amd64 strnlen_invs strnlen_correct_lift. Qed.
