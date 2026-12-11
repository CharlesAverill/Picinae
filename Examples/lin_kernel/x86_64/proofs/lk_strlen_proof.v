(* strlen -- length of a C string  (Linux 6.18.67, lib/string.c, generic C on x86_64)

   SEMANTICS
   ---------
   strlen(s) returns the number of bytes before the first NUL at s.  x86_64 has no
   __HAVE_ARCH_STRLEN, so this is the lib/string.c loop; it reads s[0..n] and
   nothing else, and writes nothing.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strlen")
   ----------------------------------------------
     lib/string.c:
         /**
          * strlen - Find the length of a string
          * @s: The string to be sized
          */
         size_t strlen(const char *s)
   POSIX/C (man 3 strlen): returns the number of bytes in the string pointed to by
   s, excluding the terminating null byte.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strlen at 0xffffffff81ec55e0 (24 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strlen_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s; memory m holds a NUL-terminated string at s of length n
            (slen m s n, from ../../../claude_glibc_2_44/amd64_cstring.v: bytes
            s[0..n) are nonzero and s[n] = 0, addresses taken mod 2^64).
   Output:  At either RET, RAX = n.  (n < 2^64 follows from slen.)
   Frame:   RSP is unchanged at the RET.  Memory and callee-saved registers are
            not modified.
   Loop invariant (0xffffffff81ec55e8): RAX = s ⊕ k with k < n.
   strlen_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strlen_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_cstring.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common.
Open Scope N.

Theorem strlen_nwc: forall s2 s1, lk_strlen_amd64 s1 = lk_strlen_amd64 s2.
Proof. reflexivity. Qed.

Theorem strlen_welltyped: welltyped_prog x64typctx lk_strlen_amd64.
Proof. exact welltyped. Qed.

Theorem strlen_preserves_memory:
  forall_endstates lk_strlen_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strlen_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strlen_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition strlen_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec55f4 | 0xffffffff81ec55f7 => true
  | _ => false
  end | _ => false end.

Definition strlen_invs (m p n rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81ec55e0 => Some (s V_MEM64 = m /\ s R_RDI = p /\ s R_RSP = rsp)
  | 0xffffffff81ec55e8 => Some (s V_MEM64 = m /\ s R_RDI = p /\ s R_RSP = rsp /\
                            exists k, s R_RAX = p ⊕ k /\ k < n)
  | 0xffffffff81ec55f4 | 0xffffffff81ec55f7 => Some (s R_RAX = n /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

(* A terminated string is shorter than the address space. *)
Lemma slen_lt: forall m p n, slen m p n -> n < 2^64.
Proof.
  intros m p n [NZ Z]. apply N.nle_gt. intro GE.
  apply (NZ (n - 2^64)). lia.
  rewrite <- Z. f_equal.
  replace (p + n) with (p + (n - 2^64) + 1 * 2^64) by lia.
  symmetry. apply N.Div0.mod_add.
Qed.

Lemma byte_addr0: forall (m:memory) p, m Ⓑ[p] = m Ⓑ[p ⊕ 0].
Proof. intros. rewrite N.add_0_r. symmetry. apply getmem_mod_l. Qed.

Lemma byte_addr_next: forall (m:memory) p k, m Ⓑ[1 + p + k] = m Ⓑ[p ⊕ (k+1)].
Proof. intros. rewrite <- (getmem_mod_l _ _ _ _ (1 + p + k)). f_equal. f_equal. lia. Qed.

Theorem strlen_correct_lift:
  forall s t s' x' m p n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec55e0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (P: s R_RDI = p) (SLEN: slen m p n) (RSP: s R_RSP = rsp),
  satisfies_all lk_strlen_amd64 (strlen_invs m p n rsp) strlen_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SLEN. rename t1 into t.
  pose proof (slen_lt _ _ _ SLEN) as NL. destruct SLEN as [NZ Z].
  destruct_inv 64 PRE.

  (* entry *)
  destruct PRE as [MEM [P RSP]].
  assert (PL: p < 2^64) by (rewrite <- P; apply (MDL1 R_RDI 64), eq_refl).
  repeat x64_step; subst; rewrite byte_addr0 in BC.
    (* s[0] = 0: return 0 *)
    apply N.eqb_eq in BC. split; [|reflexivity].
    destruct n as [|n]. reflexivity. exfalso. apply (NZ 0). lia. assumption.
    (* s[0] <> 0: enter the loop at k = 0 *)
    apply N.eqb_neq in BC. repeat (split; [reflexivity|]).
    exists 0. split. rewrite N.add_0_r. symmetry. apply N.mod_small. assumption.
    destruct n as [|n]. contradiction. lia.

  (* loop head *)
  destruct PRE as [MEM [P [RSP [k [RAX KN]]]]].
  repeat x64_step; subst; rewrite byte_addr_next in BC.
    (* s[k+1] = 0: k + 1 = n *)
    apply N.eqb_eq in BC. split; [|reflexivity].
    assert (K1: k + 1 = n).
      destruct (N.lt_trichotomy (k+1) n) as [LT|[EQ|GT]]; [|assumption|lia].
      exfalso. apply (NZ (k+1)); assumption.
    rewrite N.mod_small; lia.
    (* s[k+1] <> 0: continue with k + 1 *)
    apply N.eqb_neq in BC. repeat (split; [reflexivity|]).
    exists (k+1). split.
      f_equal. lia.
      destruct (N.lt_trichotomy (k+1) n) as [LT|[EQ|GT]]; [assumption| |lia].
      subst n. contradiction.
Qed.

Theorem strlen_correct:
  forall prog (SUB: lk_strlen_amd64 ⊆2 prog)
         s t s' x' m p n rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec55e0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (P: s R_RDI = p) (SLEN: slen m p n) (RSP: s R_RSP = rsp),
  satisfies_all prog (strlen_invs m p n rsp) strlen_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_strlen_amd64 strlen_invs strlen_correct_lift. Qed.
