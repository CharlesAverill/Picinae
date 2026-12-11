(* strpbrk -- find the first byte of s that is in ct
   (Linux 6.18.67, lib/string.c, generic C on x86_64)

   SEMANTICS
   ---------
   strpbrk(cs, ct) walks cs and, for each byte c, searches ct with an inlined
   strchr(ct, c); it returns a pointer to the first byte of cs found in ct, or NULL
   when it reaches cs's NUL first.  It reads only cs and ct and writes nothing.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strpbrk")
   -----------------------------------------------
     lib/string.c:
         /**
          * strpbrk - Find the first occurrence of a set of characters
          * @cs: The string to be searched
          * @ct: The characters to search for
          */
         char *strpbrk(const char *cs, const char *ct)
   POSIX (man 3 strpbrk): returns a pointer to the byte in s that matches one of the
   bytes in accept, or NULL if no such byte is found.
   Postcondition strpbrk_post: with i = strcspn(cs, ct) (cspn from
   ../../../claude_glibc_2_44/amd64_cstring.v), RAX = cs ⊕ i if cs[i] <> 0 (so
   cs[i] is in ct), and RAX = 0 if cs[i] is the terminator.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strpbrk at 0xffffffff81ec56e0 (81 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strpbrk_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = cs, RSI = ct.  Preconditions: cs is NUL-terminated (slen m cs n)
            and nonull m ct (lk_strset.v), for the same reason as in strcspn.
   Output:  At the RET, strpbrk_post m cs ct RAX.
   Frame:   RSP is unchanged at the RET.  Memory and callee-saved registers are
            not modified.
   Loop invariants: outer head 0xffffffff81ec56ed (R8 = cs ⊕ i, RCX = cs[i] <> 0,
     cs[0..i) nonzero and not in ct, RDI = ct[0]); inner head 0xffffffff81ec5705
     (RAX = ct ⊕ j, ct[0..j) nonzero and <> cs[i]).
   strpbrk_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strpbrk_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_cstring.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset.
Open Scope N.

Theorem strpbrk_nwc: forall s2 s1, lk_strpbrk_amd64 s1 = lk_strpbrk_amd64 s2.
Proof. reflexivity. Qed.

Theorem strpbrk_welltyped: welltyped_prog x64typctx lk_strpbrk_amd64.
Proof. exact welltyped. Qed.

Theorem strpbrk_preserves_memory:
  forall_endstates lk_strpbrk_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strpbrk_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strpbrk_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition strpbrk_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec571c => true
  | _ => false
  end | _ => false end.

(* strpbrk(s, r) = v: i = strcspn(s, r); v points at s[i] if that is a byte of r,
   and is NULL if it is s's terminator. *)
Definition strpbrk_post (m:memory) (s r v:N) :=
  exists i, cspn m s r i /\
    ((m Ⓑ[s ⊕ i] <> 0 /\ v = s ⊕ i) \/ (m Ⓑ[s ⊕ i] = 0 /\ v = 0)).

Definition outer_ok m s r i := forall k, k < i -> m Ⓑ[s ⊕ k] <> 0 /\ ~ inset m r (m Ⓑ[s ⊕ k]).
Definition inner_ok m r c j := forall k, k < j -> m Ⓑ[r ⊕ k] <> 0 /\ m Ⓑ[r ⊕ k] <> c.

Definition strpbrk_invs (m s r n rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec56e0 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = r /\ st R_RSP = rsp)
  | 0xffffffff81ec56ed => Some (st V_MEM64 = m /\ st R_RSI = r /\ st R_RSP = rsp /\
                            st R_RDI = m Ⓑ[r] /\
                            exists i, st R_R8 = s ⊕ i /\ i < n /\ st R_RCX = m Ⓑ[s ⊕ i] /\
                                      m Ⓑ[s ⊕ i] <> 0 /\ outer_ok m s r i)
  | 0xffffffff81ec5705 => Some (st V_MEM64 = m /\ st R_RSI = r /\ st R_RSP = rsp /\
                            st R_RDI = m Ⓑ[r] /\
                            exists i, st R_R8 = s ⊕ i /\ i < n /\ st R_RCX = m Ⓑ[s ⊕ i] /\
                                      m Ⓑ[s ⊕ i] <> 0 /\ outer_ok m s r i /\
                            exists j, st R_RAX = r ⊕ j /\ st R_RDX = m Ⓑ[r ⊕ j] /\
                                      m Ⓑ[r ⊕ j] <> m Ⓑ[s ⊕ i] /\ inner_ok m r (m Ⓑ[s ⊕ i]) j)
  | 0xffffffff81ec571c => Some (strpbrk_post m s r (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem strpbrk_correct_lift:
  forall st t st' x' m s r n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec56e0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (R: st R_RSI = r) (RSP: st R_RSP = rsp)
         (SLEN: slen m s n) (NN: nonull m r),
  satisfies_all lk_strpbrk_amd64 (strpbrk_invs m s r n rsp) strpbrk_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SLEN NN. rename t1 into t.
  pose proof (slen_lt _ _ _ SLEN) as NL.
  assert (NR: r <> 0) by (intro H; apply (NN 0); [intros k K; lia | rewrite H; reflexivity]).
  destruct_inv 64 PRE.

  (* entry *)
  destruct PRE as [MEM [S [R RSP]]].
  assert (SL: s < 2^64) by (rewrite <- S; apply (MDL1 R_RDI 64), eq_refl).
  assert (RL: r < 2^64) by (rewrite <- R; apply (MDL1 R_RSI 64), eq_refl).
  repeat x64_step; eqb_to_prop_lk.
    (* s[0] = 0: NULL *)
    split; [|assumption]. exists 0. split.
      split. intros k K. lia. left. rewrite <- byte_zero. assumption.
      right. split. rewrite <- byte_zero. assumption. reflexivity.
    (* enter the outer loop at i = 0 *)
    repeat (split; [reflexivity || assumption || apply byte_zero|]).
    exists 0. split. rewrite N.add_0_r. symmetry. apply N.mod_small. assumption.
    split. eapply slen_before. eassumption. rewrite <- byte_zero. assumption. intros k K. lia.
    split. apply byte_zero. split. rewrite <- byte_zero. assumption. intros k K. lia.

  (* outer loop head *)
  destruct PRE as [MEM [R [RSP [RDI [i [R8 [IN [RCX [NZI OK]]]]]]]]].
  assert (RL: r < 2^64) by (rewrite <- R; apply (MDL1 R_RSI 64), eq_refl).
  repeat x64_step; eqb_to_prop_lk; try contradiction; rewrite ?byte_plus in *.
    (* s[i] = r[0]: return s + i *)
    split; [|assumption]. exists i. split. split. exact OK.
      right. apply inset_found with (j:=0). rewrite <- byte_zero. assumption. intros k K. lia.
      left. split. assumption. reflexivity.
    (* s[i] <> r[0]: start the inner scan at j = 0 *)
    repeat (split; [reflexivity || assumption || apply byte_zero|]).
    exists i. repeat (split; [reflexivity || assumption|]).
    exists 0. split. rewrite N.add_0_r. symmetry. apply N.mod_small. assumption.
    split. apply byte_zero. split. rewrite <- byte_zero. assumption. intros k K. lia.

  (* inner loop head *)
  destruct PRE as [MEM [R [RSP [RDI [i [R8 [IN [RCX [NZI [OK [j [RAX [RDX [NE IOK]]]]]]]]]]]]]].
  assert (NZJ: forall k, k < j -> m Ⓑ[r ⊕ k] <> 0) by (intros k K; apply IOK, K).
  repeat x64_step; eqb_to_prop_lk; rewrite ?byte_plus, ?byte_next, ?byte_next2, ?addr_next in *;
    unfold outer_ok, inner_ok in *;
    try (exfalso; eapply (NN (j+1)); [apply scanned_succ; [exact NZJ|assumption] | assumption]).
    (* r[j] = 0, s[i+1] = 0: NULL *)
    assert (OK1: forall k, k < i + 1 -> m Ⓑ[s ⊕ k] <> 0 /\ ~ inset m r (m Ⓑ[s ⊕ k])).
      apply scanned_succ. exact OK. split. assumption. eapply not_inset_end; eassumption.
    split; [|assumption]. exists (i+1). split. split. exact OK1. left. assumption.
    right. split. assumption. reflexivity.
    (* r[j] = 0, s[i+1] <> 0: next outer iteration *)
    assert (OK1: forall k, k < i + 1 -> m Ⓑ[s ⊕ k] <> 0 /\ ~ inset m r (m Ⓑ[s ⊕ k])).
      apply scanned_succ. exact OK. split. assumption. eapply not_inset_end; eassumption.
    repeat (split; [reflexivity || assumption|]).
    exists (i+1). split. reflexivity.
    split. eapply slen_before. eassumption. assumption. intros k K. apply OK1, K.
    split. reflexivity. split. assumption. exact OK1.
    (* found at r[j+1]: return s + i *)
    split; [|assumption]. exists i. split. split. exact OK.
      right. apply inset_found with (j:=j+1). assumption.
      apply scanned_succ. exact IOK. split; assumption.
      left. split. assumption. reflexivity.
    (* continue the inner scan *)
    repeat (split; [reflexivity || assumption|]).
    exists i. repeat (split; [reflexivity || assumption|]).
    exists (j+1). split. reflexivity. split. reflexivity. split. assumption.
    apply scanned_succ. exact IOK. split; assumption.
Qed.

Theorem strpbrk_correct:
  forall prog (SUB: lk_strpbrk_amd64 ⊆2 prog)
         st t st' x' m s r n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec56e0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (R: st R_RSI = r) (RSP: st R_RSP = rsp)
         (SLEN: slen m s n) (NN: nonull m r),
  satisfies_all prog (strpbrk_invs m s r n rsp) strpbrk_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_strpbrk_amd64 strpbrk_invs strpbrk_correct_lift. Qed.
