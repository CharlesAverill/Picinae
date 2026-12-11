(* strspn -- length of the initial segment made only of bytes of accept
   (Linux 6.18.67, lib/string.c, generic C on x86_64)

   SEMANTICS
   ---------
   strspn(s, accept) walks s and, for each byte c, searches accept with an inlined
   strchr(accept, c); it stops at the first c not found in accept, or at s's NUL, and
   returns the index reached.  It reads only s and accept and writes nothing.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strspn")
   -----------------------------------------------
     lib/string.c:
         /**
          * strspn - Calculate the length of the initial substring of @s which only contain letters in @accept
          * @s: The string to be searched
          * @accept: The string to search for
          */
         size_t strspn(const char *s, const char *accept)
   POSIX (man 3 strspn): returns the number of bytes in the initial segment of s
   which consist entirely of bytes in accept.
   The postcondition is spn from ../../../claude_glibc_2_44/amd64_cstring.v, the
   same predicate the glibc strspn proofs use.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strspn at 0xffffffff81ec5630 (76 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strspn_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s, RSI = accept.  Preconditions: s is NUL-terminated (slen m s n),
            and nonull m accept (lk_strset.v): no address the scan of accept can
            reach is 0.  The inlined strchr returns a pointer that the code tests
            against NULL, so without nonull a byte found at address 0 would count as
            not found.
   Output:  At either RET, spn m s accept RAX.
   Frame:   RSP is unchanged at the RET.  Memory and callee-saved registers are
            not modified.
   Loop invariants: outer head 0xffffffff81ec5640 (cursor RAX = s ⊕ i, s[0..i)
     nonzero and in accept, R8 = s[i] <> 0); inner head 0xffffffff81ec565a
     (RDX = accept ⊕ j, accept[0..j) nonzero and <> s[i]).
   strspn_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strspn_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_cstring.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset.
Open Scope N.

Theorem strspn_nwc: forall s2 s1, lk_strspn_amd64 s1 = lk_strspn_amd64 s2.
Proof. reflexivity. Qed.

Theorem strspn_welltyped: welltyped_prog x64typctx lk_strspn_amd64.
Proof. exact welltyped. Qed.

Theorem strspn_preserves_memory:
  forall_endstates lk_strspn_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strspn_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strspn_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition strspn_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec5661 | 0xffffffff81ec5678 | 0xffffffff81ec567b => true
  | _ => false
  end | _ => false end.

(* s[0..i) is nonzero and every byte is in r *)
Definition outer_ok m s r i := forall k, k < i -> m Ⓑ[s ⊕ k] <> 0 /\ inset m r (m Ⓑ[s ⊕ k]).
(* r[0..j) is nonzero and differs from c *)
Definition inner_ok m r c j := forall k, k < j -> m Ⓑ[r ⊕ k] <> 0 /\ m Ⓑ[r ⊕ k] <> c.

Definition strspn_invs (m s r n rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec5630 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = r /\ st R_RSP = rsp)
  | 0xffffffff81ec5640 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = r /\ st R_RSP = rsp /\
                            st R_R9 = m Ⓑ[r] /\
                            exists i, st R_RAX = s ⊕ i /\ i < n /\ st R_R8 = m Ⓑ[s ⊕ i] /\
                                      m Ⓑ[s ⊕ i] <> 0 /\ outer_ok m s r i)
  | 0xffffffff81ec565a => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = r /\ st R_RSP = rsp /\
                            st R_R9 = m Ⓑ[r] /\
                            exists i, st R_RAX = s ⊕ i /\ i < n /\ st R_R8 = m Ⓑ[s ⊕ i] /\
                                      m Ⓑ[s ⊕ i] <> 0 /\ outer_ok m s r i /\
                            exists j, st R_RDX = r ⊕ j /\ st R_RCX = m Ⓑ[r ⊕ j] /\
                                      m Ⓑ[r ⊕ j] <> m Ⓑ[s ⊕ i] /\ inner_ok m r (m Ⓑ[s ⊕ i]) j)
  | 0xffffffff81ec5661 | 0xffffffff81ec5678 | 0xffffffff81ec567b => Some (spn m s r (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem strspn_correct_lift:
  forall st t st' x' m s r n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5630,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (R: st R_RSI = r) (RSP: st R_RSP = rsp)
         (SLEN: slen m s n) (NN: nonull m r),
  satisfies_all lk_strspn_amd64 (strspn_invs m s r n rsp) strspn_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SLEN NN. rename t1 into t.
  pose proof (slen_lt _ _ _ SLEN) as NL.
  destruct_inv 64 PRE.

  (* entry *)
  destruct PRE as [MEM [S [R RSP]]].
  assert (SL: s < 2^64) by (rewrite <- S; apply (MDL1 R_RDI 64), eq_refl).
  assert (RL: r < 2^64) by (rewrite <- R; apply (MDL1 R_RSI 64), eq_refl).
  repeat x64_step; eqb_to_prop_lk.
    (* s[0] = 0 *)
    split; [|assumption]. split. intros k K. lia. rewrite <- byte_zero. intros [H _]. contradiction.
    (* enter the outer loop at i = 0 *)
    repeat (split; [reflexivity || assumption || apply byte_zero|]).
    exists 0. split. rewrite N.add_0_r. symmetry. apply N.mod_small. assumption.
    split. eapply slen_before. eassumption. rewrite <- byte_zero. assumption. intros k K. lia.
    split. apply byte_zero. split. rewrite <- byte_zero. assumption. intros k K. lia.

  (* outer loop head *)
  destruct PRE as [MEM [S [R [RSP [R9 [i [RAX [IN [R8 [NZI OK]]]]]]]]]].
  assert (NR: r <> 0) by (intro H; apply (NN 0); [intros k K; lia | rewrite H; reflexivity]).
  assert (RL: r < 2^64) by (rewrite <- R; apply (MDL1 R_RSI 64), eq_refl).
  assert (IN0: inset m r (m Ⓑ[s ⊕ i]) -> outer_ok m s r (i+1)).
    intro H. unfold outer_ok. apply scanned_succ. exact OK. split; assumption.
  repeat x64_step; eqb_to_prop_lk; rewrite ?byte_plus, ?byte_next, ?byte_next2, ?addr_next in *.
    (* r = 0: impossible *)
    contradiction.
    (* s[i] = r[0], s[i+1] = 0: return i+1 *)
    assert (F: inset m r (m Ⓑ[s ⊕ i])).
      apply inset_found with (j:=0). rewrite <- byte_zero. assumption. intros k K. lia.
    split; [|assumption]. rewrite N.mod_small by lia. rewrite (N.add_comm 1 i). split.
      apply IN0, F. intros [H _]. contradiction.
    (* s[i] = r[0], s[i+1] <> 0: next outer iteration *)
    assert (F: inset m r (m Ⓑ[s ⊕ i])).
      apply inset_found with (j:=0). rewrite <- byte_zero. assumption. intros k K. lia.
    repeat (split; [reflexivity || assumption|]).
    exists (i+1). split. reflexivity.
    split. eapply slen_before. eassumption. assumption. intros k K. apply IN0; assumption.
    split. reflexivity. split. assumption. apply IN0, F.
    (* s[i] <> r[0]: start the inner scan at j = 0 *)
    repeat (split; [reflexivity || assumption || apply byte_zero|]).
    exists i. repeat (split; [reflexivity || assumption|]).
    exists 0. split. rewrite N.add_0_r. symmetry. apply N.mod_small. assumption.
    split. apply byte_zero. split. rewrite <- byte_zero. assumption. intros k K. lia.

  (* inner loop head *)
  destruct PRE as [MEM [S [R [RSP [R9 [i [RAX [IN [R8 [NZI [OK [j [RDX [RCX [NE IOK]]]]]]]]]]]]]]].
  assert (NZJ: forall k, k < j -> m Ⓑ[r ⊕ k] <> 0) by (intros k K; apply IOK, K).
  assert (IN0: inset m r (m Ⓑ[s ⊕ i]) -> outer_ok m s r (i+1)).
    intro H. unfold outer_ok. apply scanned_succ. exact OK. split; assumption.
  repeat x64_step; eqb_to_prop_lk; rewrite ?byte_plus, ?byte_next, ?byte_next2, ?addr_next in *;
    unfold inner_ok in *.
    (* r[j] = 0: s[i] not in r, return i *)
    split; [|assumption]. rewrite N.mod_small by lia. split. exact OK.
    intros [_ H]. revert H. eapply not_inset_end; eassumption.
    (* found at address 0: impossible *)
    exfalso. eapply (NN (j+1)). apply scanned_succ. exact NZJ. assumption. assumption.
    (* found at r[j+1], s[i+1] = 0: return i+1 *)
    assert (F: inset m r (m Ⓑ[s ⊕ i])).
      apply inset_found with (j:=j+1). assumption. apply scanned_succ. exact IOK. split; assumption.
    split; [|assumption]. rewrite N.mod_small by lia. rewrite (N.add_comm 1 i). split.
      apply IN0, F. intros [H _]. contradiction.
    (* found at r[j+1], s[i+1] <> 0: next outer iteration *)
    assert (F: inset m r (m Ⓑ[s ⊕ i])).
      apply inset_found with (j:=j+1). assumption. apply scanned_succ. exact IOK. split; assumption.
    repeat (split; [reflexivity || assumption|]).
    exists (i+1). split. reflexivity.
    split. eapply slen_before. eassumption. assumption. intros k K. apply IN0; assumption.
    split. reflexivity. split. assumption. apply IN0, F.
    (* r[j+1] differs from s[i]: continue the inner scan *)
    repeat (split; [reflexivity || assumption|]).
    exists i. repeat (split; [reflexivity || assumption|]).
    exists (j+1). split. reflexivity. split. reflexivity. split. assumption.
    apply scanned_succ. exact IOK. split; assumption.
Qed.

Theorem strspn_correct:
  forall prog (SUB: lk_strspn_amd64 ⊆2 prog)
         st t st' x' m s r n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5630,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (R: st R_RSI = r) (RSP: st R_RSP = rsp)
         (SLEN: slen m s n) (NN: nonull m r),
  satisfies_all prog (strspn_invs m s r n rsp) strspn_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_strspn_amd64 strspn_invs strspn_correct_lift. Qed.
