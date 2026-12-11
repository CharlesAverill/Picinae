(* strcspn -- length of the initial segment with no byte of reject
   (Linux 6.18.67, lib/string.c, generic C on x86_64)

   SEMANTICS
   ---------
   strcspn(s, reject) walks s and, for each byte c, searches reject with an inlined
   strchr(reject, c); it stops at the first c found in reject, or at s's NUL, and
   returns the index reached.  It reads only s and reject and writes nothing.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strcspn")
   -----------------------------------------------
     lib/string.c:
         /**
          * strcspn - Calculate the length of the initial substring of @s which does not contain letters in @reject
          * @s: The string to be searched
          * @reject: The string to avoid
          */
         size_t strcspn(const char *s, const char *reject)
   POSIX (man 3 strcspn): returns the number of bytes in the initial segment of s
   which are not in the string reject.
   The postcondition is cspn from ../../../claude_glibc_2_44/amd64_cstring.v, the
   same predicate the glibc strcspn proofs use.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strcspn at 0xffffffff81ec5680 (88 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strcspn_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s, RSI = reject.  Preconditions: s is NUL-terminated (slen m s n),
            and nonull m reject (lk_strset.v): no address the scan of reject can
            reach is 0.  The inlined strchr returns a pointer that the code tests
            against NULL, so without nonull a byte found at address 0 would count as
            not found.
   Output:  At either RET, cspn m s reject RAX.
   Frame:   RSP is unchanged at the RET.  Memory and callee-saved registers are
            not modified.
   Loop invariants: outer head 0xffffffff81ec5690 (cursor RAX = s ⊕ i, s[0..i)
     nonzero and not in reject, R8 = s[i] <> 0); inner head 0xffffffff81ec56aa
     (RDX = reject ⊕ j, reject[0..j) nonzero and <> s[i]).
   strcspn_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strcspn_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_cstring.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset.
Open Scope N.

Theorem strcspn_nwc: forall s2 s1, lk_strcspn_amd64 s1 = lk_strcspn_amd64 s2.
Proof. reflexivity. Qed.

Theorem strcspn_welltyped: welltyped_prog x64typctx lk_strcspn_amd64.
Proof. exact welltyped. Qed.

Theorem strcspn_preserves_memory:
  forall_endstates lk_strcspn_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strcspn_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strcspn_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition strcspn_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec56bf | 0xffffffff81ec56d7 => true
  | _ => false
  end | _ => false end.

(* s[0..i) is nonzero and has no byte of r *)
Definition outer_ok m s r i := forall k, k < i -> m Ⓑ[s ⊕ k] <> 0 /\ ~ inset m r (m Ⓑ[s ⊕ k]).
(* r[0..j) is nonzero and differs from c *)
Definition inner_ok m r c j := forall k, k < j -> m Ⓑ[r ⊕ k] <> 0 /\ m Ⓑ[r ⊕ k] <> c.

Definition strcspn_invs (m s r n rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec5680 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = r /\ st R_RSP = rsp)
  | 0xffffffff81ec5690 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = r /\ st R_RSP = rsp /\
                            st R_R9 = m Ⓑ[r] /\
                            exists i, st R_RAX = s ⊕ i /\ i < n /\ st R_R8 = m Ⓑ[s ⊕ i] /\
                                      m Ⓑ[s ⊕ i] <> 0 /\ outer_ok m s r i)
  | 0xffffffff81ec56aa => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = r /\ st R_RSP = rsp /\
                            st R_R9 = m Ⓑ[r] /\
                            exists i, st R_RAX = s ⊕ i /\ i < n /\ st R_R8 = m Ⓑ[s ⊕ i] /\
                                      m Ⓑ[s ⊕ i] <> 0 /\ outer_ok m s r i /\
                            exists j, st R_RDX = r ⊕ j /\ st R_RCX = m Ⓑ[r ⊕ j] /\
                                      m Ⓑ[r ⊕ j] <> m Ⓑ[s ⊕ i] /\ inner_ok m r (m Ⓑ[s ⊕ i]) j)
  | 0xffffffff81ec56bf | 0xffffffff81ec56d7 => Some (cspn m s r (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem strcspn_correct_lift:
  forall st t st' x' m s r n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5680,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (R: st R_RSI = r) (RSP: st R_RSP = rsp)
         (SLEN: slen m s n) (NN: nonull m r),
  satisfies_all lk_strcspn_amd64 (strcspn_invs m s r n rsp) strcspn_exit ((x',st')::t).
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
    split; [|assumption]. split. intros k K. lia. left. rewrite <- byte_zero. assumption.
    (* enter the outer loop at i = 0 *)
    repeat (split; [reflexivity || assumption || apply byte_zero|]).
    exists 0. split. rewrite N.add_0_r. symmetry. apply N.mod_small. assumption.
    split. eapply slen_before. eassumption. rewrite <- byte_zero. assumption. intros k K. lia.
    split. apply byte_zero. split. rewrite <- byte_zero. assumption. intros k K. lia.

  (* outer loop head *)
  destruct PRE as [MEM [S [R [RSP [R9 [i [RAX [IN [R8 [NZI OK]]]]]]]]]].
  assert (NR: r <> 0) by (intro H; apply (NN 0); [intros k K; lia | rewrite H; reflexivity]).
  assert (RL: r < 2^64) by (rewrite <- R; apply (MDL1 R_RSI 64), eq_refl).
  repeat x64_step; eqb_to_prop_lk; rewrite ?byte_plus, ?byte_next in *.
    (* r = 0: impossible *)
    contradiction.
    contradiction.
    (* s[i] = r[0]: found, return i *)
    split; [|assumption]. rewrite N.mod_small by lia. split. exact OK.
    right. apply inset_found with (j:=0). rewrite <- byte_zero. assumption. intros k K. lia.
    (* s[i] <> r[0]: start the inner scan at j = 0 *)
    repeat (split; [reflexivity || assumption || apply byte_zero|]).
    exists i. repeat (split; [reflexivity || assumption|]).
    exists 0. split. rewrite N.add_0_r. symmetry. apply N.mod_small. assumption.
    split. apply byte_zero. split. rewrite <- byte_zero. assumption. intros k K. lia.

  destruct PRE as [MEM [S [R [RSP [R9 [i [RAX [IN [R8 [NZI [OK [j [RDX [RCX [NE IOK]]]]]]]]]]]]]]].
  assert (NZJ: forall k, k < j -> m Ⓑ[r ⊕ k] <> 0) by (intros k K; apply IOK, K).
  repeat x64_step; eqb_to_prop_lk; rewrite ?byte_plus, ?byte_next2, ?addr_next in *;
    unfold outer_ok, inner_ok in *.
    (* r[j] = 0 and s[i+1] = 0: return i+1 *)
    split; [|assumption]. rewrite N.mod_small by lia. rewrite (N.add_comm 1 i). split.
      apply scanned_succ. exact OK. split. assumption. eapply not_inset_end; eassumption.
      left. assumption.
    (* r[j] = 0, s[i+1] <> 0: next outer iteration *)
    repeat (split; [reflexivity || assumption|]).
    exists (i+1). split. reflexivity.
    assert (OK1: outer_ok m s r (i+1)). unfold outer_ok.
      apply scanned_succ. exact OK. split. assumption. eapply not_inset_end; eassumption.
    split. eapply slen_before. eassumption. assumption. intros k K. apply OK1, K.
    split. reflexivity. split. assumption. exact OK1.
    (* found at r + j + 1 = NULL: impossible *)
    exfalso. eapply (NN (j+1)). apply scanned_succ. exact NZJ. assumption. assumption.
    exfalso. eapply (NN (j+1)). apply scanned_succ. exact NZJ. assumption. assumption.
    (* found at r[j+1]: return i *)
    split; [|assumption]. rewrite N.mod_small by lia. split. exact OK.
    right. apply inset_found with (j:=j+1). assumption.
    apply scanned_succ. exact IOK. split; assumption.
    (* r[j+1] differs from s[i]: continue the inner scan *)
    repeat (split; [reflexivity || assumption|]).
    exists i. repeat (split; [reflexivity || assumption|]).
    exists (j+1). split. reflexivity. split. reflexivity. split. assumption.
    apply scanned_succ. exact IOK. split; assumption.
Qed.

Theorem strcspn_correct:
  forall prog (SUB: lk_strcspn_amd64 ⊆2 prog)
         st t st' x' m s r n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5680,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (R: st R_RSI = r) (RSP: st R_RSP = rsp)
         (SLEN: slen m s n) (NN: nonull m r),
  satisfies_all prog (strcspn_invs m s r n rsp) strcspn_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_strcspn_amd64 strcspn_invs strcspn_correct_lift. Qed.
