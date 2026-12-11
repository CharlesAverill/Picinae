(* strcmp -- compare two C strings  (Linux 6.18.67, lib/string.c, generic C on x86_64)

   SEMANTICS
   ---------
   strcmp(cs, ct) compares byte by byte (as unsigned chars) until the bytes differ or
   cs ends.  The kernel returns exactly -1, 0 or 1 (the generic C is
   "return c1 < c2 ? -1 : 1;"), where libc promises only the sign.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strcmp")
   ----------------------------------------------
     lib/string.c:
         /**
          * strcmp - Compare two strings
          * @cs: One string
          * @ct: Another string
          */
         int strcmp(const char *cs, const char *ct)
   The doc gives no return contract; the exact values come from the source.
   Postcondition strcmp_post: for the first index K where cs[K] <> ct[K] or cs[K] = 0,
   EAX = 0 if they are equal (both NUL), else -1 (RAX = 2^32 - 1) if cs[K] < ct[K]
   and 1 otherwise.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strcmp at 0xffffffff81ec5500 (30 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strcmp_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = cs, RSI = ct.  Precondition: cs is NUL-terminated (slen m cs n);
            ct needs no precondition (the scan stops at cs's NUL or a difference).
   Output:  At either RET, strcmp_post m cs ct RAX.
   Frame:   RSP is unchanged at the RET.  Memory and callee-saved registers are
            not modified.
   Loop invariant (0xffffffff81ec550c): RAX = k <= n and cs[0..k) = ct[0..k), nonzero.
   strcmp_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strcmp_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_cstring.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset.
Open Scope N.

Theorem strcmp_nwc: forall s2 s1, lk_strcmp_amd64 s1 = lk_strcmp_amd64 s2.
Proof. reflexivity. Qed.

Theorem strcmp_welltyped: welltyped_prog x64typctx lk_strcmp_amd64.
Proof. exact welltyped. Qed.

Theorem strcmp_preserves_memory:
  forall_endstates lk_strcmp_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem strcmp_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strcmp_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition strcmp_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec551a | 0xffffffff81ec551d => true
  | _ => false
  end | _ => false end.

(* cs[0..k) = ct[0..k), all nonzero *)
Definition same (m:memory) (a b k:N) := forall j, j < k -> m Ⓑ[a ⊕ j] = m Ⓑ[b ⊕ j] /\ m Ⓑ[a ⊕ j] <> 0.

(* The kernel's strcmp result: K is the first index where the strings differ or end. *)
Definition strcmp_post (m:memory) (a b v:N) :=
  exists K, same m a b K /\
    ((m Ⓑ[a ⊕ K] = m Ⓑ[b ⊕ K] /\ m Ⓑ[a ⊕ K] = 0 /\ v = 0) \/
     (m Ⓑ[a ⊕ K] <> m Ⓑ[b ⊕ K] /\ v = if m Ⓑ[a ⊕ K] <? m Ⓑ[b ⊕ K] then 2^32 - 1 else 1)).

Definition strcmp_invs (m a b n rsp:N) (t:trace) :=
  match t with (Addr x,st)::_ => match x with
  | 0xffffffff81ec5500 => Some (st V_MEM64 = m /\ st R_RDI = a /\ st R_RSI = b /\ st R_RSP = rsp)
  | 0xffffffff81ec550c => Some (st V_MEM64 = m /\ st R_RDI = a /\ st R_RSI = b /\ st R_RSP = rsp /\
                            exists k, st R_RAX = k /\ k <= n /\ same m a b k)
  | 0xffffffff81ec551a | 0xffffffff81ec551d => Some (strcmp_post m a b (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem strcmp_correct_lift:
  forall st t st' x' m a b n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5500,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (A: st R_RDI = a) (B: st R_RSI = b) (RSP: st R_RSP = rsp)
         (SLEN: slen m a n),
  satisfies_all lk_strcmp_amd64 (strcmp_invs m a b n rsp) strcmp_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SLEN. rename t1 into t.
  pose proof (slen_lt _ _ _ SLEN) as NL.
  destruct_inv 64 PRE.

  destruct PRE as [MEM [A [B RSP]]].
  repeat x64_step.
  repeat (split; [reflexivity || assumption|]).
  exists 0. split. reflexivity. split. lia. intros j J. lia.

  destruct PRE as [MEM [A [B [RSP [k [RAX [KN SAME]]]]]]].
  repeat x64_step; eqb_to_prop_lk; rewrite ?byte_plus in *.
    (* equal and NUL: return 0 *)
    split; [|assumption]. exists k. split. exact SAME. left. repeat split; assumption.
    (* equal, nonzero: next index *)
    assert (KL: k < n) by (eapply slen_before; [eassumption | eassumption | intros j J; apply SAME, J]).
    repeat (split; [reflexivity || assumption|]).
    exists (k+1). split. rewrite N.mod_small by lia. apply N.add_comm. split. lia.
    unfold same. apply scanned_succ. exact SAME. split; assumption.
    (* different: return -1 or 1 *)
    split; [|assumption]. exists k. split. exact SAME. right. split. assumption. reflexivity.
Qed.

Theorem strcmp_correct:
  forall prog (SUB: lk_strcmp_amd64 ⊆2 prog)
         st t st' x' m a b n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5500,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (A: st R_RDI = a) (B: st R_RSI = b) (RSP: st R_RSP = rsp)
         (SLEN: slen m a n),
  satisfies_all prog (strcmp_invs m a b n rsp) strcmp_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_strcmp_amd64 strcmp_invs strcmp_correct_lift. Qed.
