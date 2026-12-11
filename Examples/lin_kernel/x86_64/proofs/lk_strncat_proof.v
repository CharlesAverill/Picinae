(* strncat -- Append a length-limited string
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Append a length-limited string. strncat(dest, src, count) copies at most count bytes of
   src to the end of dest and always NUL-terminates; with count = 0 it does nothing. It
   returns dest.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strncat")
   ---------------------------------------------
   strncat_post: n = 0 and memory unchanged; or K < n and the K+1 bytes of src (its NUL
   included) are copied to d + L (memi); or n <= K, the first n bytes of src are copied to d
   + L and a NUL is written at d + L + n (cpz). Every other byte is unchanged. L = length of
   dest, K = length of src. RAX = d.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strncat at 0xffffffff81ec5bd0 (61 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strncat_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = d, RSI = s, RDX = n, RSP = rsp, memory m. Pre: d a string of length L, s a
   string of length K, and the min(K,n)+1 bytes at d + L disjoint from the min(K,n)+1 bytes
   of s. Output: RAX = d, strncat_post and RSP = rsp at the RETs 0xffffffff81ec5c08 and
   ...5c0c. Callee-saved registers are unchanged.
   Proof:
     invariants at the scan loop 0xffffffff81ec5be0 and the copy loop 0xffffffff81ec5bf3
     (RSI = s + i, RCX = d + L + i, RDX = s + n, i < n, i <= K, memi .. i).
   strncat_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strncat_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan lk_swar lk_copy.
Open Scope N.

Theorem strncat_nwc: forall s2 s1, lk_strncat_amd64 s1 = lk_strncat_amd64 s2.
Proof. reflexivity. Qed.

Theorem strncat_welltyped: welltyped_prog x64typctx lk_strncat_amd64.
Proof. exact welltyped. Qed.

Theorem strncat_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strncat_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* the first n bytes of s copied to D, then a NUL at D + n *)
Definition cpz (m:memory) D s n a := if msub 64 a D =? n then 0 else cp m D s n a.

Definition strncat_post (m mem':memory) d s L K n :=
  n = 0 /\ mem' = m \/
  0 < n /\ K < n /\ memi mem' m (d ⊕ L) s (K+1) \/
  0 < n /\ n <= K /\ forall a, mem' Ⓑ[a] = cpz m (d ⊕ L) s n a.

Definition strncat_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec5c08 | 0xffffffff81ec5c0c => true
  | _ => false
  end | _ => false end.

Definition strncat_invs (m d s L K n rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec5bd0 => Some (st V_MEM64 = m /\ st R_RDI = d /\ st R_RSI = s /\ st R_RDX = n /\ st R_RSP = rsp)
  | 0xffffffff81ec5be0 => Some (st V_MEM64 = m /\ st R_RAX = d /\ st R_RSI = s /\ st R_RDX = n /\ st R_RSP = rsp /\ 0 < n /\ n < 2^64 /\ s < 2^64 /\
       exists k, st R_RCX = d ⊕ k /\ all_before m d (k+1) (fun b => b <> 0))
  | 0xffffffff81ec5bf3 => Some (st R_RAX = d /\ st R_RDX = s ⊕ n /\ st R_RSP = rsp /\ n < 2^64 /\
       exists i, i < n /\ i <= K /\ st R_RSI = s ⊕ i /\ st R_RCX = (d ⊕ L) ⊕ i /\ memi (st V_MEM64) m (d ⊕ L) s i)
  | 0xffffffff81ec5c08 | 0xffffffff81ec5c0c => Some (st R_RAX = d /\ st R_RSP = rsp /\ strncat_post m (st V_MEM64) d s L K n)
  | _ => None
  end | _ => None end.

Lemma find_len: forall (m:memory) d L k, all_before m d k (fun b => b <> 0) -> m Ⓑ[d + k] = 0 ->
  all_before m d L (fun b => b <> 0) -> m Ⓑ[d + L] = 0 -> k = L.
Proof.
  intros m d L k AK ZK AL ZL. destruct (N.lt_trichotomy k L) as [H|[H|H]].
  exfalso. apply (AL k H ZK). assumption. exfalso. apply (AK L H ZL).
Qed.

Lemma cpz_store: forall mem m D s n, memi mem m D s n -> n < 2^64 ->
  forall a, (mem [Ⓑ D + n := 0]) Ⓑ[a] = cpz m D s n a.
Proof.
  intros mem m D s n MI NL a. rewrite store1_byte, MI, msub_add_distr. unfold cpz.
  pose proof (msub_lt a D). set (t := msub 64 a D) in *.
  destruct (N.eqb_spec (msub 64 t n) 0) as [E|E].
    assert (TI: t = n) by (assert (E1: msub 64 t n < 1) by lia; apply (proj1 (msub_window t n 1 ltac:(lia) ltac:(assumption) ltac:(lia))) in E1; lia).
    rewrite TI, N.eqb_refl. reflexivity.
  assert (t <> n) by (intro TI; apply E; rewrite TI, msub_sub, N.sub_diag by lia; reflexivity).
  apply N.eqb_neq in H0. rewrite H0. reflexivity.
Qed.

Lemma st_addr: forall (mem:memory) d L i v, mem [Ⓑ d + L + i := v] = mem [Ⓑ d ⊕ L + i := v].
Proof.
  intros. rewrite <- (setmem_mod_l _ _ _ _ (d ⊕ L + i)), <- (setmem_mod_l _ _ _ _ (d + L + i)).
  rewrite N.add_mod_idemp_l by discriminate. reflexivity.
Qed.

Lemma st_addr1: forall (mem:memory) d L i v, mem [Ⓑ 1 + d + L + i := v] = mem [Ⓑ d ⊕ L + (i+1) := v].
Proof.
  intros. rewrite <- (setmem_mod_l _ _ _ _ (d ⊕ L + (i+1))), <- (setmem_mod_l _ _ _ _ (1 + d + L + i)).
  rewrite N.add_mod_idemp_l by discriminate. f_equal. f_equal. lia.
Qed.

Ltac ml := change (2^64) with 18446744073709551616 in *; lia.

Theorem strncat_correct_lift:
  forall st t st' x' m d s L K n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5bd0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (D: st R_RDI = d) (S: st R_RSI = s) (Hn: st R_RDX = n) (RSP: st R_RSP = rsp)
         (DL: all_before m d L (fun b => b <> 0)) (DK: m Ⓑ[d + L] = 0)
         (SL: all_before m s K (fun b => b <> 0)) (SK: m Ⓑ[s + K] = 0)
         (NO: ~ overlap 64 (d ⊕ L) (N.min K n + 1) s (N.min K n + 1)),
  satisfies_all lk_strncat_amd64 (strncat_invs m d s L K n rsp) strncat_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 DL DK SL SK NO. rename t1 into t.
  assert (KL: N.min K n < 2^64 - 1).
    pose proof (str_lt m s K SL SK). pose proof (src_far (d ⊕ L) s (N.min K n + 1) 0 NO ltac:(lia)).
    pose proof (msub_lt (s+0) (d ⊕ L)). lia.
  destruct_inv 64 PRE.

  { destruct PRE as [MEM [D [S [Hn RSP]]]].
    assert (DB: d < 2^64) by (rewrite <- D; apply MDL1 with (v:=R_RDI); reflexivity).
    assert (SB: s < 2^64) by (rewrite <- S; apply MDL1 with (v:=R_RSI); reflexivity).
    assert (NB: n < 2^64) by (rewrite <- Hn; apply MDL1 with (v:=R_RDX); reflexivity).
    repeat x64_step; scan_subst; scan_bc.
      split. reflexivity. split. reflexivity. left. split. assumption. reflexivity.
      assert (L0: L = 0) by (symmetry; apply (find_len m d L 0); [intros j J; lia | rewrite N.add_0_r; assumption | assumption | assumption]).
        subst L. scan_refl. split. rewrite N.add_comm. reflexivity. split. reflexivity. split. assumption.
        exists 0. split. lia. split. lia. split. ml. split. ml. apply memi_0; reflexivity.
      scan_refl. split. lia. split. assumption. split. assumption. exists 0. split. ml.
        intros j J. replace j with 0 by lia. rewrite N.add_0_r. assumption. }
  { destruct PRE as [MEM [AX [S [Hn [RSP [N0 [NB [SB [k [CX AB]]]]]]]]]].
    repeat x64_step; scan_subst; scan_bc.
      assert (LK: k + 1 = L) by (apply (find_len m d L (k+1)); assumption). subst L. scan_refl.
        split. rewrite N.add_comm. reflexivity. split. reflexivity. split. assumption.
        exists 0. split. lia. split. lia. split. ml. split. ml. apply memi_0; reflexivity.
      scan_refl. exists (k+1). split. ml.
        intros j J. destruct (N.lt_ge_cases j (k+1)). apply AB; assumption. replace j with (k+1) by lia. assumption. }
  { destruct PRE as [AX [DX [RSP [NB [i [IN [IK [SI [CX MI]]]]]]]]].
    assert (IM: i <= N.min K n) by lia.
    repeat x64_step; scan_subst; scan_bc;
      rewrite (src_read _ m (d ⊕ L) s (N.min K n + 1) i i MI) in * by (assumption || lia); rewrite ?st_addr1, ?st_addr.
      assert (IK': i = K). destruct (N.eq_dec i K). assumption. exfalso. apply (SL i). lia. assumption.
        subst i. split. reflexivity. split. reflexivity. right. left. split. lia. split. assumption.
        apply cp_byte. assumption. lia. reflexivity.
      assert (I1: i + 1 = n) by (revert BC0; ml).
        assert (i <> K) by (intro E; subst i; contradiction).
        split. reflexivity. split. reflexivity. right. right. split. lia. split. lia.
        rewrite <- I1. apply cpz_store. apply cp_byte. assumption. lia. reflexivity. lia.
      assert (I1: i + 1 <> n) by (intro E; apply BC0; ml).
        assert (i <> K) by (intro E; subst i; contradiction).
        scan_refl. exists (i+1). split. lia. split. lia. split. ml. split. ml.
        apply cp_byte. assumption. lia. reflexivity. }
Qed.

Theorem strncat_correct:
  forall prog (SUB: lk_strncat_amd64 ⊆2 prog)
         st t st' x' m d s L K n rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5bd0,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (D: st R_RDI = d) (S: st R_RSI = s) (Hn: st R_RDX = n) (RSP: st R_RSP = rsp)
         (DL: all_before m d L (fun b => b <> 0)) (DK: m Ⓑ[d + L] = 0)
         (SL: all_before m s K (fun b => b <> 0)) (SK: m Ⓑ[s + K] = 0)
         (NO: ~ overlap 64 (d ⊕ L) (N.min K n + 1) s (N.min K n + 1)),
  satisfies_all prog (strncat_invs m d s L K n rsp) strncat_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_strncat_amd64 strncat_invs strncat_correct_lift. Qed.
