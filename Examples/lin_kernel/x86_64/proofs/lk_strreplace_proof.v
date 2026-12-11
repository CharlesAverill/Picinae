(* strreplace -- Replace every occurrence of a character in a string
   (Linux 6.18.67, lib/string_helpers.c, x86_64)

   SEMANTICS
   ---------
   Replace every occurrence of a character in a string. strreplace(str, old, new) replaces
   each byte of str equal to (char)old by (char)new and returns str.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strreplace")
   ------------------------------------------------
   At the RET: RAX = str, and with K the length of str the final memory is repi m' m str K
   old new: each byte str + i (i < K) becomes new mod 2^8 if it was old mod 2^8 and is
   otherwise unchanged; all other bytes are unchanged. Byte addresses are mod 2^64.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strreplace at 0xffffffff81625820 (37 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strreplace_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = str, RSI = old, RDX = new, RSP = rsp, memory m. Precondition: str[0, K)
   nonzero and str[K] = 0. Output: RAX = str, RSP = rsp and repi at the RET
   0xffffffff81625844. The callee-saved registers are unchanged.
   Proof:
     invariant at the compare 0xffffffff8162582f (RCX = str ⊕ i, R8 = str[i], i < K, the
     first i bytes replaced). When old = 0 nothing is replaced: the loop stops at the NUL.
   strreplace_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strreplace_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan lk_swar lk_copy.
Open Scope N.

Theorem strreplace_nwc: forall s2 s1, lk_strreplace_amd64 s1 = lk_strreplace_amd64 s2.
Proof. reflexivity. Qed.

Theorem strreplace_welltyped: welltyped_prog x64typctx lk_strreplace_amd64.
Proof. exact welltyped. Qed.

Theorem strreplace_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strreplace_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* the string after replacing old by new in its first i bytes *)
Definition rep (m:memory) s i o n a :=
  if msub 64 a s <? i then (if m Ⓑ[a] =? o mod 2^8 then n mod 2^8 else m Ⓑ[a]) else m Ⓑ[a].
Definition repi (mem m:memory) s i o n := forall a, mem Ⓑ[a] = rep m s i o n a.

Definition strreplace_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81625844 => true
  | _ => false
  end | _ => false end.

Definition strreplace_invs (m s o n K rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81625820 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = o /\ st R_RDX = n /\ st R_RSP = rsp)
  | 0xffffffff8162582f => Some (st R_RAX = s /\ st R_RSI = o /\ st R_RDX = n /\ st R_RSP = rsp /\
       exists i, i < K /\ st R_RCX = s ⊕ i /\ st R_R8 = m Ⓑ[s + i] /\ repi (st V_MEM64) m s i o n)
  | 0xffffffff81625844 => Some (st R_RAX = s /\ st R_RSP = rsp /\ repi (st V_MEM64) m s K o n)
  | _ => None
  end | _ => None end.

Lemma byte_at_msub: forall (m:memory) a s, m Ⓑ[s + msub 64 a s] = m Ⓑ[a].
Proof. intros. rewrite <- getmem_mod_l, addr_msub, getmem_mod_l. reflexivity. Qed.

Lemma repi_0: forall m s o n, repi m m s 0 o n.
Proof. intros m s o n a. unfold rep. destruct (N.ltb_spec (msub 64 a s) 0). lia. reflexivity. Qed.

Lemma rep_read: forall mem m s i o n j, repi mem m s i o n -> j < 2^64 -> i <= j -> mem Ⓑ[s + j] = m Ⓑ[s + j].
Proof.
  intros mem m s i o n j MI J IJ. rewrite MI. unfold rep. rewrite msub_di by assumption.
  destruct (N.ltb_spec j i). lia. reflexivity.
Qed.

Lemma rep_hit: forall (mem m:memory) s i o n, repi mem m s i o n -> i < 2^64 - 1 -> m Ⓑ[s + i] = o mod 2^8 ->
  repi (mem [Ⓑ s + i := n]) m s (i + 1) o n.
Proof.
  intros mem m s i o n MI IL E a. rewrite store1_byte, MI, msub_add_distr. unfold rep.
  rewrite <- (byte_at_msub m a s). pose proof (msub_lt a s). set (t := msub 64 a s) in *.
  destruct (N.eqb_spec (msub 64 t i) 0) as [Z|Z].
    assert (TI: t = i) by (assert (E1: msub 64 t i < 1) by lia; apply (proj1 (msub_window t i 1 ltac:(lia) ltac:(assumption) ltac:(lia))) in E1; lia).
    rewrite TI, E, N.eqb_refl. replace (i <? i+1) with true by (symmetry; apply N.ltb_lt; lia). reflexivity.
  assert (t <> i) by (intro TI; apply Z; rewrite TI, msub_sub, N.sub_diag by lia; reflexivity).
  destruct (N.ltb_spec t i), (N.ltb_spec t (i+1)); try reflexivity; lia.
Qed.

Lemma rep_miss: forall (mem m:memory) s i o n, repi mem m s i o n -> m Ⓑ[s + i] <> o mod 2^8 ->
  repi mem m s (i + 1) o n.
Proof.
  intros mem m s i o n MI E a. rewrite MI. unfold rep.
  rewrite <- (byte_at_msub m a s). set (t := msub 64 a s) in *.
  destruct (N.ltb_spec t i), (N.ltb_spec t (i+1)); try reflexivity; try lia.
  replace t with i by lia. destruct (N.eqb_spec (m Ⓑ[s + i]) (o mod 2^8)). contradiction. reflexivity.
Qed.

Theorem strreplace_correct_lift:
  forall st t st' x' m s o n K rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81625820,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (O: st R_RSI = o) (Hn: st R_RDX = n) (RSP: st R_RSP = rsp)
         (SL: all_before m s K (fun b => b <> 0)) (SK: m Ⓑ[s + K] = 0),
  satisfies_all lk_strreplace_amd64 (strreplace_invs m s o n K rsp) strreplace_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SL SK. rename t1 into t.
  destruct_inv 64 PRE.

  { destruct PRE as [MEM [S [O [Hn RSP]]]].
    assert (SL0: s < 2^64) by (rewrite <- S; apply (MDL1 R_RDI 64), eq_refl).
    repeat x64_step; scan_subst; scan_bc.
      assert (K = 0). destruct (N.eq_dec K 0). assumption. exfalso. apply (SL 0). lia. rewrite N.add_0_r. assumption.
        subst K. split. reflexivity. split. reflexivity. apply repi_0.
      assert (0 < K). destruct (N.eq_dec K 0). subst K. rewrite N.add_0_r in SK. contradiction. lia.
        scan_refl. exists 0. split. assumption. split. rewrite N.add_0_r, N.mod_small; trivial.
        split. rewrite N.add_0_r. reflexivity. apply repi_0. }
  { destruct PRE as [AX [O [Hn [RSP [i [IK [CX [R8 MI]]]]]]]].
    pose proof (str_lt m s K SL SK) as KL.
    repeat x64_step; scan_subst; scan_bc; rewrite ?(rep_read _ m s i o n (i+1) MI) in * by lia.
      assert (K = i + 1). destruct (N.eq_dec K (i+1)). assumption. exfalso. apply (SL (i+1)). lia. assumption.
        subst K. split. reflexivity. split. reflexivity. apply rep_hit. assumption. lia. symmetry. assumption.
      assert (i + 1 < K). destruct (N.eq_dec K (i+1)). subst K. contradiction. lia.
        scan_refl. exists (i+1). split. assumption. split. scan_next. split. reflexivity.
        apply rep_hit. assumption. lia. symmetry. assumption.
      assert (K = i + 1). destruct (N.eq_dec K (i+1)). assumption. exfalso. apply (SL (i+1)). lia. assumption.
        subst K. split. reflexivity. split. reflexivity. apply rep_miss. assumption. intro E. apply BC. symmetry. assumption.
      assert (i + 1 < K). destruct (N.eq_dec K (i+1)). subst K. contradiction. lia.
        scan_refl. exists (i+1). split. assumption. split. scan_next. split. reflexivity.
        apply rep_miss. assumption. intro E. apply BC. symmetry. assumption. }
Qed.

Theorem strreplace_correct:
  forall prog (SUB: lk_strreplace_amd64 ⊆2 prog)
         st t st' x' m s o n K rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81625820,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (O: st R_RSI = o) (Hn: st R_RDX = n) (RSP: st R_RSP = rsp)
         (SL: all_before m s K (fun b => b <> 0)) (SK: m Ⓑ[s + K] = 0),
  satisfies_all prog (strreplace_invs m s o n K rsp) strreplace_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_strreplace_amd64 strreplace_invs strreplace_correct_lift. Qed.
