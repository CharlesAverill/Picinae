(* strsep -- Split a string at the first delimiter
   (Linux 6.18.67, lib/string.c, x86_64)

   SEMANTICS
   ---------
   Split a string at the first delimiter. strsep(s, ct) reads p = *s; if p is NULL it
   returns NULL; otherwise it finds the first byte of p that occurs in ct (inlined strpbrk),
   overwrites it with NUL and sets *s just past it, or sets *s = NULL if there is none; it
   returns p.

   SPECIFICATION (see ../POSTCONDITIONS.md, "strsep")
   --------------------------------------------
   strsep_post: p = 0, RAX = 0 and memory unchanged; or p <> 0, RAX = p, and for the first
   index i at which p[i] is NUL or a byte of ct (bytes before i are nonzero and not in ct):
   if p[i] is NUL, memory = m with *s := 0; else memory = m with p[i] := 0 then *s := p + i
   + 1. in_ct m ct c: c is a non-NUL byte of the string ct.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol strsep at 0xffffffff81ec5c10 (94 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_strsep_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: RDI = s, RSI = ct, RSP = rsp, memory m, with p = m[s] (8 bytes). Pre: nowrap for
   ct and, if p <> 0, for p: no address of the string up to its NUL is 0 (the compiled code
   treats a pointer equal to 0 as not found, as the C NULL checks do). Output: strsep_post
   and RSP = rsp at the RET 0xffffffff81ec5c6d. Callee-saved registers are unchanged.
   Proof:
     invariants at the outer loop 0xffffffff81ec5c27 (R8 = p + i, RCX = p[i] <> 0, outer_ok
     .. i) and the inner loop 0xffffffff81ec5c40 (RAX = ct + j, RDX = ct[j] <> p[i], ct
     bytes before j nonzero and <> p[i]).
   strsep_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_strsep_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem strsep_nwc: forall s2 s1, lk_strsep_amd64 s1 = lk_strsep_amd64 s2.
Proof. reflexivity. Qed.

Theorem strsep_welltyped: welltyped_prog x64typctx lk_strsep_amd64.
Proof. exact welltyped. Qed.

Theorem strsep_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_strsep_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* c is one of the (non-NUL) bytes of the string ct *)
Definition in_ct (m:memory) ct c := exists j, (forall j', j' < j -> m Ⓑ[ct + j'] <> 0) /\ m Ⓑ[ct + j] <> 0 /\ m Ⓑ[ct + j] = c.

(* no byte address of a string, up to and including its NUL, is 0 (the string does not wrap through address 0) *)
Definition nowrap (m:memory) p := forall i, (forall i', i' < i -> m Ⓑ[p + i'] <> 0) -> p ⊕ i <> 0.

Definition strsep_post (m:memory) s ct p (mem':memory) rax :=
  p = 0 /\ rax = 0 /\ mem' = m \/
  p <> 0 /\ rax = p /\ exists i, (forall i', i' < i -> m Ⓑ[p + i'] <> 0 /\ ~ in_ct m ct (m Ⓑ[p + i'])) /\
    (m Ⓑ[p + i] = 0 /\ mem' = m [Ⓠ s := 0] \/
     m Ⓑ[p + i] <> 0 /\ in_ct m ct (m Ⓑ[p + i]) /\ mem' = m [Ⓑ p + i := 0] [Ⓠ s := p ⊕ (i + 1)]).

Definition strsep_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec5c6d => true
  | _ => false
  end | _ => false end.

Definition outer_ok (m:memory) ct p i := forall i', i' < i -> m Ⓑ[p + i'] <> 0 /\ ~ in_ct m ct (m Ⓑ[p + i']).

Definition strsep_invs (m s ct p rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81ec5c10 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = ct /\ st R_RSP = rsp)
  | 0xffffffff81ec5c27 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = ct /\ st R_RSP = rsp /\ st R_R10 = p /\ p <> 0 /\
       st R_R9 = m Ⓑ[ct] /\ exists i, st R_R8 = p ⊕ i /\ st R_RCX = m Ⓑ[p + i] /\ m Ⓑ[p + i] <> 0 /\ outer_ok m ct p i)
  | 0xffffffff81ec5c40 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = ct /\ st R_RSP = rsp /\ st R_R10 = p /\ p <> 0 /\
       st R_R9 = m Ⓑ[ct] /\ exists i, st R_R8 = p ⊕ i /\ st R_RCX = m Ⓑ[p + i] /\ m Ⓑ[p + i] <> 0 /\ outer_ok m ct p i /\
       exists j, st R_RAX = ct ⊕ j /\ st R_RDX = m Ⓑ[ct + j] /\ m Ⓑ[ct + j] <> m Ⓑ[p + i] /\
         forall j', j' < j -> m Ⓑ[ct + j'] <> 0 /\ m Ⓑ[ct + j'] <> m Ⓑ[p + i])
  | 0xffffffff81ec5c6d => Some (st R_RSP = rsp /\ strsep_post m s ct p (st V_MEM64) (st R_RAX))
  | _ => None
  end | _ => None end.

Lemma notin: forall m ct c j, (forall j', j' < j -> m Ⓑ[ct + j'] <> 0 /\ m Ⓑ[ct + j'] <> c) -> m Ⓑ[ct + j] = 0 ->
  ~ in_ct m ct c.
Proof.
  intros m ct c j JOK Z [j2 [PRE [NZ E]]]. destruct (N.lt_trichotomy j2 j) as [H|[H|H]].
  apply (JOK j2 H). assumption. subst j2. contradiction. apply (PRE j H Z).
Qed.

Lemma outer_ext: forall m ct p i, outer_ok m ct p i -> m Ⓑ[p + i] <> 0 -> ~ in_ct m ct (m Ⓑ[p + i]) ->
  outer_ok m ct p (i+1).
Proof.
  intros m ct p i OK NZ NI i' I. destruct (N.lt_ge_cases i' i). apply OK; assumption.
  replace i' with i by lia. split; assumption.
Qed.

Lemma qstore_val: forall (mem:memory) s p i, mem [Ⓠ s := 1 + p + i] = mem [Ⓠ s := p ⊕ (i + 1)].
Proof.
  intros. rewrite <- (setmem_mod_r _ _ 8 _ _ (1 + p + i)), <- (setmem_mod_r _ _ 8 _ _ (p ⊕ (i+1))).
  change (2^(8*8)) with (2^64). rewrite N.mod_mod by discriminate. f_equal. f_equal. lia.
Qed.

Theorem strsep_correct_lift:
  forall st t st' x' m s ct p rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5c10,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (CT: st R_RSI = ct) (RSP: st R_RSP = rsp)
         (P: m Ⓠ[s] = p) (NWP: p <> 0 -> nowrap m p) (NWC: nowrap m ct),
  satisfies_all lk_strsep_amd64 (strsep_invs m s ct p rsp) strsep_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 P NWP NWC. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [S [CT RSP]]].
    assert (CTB: ct < 2^64) by (rewrite <- CT; apply MDL1 with (v:=R_RSI); reflexivity).
    repeat x64_step; scan_subst; scan_bc; rewrite ?P in *.
      split. reflexivity. left. split. assumption. split. assumption. reflexivity.
      split. reflexivity. right. split. assumption. split. reflexivity. exists 0. split. intros i' I; lia.
        left. split. rewrite N.add_0_r. assumption. reflexivity.
      assert (PB: p < 2^64) by (rewrite <- P; apply getmem_bound).
        scan_refl. exists 0. split. rewrite N.add_0_r, N.mod_small; [reflexivity|assumption].
        split. rewrite N.add_0_r. reflexivity. split. rewrite N.add_0_r. assumption. intros i' I; lia. }
  { destruct PRE as [MEM [S [CT [RSP [R10 [PNZ [R9 [i [R8 [CX [CNZ OK]]]]]]]]]]].
    assert (CTB: ct < 2^64) by (rewrite <- CT; apply MDL1 with (v:=R_RSI); reflexivity).
    assert (C0: ct <> 0) by (intro Z; apply (NWC 0); [intros; lia | rewrite Z; reflexivity]).
    repeat x64_step; scan_subst; scan_bc; try contradiction.
      exfalso. apply (NWP PNZ i); [intros i' I; apply OK; assumption | assumption].
      split. reflexivity. right. split. assumption. split. reflexivity. exists i. split. assumption.
        right. split. assumption. split. exists 0. split. intros; lia. rewrite N.add_0_r. split. rewrite <- BC. assumption. symmetry; assumption.
        apply qstore_val.
      scan_refl. exists i. split. reflexivity. split. reflexivity. split. assumption. split. assumption.
        exists 0. split. rewrite N.add_0_r, N.mod_small; [reflexivity|assumption]. rewrite N.add_0_r.
        split. reflexivity. split. intro E; apply BC; symmetry; assumption. intros; lia. }
  { destruct PRE as [MEM [S [CT [RSP [R10 [PNZ [R9 [i [R8 [CX [CNZ [OK [j [AX [DX [NE JOK]]]]]]]]]]]]]]]].
    assert (JOK1: m Ⓑ[ct + j] <> 0 -> forall j', j' < j + 1 -> m Ⓑ[ct + j'] <> 0) by
      (intros CJ j' J; destruct (N.lt_ge_cases j' j); [apply JOK; assumption | replace j' with j by lia; assumption]).
    repeat x64_step; scan_subst; scan_bc;
      try (exfalso; apply (NWC (j+1)); [exact (JOK1 BC) | rewrite <- scan_addr1; assumption]);
      try (exfalso; apply (NWP PNZ i); [intros i' I; apply OK; assumption | assumption]).
      split. reflexivity. right. split. assumption. split. reflexivity. exists (i+1). split.
        apply outer_ext; [assumption|assumption|]. apply (notin m ct _ j); assumption.
        left. split. assumption. reflexivity.
      scan_refl. exists (i+1). split. apply scan_addr1. split. reflexivity. split. assumption.
        apply outer_ext; [assumption|assumption|]. apply (notin m ct _ j); assumption.
      split. reflexivity. right. split. assumption. split. reflexivity. exists i. split. assumption.
        right. split. assumption. split. exists (j+1). split. exact (JOK1 BC). split. rewrite BC0. assumption. assumption.
        apply qstore_val.
      scan_refl. exists i. split. reflexivity. split. reflexivity. split. assumption. split. assumption.
        exists (j+1). split. apply scan_addr1. split. reflexivity. split. assumption.
        intros j' J. destruct (N.lt_ge_cases j' j). apply JOK; assumption. replace j' with j by lia. split; assumption. }
Qed.

Theorem strsep_correct:
  forall prog (SUB: lk_strsep_amd64 ⊆2 prog)
         st t st' x' m s ct p rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81ec5c10,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (CT: st R_RSI = ct) (RSP: st R_RSP = rsp)
         (P: m Ⓠ[s] = p) (NWP: p <> 0 -> nowrap m p) (NWC: nowrap m ct),
  satisfies_all prog (strsep_invs m s ct p rsp) strsep_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_strsep_amd64 strsep_invs strsep_correct_lift. Qed.
