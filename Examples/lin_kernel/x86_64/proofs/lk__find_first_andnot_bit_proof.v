(* _find_first_andnot_bit -- Returns the index of the first bit set in a1 and clear in a2, or size if there is none below size (FIND_FIRST_BIT on a1[idx] & ~a2[idx])
   (Linux 6.18.67, lib/find_bit.c, x86_64)

   SEMANTICS
   ---------
   Returns the index of the first bit set in a1 and clear in a2, or size if there is none
   below size (FIND_FIRST_BIT on a1[idx] & ~a2[idx]).

   SPECIFICATION (see ../POSTCONDITIONS.md, "_find_first_andnot_bit")
   ------------------------------------------------------------
   abit m a1 a2 i = bit m a1 i && negb (bit m a2 i). ffn_post: r <= size, abit r holds if r
   < size, and abit is false below r. Precondition: size + 64 <= 2^64.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol _find_first_andnot_bit at 0xffffffff81620b50 (59 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk__find_first_andnot_bit_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = a1, rsi = a2, rdx = size. Output: rax.
   Proof:
     Loop head 0xffffffff81620b6d: r8 = k, r9 = 64k < size, and the words of ~a2 & a1 below
     k are zero. At the TZCNT (0xffffffff81620b7a) rcx holds the nonzero word k;
     tzcnt64_rcx_exec (lk_tzcnt.v) and tz_result give its lowest set bit, and the result is
     min(64k + tz, size).
   ffn_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk__find_first_andnot_bit_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_tzcnt.
Open Scope N.

Theorem ffn_nwc: forall s2 s1, lk__find_first_andnot_bit_amd64 s1 = lk__find_first_andnot_bit_amd64 s2.
Proof. reflexivity. Qed.

Theorem ffn_welltyped: welltyped_prog x64typctx lk__find_first_andnot_bit_amd64.
Proof. exact welltyped. Qed.

Theorem ffn_preserves_memory:
  forall_endstates lk__find_first_andnot_bit_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem ffn_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk__find_first_andnot_bit_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* Bit i of the bitmap at addr: bit i mod 64 of word i/64. *)
Definition bit (m:memory) (addr i:N) := N.testbit (m Ⓠ[addr ⊕ 8*(i/64)]) (i mod 64).

(* find_first_andnot_bit(a1, a2, size) = r: the first bit set in a1 and clear in a2 *)
Definition abit (m:memory) a1 a2 i := bit m a1 i && negb (bit m a2 i).

Definition ffn_post (m:memory) (a1 a2 size r:N) :=
  r <= size /\ (r < size -> abit m a1 a2 r = true) /\ forall i, i < r -> abit m a1 a2 i = false.

Lemma bit_word: forall m addr k j, j < 64 ->
  bit m addr (64*k + j) = N.testbit (m Ⓠ[addr ⊕ 8*k]) j.
Proof.
  intros. unfold bit.
  replace ((64*k + j) / 64) with k by (apply N.div_unique with j; lia).
  replace ((64*k + j) mod 64) with j by (apply N.mod_unique with k; lia). reflexivity.
Qed.

Lemma abit_word: forall m a1 a2 k j, j < 64 ->
  abit m a1 a2 (64*k + j) = N.testbit (N.lnot (m Ⓠ[a2 ⊕ 8*k]) 64 .& m Ⓠ[a1 ⊕ 8*k]) j.
Proof.
  intros. unfold abit. rewrite !bit_word, N.land_spec, N.lnot_spec_low by assumption.
  destruct (N.testbit (m Ⓠ[a1 ⊕ 8*k]) j), (N.testbit (m Ⓠ[a2 ⊕ 8*k]) j); reflexivity.
Qed.

Lemma rq: forall (m:memory) a k, m Ⓠ[a + k*8] = m Ⓠ[a ⊕ 8*k].
Proof. intros. rewrite <- (getmem_mod_l _ _ _ m (a + k*8)). do 3 f_equal. lia. Qed.

Definition ffn_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81620b89 | 0xffffffff81620b8a => true
  | _ => false
  end | _ => false end.

Definition ffn_invs (m a1 a2 size rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81620b50 => Some (s V_MEM64 = m /\ s R_RDI = a1 /\ s R_RSI = a2 /\ s R_RDX = size /\ s R_RSP = rsp)
  | 0xffffffff81620b6d => Some (s V_MEM64 = m /\ s R_RAX = size /\ s R_RSP = rsp /\ s R_RDI = a1 /\ s R_RSI = a2 /\
                            exists k, s R_R8 = k /\ s R_R9 = 64*k /\ 64*k < size /\
                            forall i, i < 64*k -> abit m a1 a2 i = false)
  | 0xffffffff81620b7a => Some (s V_MEM64 = m /\ s R_RAX = size /\ s R_RSP = rsp /\
                            exists k, s R_R9 = 64*k /\ 64*k < size /\ s R_RCX = N.lnot (m Ⓠ[a2 ⊕ 8*k]) 64 .& m Ⓠ[a1 ⊕ 8*k] /\
                            N.lnot (m Ⓠ[a2 ⊕ 8*k]) 64 .& m Ⓠ[a1 ⊕ 8*k] <> 0 /\ forall i, i < 64*k -> abit m a1 a2 i = false)
  | 0xffffffff81620b89 | 0xffffffff81620b8a => Some (ffn_post m a1 a2 size (s R_RAX) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem ffn_correct_lift:
  forall s t s' x' m a1 a2 size rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620b50,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (A1: s R_RDI = a1) (A2: s R_RSI = a2) (SIZE: s R_RDX = size) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all lk__find_first_andnot_bit_amd64 (ffn_invs m a1 a2 size rsp) ffn_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 SZ. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [A1 [A2 [SIZE RSP]]]].
    repeat x64_step; scan_subst; scan_bc.
    split; [|reflexivity]. split. lia. split. intro; lia. intros i I; lia.
    split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
      exists 0. split. reflexivity. split. reflexivity. split. lia. intros i I; lia. }
  { destruct PRE as [MEM [RAX [RSP [A1 [A2 [k [R8 [R9 [KS ZK]]]]]]]]].
    assert (ZW: N.lnot (m Ⓠ[a2 ⊕ 8*k]) 64 .& m Ⓠ[a1 ⊕ 8*k] = 0 -> forall i, 64*k <= i < 64*k + 64 -> abit m a1 a2 i = false).
      intros Z i I. replace i with (64*k + (i - 64*k)) by lia. rewrite abit_word by lia.
      rewrite Z. apply N.bits_0.
    repeat x64_step; scan_subst; scan_bc; rewrite ?rq in *; rewrite ?(N.mod_small (64 + 64*k)) in * by lia.
    split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
      exists (k+1). split. rewrite N.add_comm. apply N.mod_small. lia. split. lia. split. lia.
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia. apply ZW; [assumption|lia].
    split; [|reflexivity]. split. lia. split. intro; lia.
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia. apply ZW; [assumption|lia].
    split. reflexivity. split. reflexivity. split. reflexivity. exists k.
      split. reflexivity. split. assumption. split. reflexivity. split; assumption. }
  { destruct PRE as [MEM [RAX [RSP [k [R9 [KS [CX [NZ ZK]]]]]]]].
    assert (RB: s1 R_RCX < 2^64) by (rewrite CX; eapply N.le_lt_trans; [apply N.land_le_r|apply getmem_bound]).
    destruct (tz_result 64 (s1 R_RCX) ltac:(lia) RB) as [_ TR].
    destruct (TR ltac:(rewrite CX; exact NZ)) as [R64 [RT RL]].
    set (r := fst (N.iter (N.succ 64) (tz_step 64) (0, s1 R_RCX))) in *.
    change (N.succ 64) with 65 in r.
    eapply NIStep; [reflexivity|reflexivity|].
    intros c1 s2 x1 XS.
    apply tzcnt64_rcx_exec in XS. cbv zeta in XS. destruct XS as [-> RST].
    rewrite RST, exitof_none. simpl (0xffffffff81620b7a + 5). fold r.
    rewrite CX in RT, RL.
    assert (ADD: 64*k ⊕ r = 64*k + r) by (apply N.mod_small; lia).
    assert (SUB: size ⊖ 64*k = size - 64*k) by mlia.
    assert (Z: forall i, i < 64*k + r -> abit m a1 a2 i = false).
      intros i I. destruct (N.lt_ge_cases i (64*k)). apply ZK; lia.
      replace i with (64*k + (i - 64*k)) by lia. rewrite abit_word by lia. apply RL. lia.
    repeat x64_step; rewrite ?ADD, ?SUB, ?(N.mod_small r) in * by lia.
    destruct (N.ltb_spec size (64*k + r)), (N.eqb_spec (size - 64*k) r); simpl in BC; try discriminate.
      split; [|assumption]. split. lia. split. intro. rewrite abit_word by lia. exact RT. exact Z.
    assert (size <= 64*k + r) by
      (destruct (N.ltb_spec size (64*k + r)), (N.eqb_spec (size - 64*k) r); simpl in BC; try lia;
       contradiction BC; reflexivity).
      split; [|assumption]. split. lia. split. intro; lia. intros i I. apply Z. lia. }
Qed.

Theorem ffn_correct:
  forall prog (SUB: lk__find_first_andnot_bit_amd64 ⊆2 prog)
         s t s' x' m a1 a2 size rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81620b50,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (A1: s R_RDI = a1) (A2: s R_RSI = a2) (SIZE: s R_RDX = size) (RSP: s R_RSP = rsp)
         (SZ: size + 64 <= 2^64),
  satisfies_all prog (ffn_invs m a1 a2 size rsp) ffn_exit ((x',s')::t).
Proof. intros. lift_to_prog lk__find_first_andnot_bit_amd64 ffn_invs ffn_correct_lift. Qed.
