(* strspn -- length of a prefix of accepted bytes (musl x86_64, C)

   SEMANTICS
   ---------
   musl src/string/strspn.c:

       size_t strspn(const char *s, const char *c)
       {
           const char *a = s;
           size_t byteset[32/sizeof(size_t)] = { 0 };
           if (!c[0]) return 0;
           if (!c[1]) {
               for (; *s == *c; s++);
               return s-a;
           }
           for (; *c && BITOP(byteset, *(unsigned char * )c, |=); c++);
           for (; *s && BITOP(byteset, *(unsigned char * )s, &); s++);
           return s-a;
       }

   The 32-byte byteset is zeroed with two XMM stores and lives in the red
   zone (rsp-40 .. rsp-9); the function pushes nothing.

   SPECIFICATION (man 3 strspn, Linux man-pages 6.9.1)
   ---------------------------------------------------
     The strspn() function calculates the length (in bytes) of the initial
     segment of s which consists entirely of bytes in accept.
     RETURN VALUE: the number of bytes in the initial segment of s which
     consist only of bytes from accept.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            strspn at 0x24500 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py (XMM registers as slices of
            R_YMMn; see the overlay's header for what it adds to the trusted
            base).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s, RSI = c (accept); RSP = rsp; m = memory.  Precondition
            (str2_ok 40, strpbrk_proof.v): s and c are strings lying, through
            their terminators, outside the 40 bytes below rsp.
   Output:  At a RET (0x124573, 0x1245a5): RAX = k where s[0..k-1] are all in
            c (span) and s[k] is not (the terminator is never in c); nothing
            outside the 40 bytes below rsp changes; RSP = rsp; RBX, RBP,
            R12-R15 and DF are unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.strspn_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strcspn_proof CoqEtTu.proofs.strpbrk_proof.
Open Scope N.

(* s[0..k) consists of bytes of c *)
Definition span (m s c k:N) := forall i, i < k -> inset m c (m Ⓑ[s ⊕ i]).

Definition strspn_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x124573 | 0x1245a5 => true
  | _ => false end | _ => false end.

Definition strspn_post (s0:store) (m s c:N) (st:store) :=
  (exists k, st R_RAX = k /\ span m s c k /\ ~ inset m c (m Ⓑ[s ⊕ k])) /\
  stack_frame m (st V_MEM64) (s0 R_RSP) 40 /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st /\ st R_DF = s0 R_DF.

Definition strspn_invs (s0:store) (m s c:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x124500 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = c /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st /\ st R_DF = s0 R_DF)
  (* one accepted byte *)
  | 0x12456c => Some (exists k, st R_RAX = s ⊕ k /\ st R_RDI = s /\ st R_RDX mod 2^8 = m Ⓑ[c] /\ m Ⓑ[c] <> 0 /\ m Ⓑ[1 + c] = 0 /\
                      (forall i, i < k -> m Ⓑ[s ⊕ i] = m Ⓑ[c]) /\
                      stack_frame m (st V_MEM64) (s0 R_RSP) 40 /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st /\ st R_DF = s0 R_DF)
  (* building the byteset from c *)
  | 0x124540 => Some (exists i, (forall j, j < i -> m Ⓑ[c ⊕ j] <> 0) /\
                      bm (st V_MEM64) (s0 R_RSP ⊖ 40) (scanned m c i) /\ stack_frame m (st V_MEM64) (s0 R_RSP) 40 /\
                      st R_RSI = c ⊕ i /\ st R_RDI = s /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st /\ st R_DF = s0 R_DF)
  (* scanning s *)
  | 0x124584 => Some (exists k, st R_RAX = s ⊕ k /\ st R_RDI = s /\ span m s c k /\
                      bm (st V_MEM64) (s0 R_RSP ⊖ 40) (inset m c) /\ stack_frame m (st V_MEM64) (s0 R_RSP) 40 /\
                      st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st /\ st R_DF = s0 R_DF)
  | 0x124573 | 0x1245a5 => Some (strspn_post s0 m s c st)
  | _ => None
  end | _ => None end.

(* ---- facts ---- *)

Lemma fr40_byte: forall (m M:memory) rsp x n i, stack_frame m M rsp 40 -> ~ overlap 64 x n (rsp ⊖ 40) 40 -> i < n ->
  M Ⓑ[x ⊕ i] = m Ⓑ[x ⊕ i].
Proof.
  intros m M rsp x n i F NOV I. apply F.
  destruct (N.le_gt_cases 40 (msub 64 (x ⊕ i) (rsp ⊖ 40))) as [H|H]. exact H. exfalso.
  apply NOV. exists i, (msub 64 (x ⊕ i) (rsp ⊖ 40)). split. exact I. split. exact H. mlia.
Qed.

Lemma fr40_bm: forall (m M:memory) rsp q v, stack_frame m M rsp 40 -> q < 4 -> rsp < 2^64 ->
  stack_frame m (M [Ⓠ (rsp ⊖ 40) ⊕ 8 * q := v]) rsp 40.
Proof.
  intros m M rsp q v F Q RB b Bb. rewrite getmem_noverlap. apply F, Bb. intros [i [j [I [J E]]]]. mlia.
Qed.

Lemma fr40_init: forall (m:memory) rsp, rsp < 2^64 ->
  stack_frame m (m [Ⓧrsp ⊖ 40 := 0] [Ⓧrsp ⊖ 24 := 0]) rsp 40.
Proof.
  intros m rsp RB b Bb. rewrite !getmem_noverlap. reflexivity.
  intros [i [j [I [J E]]]]. mlia. intros [i [j [I [J E]]]]. mlia.
Qed.

Lemma bm40_init: forall (m:memory) rsp, rsp < 2^64 ->
  bm (m [Ⓧrsp ⊖ 40 := 0] [Ⓧrsp ⊖ 24 := 0]) (rsp ⊖ 40) (fun _ => False).
Proof.
  intros m rsp RB. apply bm_init. intros q Q. apply qw_zero. intros i I. rewrite add_mod_assoc.
  rewrite !byte_setmem_cases by (discriminate || reflexivity).
  destruct (N.ltb_spec (msub 64 (rsp ⊖ 40 ⊕ (8 * q + i)) (rsp ⊖ 24)) 16) as [H|H]. apply xbits_0_l.
  destruct (N.ltb_spec (msub 64 (rsp ⊖ 40 ⊕ (8 * q + i)) (rsp ⊖ 40)) 16) as [H'|H']. apply xbits_0_l.
  exfalso. mlia.
Qed.

Lemma inset_one_iff: forall m c b, c < 2^64 -> m Ⓑ[c] <> 0 -> m Ⓑ[1 + c] = 0 -> (inset m c b <-> b = m Ⓑ[c]).
Proof. exact inset_one'. Qed.

Lemma span_len: forall (m:memory) s c k Ls, m Ⓑ[s ⊕ Ls] = 0 -> span m s c k -> k <= Ls.
Proof.
  intros m s c k Ls Z SP. destruct (N.le_gt_cases k Ls) as [H|H]. exact H. exfalso.
  apply (inset_nz _ _ _ (SP Ls H)). exact Z.
Qed.

Ltac reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].
Ltac sexact := match goal with H: ?T |- ?G => constr_eq T G; exact H end.

Theorem strspn_correct:
  forall prog s0 t st' x' m s c
         (STRSPN: prog_subset strspn_amd64 prog)
         (ENTRY: startof t (x',st') = (Addr 0x124500, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (S: s0 R_RDI = s) (C: s0 R_RSI = c)
         (OK: str2_ok 40 m s c (s0 R_RSP)),
  satisfies_all prog (strspn_invs s0 m s c) strspn_exit ((x',st')::t).
Proof.
  intros prog s0 t st' x' m s c STRSPN ENTRY MDL MEM S C OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (SB: s < 2^64) by (rewrite <- S; apply (MDL R_RDI 64); reflexivity).
  assert (CB: c < 2^64) by (rewrite <- C; apply (MDL R_RSI 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=strspn_amd64); [exact STRSPN| |].
    intros a s1 t1 EXIT NOCODE. unfold strspn_invs.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m s c MDL MEM S C OK RB SB CB START.
  rename t1 into t. rename s1 into st'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply strspn_amd64.welltyped. intro MDL1.
  clear - PRE MDL1 OK RB SB CB. rename t1 into t.
  destruct OK as (Ls & Lc & NS & ZS & NC & ZC & OVs & OVc).
  assert (LsB: Ls < 2^64) by exact (nilfree_bound m s Ls NS ZS).
  destruct_inv 64 PRE.
  - destruct PRE as (MEM & RDI & RSI & RSP & CS & DFE).
    pose proof (fr40_init m (s0 R_RSP) RB) as FI.
    repeat x64_step.
    + apply N.eqb_eq in BC. split. exists 0. split. reflexivity.
      split. intros j J. exfalso. clear - J; lia. apply inset_empty'; assumption.
      split. exact FI. split. reflexivity. conj_tac.
    + apply N.eqb_neq in BC.
      assert (L1: 1 <= Lc) by exact (num_nz m c Lc ZC CB BC).
      rewrite <- c1_eq, (fr40_byte m _ _ c (Lc + 1) 1 FI OVc), c1_eq in BC0 by (clear - L1; lia).
      apply N.eqb_eq in BC0.
      exists 0. split. rewrite N.add_0_r. symmetry. apply N.mod_small, SB. split. reflexivity. split. reflexivity.
      split. exact BC. split. exact BC0. split. intros j J. exfalso. clear - J; lia.
      split. exact FI. split. reflexivity. conj_tac.
    + exists 0. split. intros j J. exfalso. clear - J; lia.
      split. eapply bm_equiv. exact (bm40_init m _ RB).
        intros b _. split. intros []. intros [j [J _]]. exfalso. clear - J; lia.
      split. exact FI. split. rewrite N.add_0_r. symmetry. apply N.mod_small, CB.
      split. exact RDI. split. reflexivity. conj_tac.
  - (* building the byteset *)
    destruct PRE as (i & NZ & BM & FR & RSI & RDI & RSP & CS & DFE).
    assert (IL: i <= Lc) by exact (prefix_le m c i Lc NZ ZC).
    assert (CI: s1 V_MEM64 Ⓑ[c ⊕ i] = m Ⓑ[c ⊕ i]) by (apply (fr40_byte _ _ _ _ (Lc + 1) _ FR OVc); clear - IL; lia).
    repeat x64_step.
    all: assert (CI': s1 V_MEM64 Ⓑ[c + i] = m Ⓑ[c ⊕ i]) by (rewrite <- CI; symmetry; apply getmem_mod_l).
    all: rewrite CI' in *; num_bc.
    + exists 0. split. rewrite N.add_0_r. symmetry. apply N.mod_small, SB. split. reflexivity.
      split. intros j J. exfalso. clear - J; lia.
      split. eapply bm_equiv. exact BM. intros b _. apply scanned_done. exact NZ. exact BC.
      split. exact FR. split. exact RSP. conj_tac.
    + rewrite or_store.
      exists (i + 1). split.
      { intros j J. destruct (N.eq_dec j i) as [->|NE]. exact BC. apply NZ. clear - J NE. lia. }
      split.
      { eapply bm_equiv. apply bm_set. apply byte_lt256. exact BM. intros b _. rewrite scanned_succ. reflexivity. }
      split.
      { apply fr40_bm. exact FR. apply N.div_lt_upper_bound. discriminate. apply byte_lt256. exact RB. }
      split. apply next_i. split. exact RDI. split. reflexivity. conj_tac.
  - (* one accepted byte *)
    destruct PRE as (k & RAX & RDI & RDX & C0 & C1 & EQ & FR & RSP & CS & DFE).
    assert (KL: k <= Ls).
    { destruct (N.le_gt_cases k Ls) as [H|H]. exact H. exfalso. apply C0. rewrite <- (EQ Ls H). exact ZS. }
    assert (SK: s1 V_MEM64 Ⓑ[s + k] = m Ⓑ[s ⊕ k]).
    { rewrite <- getmem_mod_l. apply (fr40_byte _ _ _ _ (Ls + 1) _ FR OVs). clear - KL; lia. }
    repeat x64_step.
    all: rewrite SK, RDX in BC; num_bc.
    + exists (k + 1). split. apply next_i. split. exact RDI. split. exact RDX. split. exact C0. split. exact C1.
      split. { intros i I. destruct (N.eq_dec i k) as [->|NE]. symmetry. exact BC. apply EQ. clear - I NE; lia. }
      split. exact FR. split. exact RSP. conj_tac.
    + split. exists k. split. apply N.mod_small. clear - KL LsB; lia.
      split. intros i I. apply (inset_one' m c _ CB C0 C1). apply EQ, I.
      intro IN. apply BC. symmetry. apply (inset_one' m c _ CB C0 C1). exact IN.
      split. exact FR. split. first [exact RSP | reflexivity]. conj_tac.
  - (* scanning s *)
    destruct PRE as (k & RAX & RDI & SP & BM & FR & RSP & CS & DFE).
    assert (KL: k <= Ls) by exact (span_len m s c k Ls ZS SP).
    assert (SK: s1 V_MEM64 Ⓑ[s + k] = m Ⓑ[s ⊕ k]).
    { rewrite <- getmem_mod_l. apply (fr40_byte _ _ _ _ (Ls + 1) _ FR OVs). clear - KL; lia. }
    repeat x64_step.
    all: rewrite SK in *.
    all: try rewrite bt_bit in BC0.
    all: num_bc.
    all: try rewrite Bool.negb_involutive in BC0.
    + split. exists k. split. apply N.mod_small. clear - KL LsB; lia.
      split. exact SP. intro IN. exact (inset_nz _ _ _ IN BC).
      split. exact FR. split. first [exact RSP | reflexivity]. conj_tac.
    + exists (k + 1). split. apply next_i. split. exact RDI.
      split. { intros i I. destruct (N.eq_dec i k) as [->|NE]. apply (BM _ (byte_lt256 _ _)), BC0. apply SP. clear - I NE; lia. }
      split. exact BM. split. exact FR. split. reflexivity. conj_tac.
    + split. exists k. split. apply N.mod_small. clear - KL LsB; lia.
      split. exact SP. intro IN. apply (BM _ (byte_lt256 _ _)) in IN. rewrite IN in BC0. discriminate BC0.
      split. exact FR. split. first [exact RSP | reflexivity]. conj_tac.
Qed.
