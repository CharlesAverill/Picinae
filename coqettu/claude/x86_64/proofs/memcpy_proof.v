(* memcpy -- copy memory (musl x86_64, C with GCC auto-vectorization)

   SEMANTICS
   ---------
   musl src/string/memcpy.c: copy bytes until s is 4-aligned (or n runs out);
   if d is then 4-aligned, copy 16 bytes at a time and finish with 8/4/2/1;
   otherwise, for n >= 32, copy 3, 2 or 1 bytes to align d and run one of
   three loops that assemble each destination word from two neighbouring
   source words by shifting (vectorized by GCC: PSHUFD/SHUFPS/PSLLD/PSRLD/
   POR on 16 bytes at a time), then finish with 16/8/4/2/1.  The misaligned
   path saves R14 and RBX on the stack.

   SPECIFICATION (man 3 memcpy, Linux man-pages 6.9.1)
   ---------------------------------------------------
     The memcpy() function copies n bytes from memory area src to memory
     area dest.  The memory areas must not overlap.  Use memmove(3) if the
     memory areas do overlap.
     RETURN VALUE: The memcpy() function returns a pointer to dest.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            memcpy at 0x23a40 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py (XMM registers as slices of
            R_YMMn; see the overlay's header for what it adds to the trusted
            base).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = d, RSI = s, RDX = n; RSP = rsp; DF = 0; m = memory.
            Precondition (memcpy_ok): n < 2^63; the n bytes at d, the n bytes
            at s and the 16 bytes below rsp are pairwise disjoint.
   Output:  At a RET (0x123baa, 0x123c6e): RAX = d; d[i] = (old) s[i] for
            i < n; every byte outside d[0..n) and the 16 bytes below rsp is
            unchanged; RSP = rsp; RBX, RBP, R12-R15 are unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.memcpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_memcpy_sets
               CoqEtTu.lib.x64_bitrefl.
Require Import CoqEtTu.proofs.memcpy_inv CoqEtTu.proofs.memcpy_sh.
Open Scope N.


Ltac rg := reg; first [reflexivity | sexact].
Ltac st0_tac := unfold st0; refine (conj _ (conj _ (conj _ (conj _ _)))); [ | reg | rg | rg | callee_saved_tac ].
Ltac st2_tac := unfold st2; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))); [ | reg | rg | rg | rg | rg | rg | rg ].

Lemma land_pow: forall x k, x .& 2^k = if N.testbit x k then 2^k else 0.
Proof.
  intros x k. apply N.bits_inj. intro i. rewrite N.land_spec, N.pow2_bits_eqb.
  destruct (N.eqb_spec k i) as [->|NE].
  - rewrite Bool.andb_true_r. destruct (N.testbit x i). symmetry. apply N.pow2_bits_true. symmetry. apply N.bits_0.
  - rewrite Bool.andb_false_r. destruct (N.testbit x k). symmetry. apply N.pow2_bits_false, NE. symmetry. apply N.bits_0.
Qed.

Lemma land_test: forall x k, (x .& 2^k =? 0) = ((x / 2^k) mod 2 =? 0).
Proof.
  intros x k. rewrite land_pow, <- N.testbit_spec'. destruct (N.testbit x k).
  - apply N.eqb_neq. apply N.pow_nonzero. discriminate.
  - reflexivity.
Qed.

(* "test $b" on a remainder, as arithmetic *)
Ltac bits_norm H :=
  first [ change 16 with (2^4) in H; rewrite land_test in H
        | change 8 with (2^3) in H; rewrite land_test in H
        | change 4 with (2^2) in H; rewrite land_test in H
        | change 2 with (2^1) in H; rewrite land_test in H | idtac ];
  cbn [N.pow Pos.pow Pos.iter Pos.mul] in H;
  first [apply N.eqb_eq in H | apply N.eqb_neq in H].

(* one piece of w bytes copied; CP is the copy hypothesis *)
Lemma cp_step': forall m1 M0 M d s k0 k k' n L a sa v,
  v = getmem 64 LittleE L M0 sa -> cp m1 M0 d s k0 -> k0 <= n -> cp m1 M d s k -> nov d s n -> n < 2^63 -> 0 < L ->
  k' = k + L -> k' <= n ->
  a mod 2^64 = (d + k) mod 2^64 -> sa mod 2^64 = (s + k) mod 2^64 ->
  cp m1 (setmem 64 LittleE L M a v) d s k'.
Proof.
  intros m1 M0 M d s k0 k k' n L a sa v V CP0 K0 CP NOV NB L0 KE KN A SA.
  exact (cp_step m1 M0 M d s k0 k k' n L a sa v CP0 K0 CP NOV NB L0 KE KN A SA V).
Qed.

Ltac piece CP KN NOV NB k w :=
  lazymatch goal with |- cp ?m1 (setmem 64 LittleE w ?M ?a ?v) ?d ?s ?k' =>
    lazymatch v with getmem 64 LittleE w ?M0 ?sa =>
      apply (cp_step' m1 M0 M d s k k k' _ w a sa v eq_refl CP KN CP NOV NB);
      [ reflexivity | first [reflexivity | clear; lia | idtac] | | addr | addr ] end end.

Lemma post0: forall s0 m d s n s1, s0 R_RSP < 2^64 -> cp m (s1 V_MEM64) d s n ->
  (forall i, i < n -> s1 V_MEM64 Ⓑ[d ⊕ i] = m Ⓑ[s ⊕ i]) /\
  (forall b, ~ (msub 64 b d < n) -> 16 <= msub 64 b (s0 R_RSP ⊖ 16) -> s1 V_MEM64 Ⓑ[b] = m Ⓑ[b]).
Proof.
  intros s0 m d s n s1 RB [C F]. split. exact C. intros b B _. apply F, B.
Qed.

Lemma far_slot: forall b rsp k, 16 <= msub 64 b (rsp ⊖ 16) -> (k = 8 \/ k = 16) -> ~ overlap 64 b 1 (rsp ⊖ k) 8.
Proof.
  intros b rsp k B K [x [y [X [Y E]]]]. unfold msub in *. change (2^64) with 18446744073709551616 in *.
  destruct K; subst k; lia.
Qed.

Lemma post2: forall s0 m d s n s1, cp (pushed s0 m) (s1 V_MEM64) d s n -> ~ overlap 64 s n (s0 R_RSP ⊖ 16) 16 ->
  (forall i, i < n -> s1 V_MEM64 Ⓑ[d ⊕ i] = m Ⓑ[s ⊕ i]) /\
  (forall b, ~ (msub 64 b d < n) -> 16 <= msub 64 b (s0 R_RSP ⊖ 16) -> s1 V_MEM64 Ⓑ[b] = m Ⓑ[b]).
Proof.
  intros s0 m d s n s1 [C F] NSS. split.
  - intros i I. rewrite (C i I). unfold pushed.
    rewrite !byte_setmem_cases by (discriminate || reflexivity).
    rewrite !(proj2 (N.ltb_ge _ _)) by (apply (out_slot s n); auto). reflexivity.
  - intros b B1 B2. rewrite (F b B1). unfold pushed.
    rewrite !getmem_noverlap by (apply far_slot; auto). reflexivity.
Qed.

(* a saved register's slot still holds it *)
Lemma slot2: forall s0 m d s n k M, cp (pushed s0 m) M d s k -> k <= n -> ~ overlap 64 d n (s0 R_RSP ⊖ 16) 16 ->
  s0 R_RSP < 2^64 -> s0 R_RBX < 2^64 -> s0 R_R14 < 2^64 ->
  M Ⓠ[s0 R_RSP ⊖ 16] = s0 R_RBX /\ M Ⓠ[s0 R_RSP ⊖ 8] = s0 R_R14.
Proof.
  intros s0 m d s n k M [C F] KN ND RB BX R14.
  assert (FR: forall j, (j = 8 \/ j = 16) -> M Ⓠ[s0 R_RSP ⊖ j] = pushed s0 m Ⓠ[s0 R_RSP ⊖ j]).
  { intros j J. apply getmem_frame_mem. intros a A. rewrite <- !getmem_1 with (e:=LittleE). apply F. intro H.
    apply ND. exists (msub 64 a d), (16 - j + msub 64 a (s0 R_RSP ⊖ j)). split. lia. split. lia.
    clear - A J. unfold msub in *. change (2^64) with 18446744073709551616 in *. destruct J; subst j; lia. }
  rewrite !FR by auto. unfold pushed. split.
  - rewrite getmem_setmem by discriminate. apply N.mod_small, BX.
  - rewrite getmem_noverlap, getmem_setmem; [apply N.mod_small, R14 | discriminate |].
    intros [x [y [X [Y E]]]]. clear - X Y E RB. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

(* entering the shift-merge loop for destination offset 4 - o *)
Ltac sh_entry o k :=
  bc_norm;
  match goal with |- context [msub 64 (?n - k) 4] =>
    assert (N32: 32 <= n - k) by (arith_only; lia);
    assert (R4: msub 64 (n - k) 4 = n - k - 4)
      by (match goal with NL: n < _ |- _ => clear - N32 NL end; unfold msub; change (2^64) with 18446744073709551616; lia);
    assert (Ro: msub 64 (n - k) o = n - k - o)
      by (match goal with NL: n < _ |- _ => clear - N32 NL end; unfold msub; change (2^64) with 18446744073709551616; lia);
    match goal with AL: forall x, x < _ -> _ |- _ =>
      rewrite R4, Ro, (AL (n - k - 4)) by (match goal with NL: n < _ |- _ => clear - NL end; change (2^64) with 18446744073709551616; lia) end;
    exists k, (n - k - 4 - (n - k - 4) mod 16), 0; rewrite !N.add_0_r;
    match goal with CP1: cp (pushed _ _) _ _ _ _, NOV: nov _ _ _ |- _ =>
      split; [ st2_tac; [clear - N32; lia |]
             | split; [clear; lia|]; split; [clear - N32; lia|]; split; [clear - N32; lia|]; split; [clear; lia|]; split; [reflexivity|];
               split; [addr|]; split; [addr|]; split; [addr|]; split; [reflexivity|]; split; [addr|]; split; [addr|]; split; [reflexivity|];
               rewrite getmem_mod_l;
               eapply (cp_load _ _ _ _ _ n 4 _ k CP1); [arith_only; lia | exact NOV | clear - N32; lia | reflexivity] ] end
  end.

Theorem memcpy_correct:
  forall prog s0 t s' x' m d s n
         (MEMCPY: prog_subset memcpy_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x123a40, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (D: s0 R_RDI = d) (S: s0 R_RSI = s) (Nn: s0 R_RDX = n)
         (DF: s0 R_DF = 0) (OK: memcpy_ok d s n (s0 R_RSP)),
  satisfies_all prog (memcpy_invs s0 m d s n) memcpy_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m d s n MEMCPY ENTRY MDL MEM D S Nn DF OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (BXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  assert (R14B: s0 R_R14 < 2^64) by (apply (MDL R_R14 64); reflexivity).
  assert (DB: d < 2^64) by (rewrite <- D; apply (MDL R_RDI 64); reflexivity).
  assert (SB: s < 2^64) by (rewrite <- S; apply (MDL R_RSI 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=memcpy_amd64); [exact MEMCPY| |].
    intros a s1 t1 EXIT NOCODE. unfold memcpy_invs.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m d s n MDL MEM D S Nn DF OK RB BXB R14B DB SB START.
  rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply memcpy_amd64.welltyped. intro MDL1.
  clear - PRE MDL1 OK RB BXB R14B DB SB. rename t1 into t.
  pose proof OK as (NOV & NDS & NSS & NB).
  assert (NL: n < 9223372036854775808) by exact NB.
  destruct_inv 64 PRE.
  all: try (first [ apply mid3 | apply fin3 | apply mid2 | apply fin2 | apply mid1 | apply fin1 ]; assumption).
  - (* 123a40 entry *)
    destruct PRE as (MEM & D & S & Nn & DF & RSP & CS).
    repeat x64_step.
    exists 0. split. st0_tac. clear; lia. rewrite <- MEM at 1. apply cp_0.
    rewrite !N.add_0_r, N.sub_0_r, !N.mod_small by assumption. conj_tac.
  - (* 123a65 byte loop *)
    destruct PRE as (k & (KN & CP & R8 & RSP & CS) & RDI & RSI & R9 & DF).
    pose proof CS as (B0 & B1 & B2 & B3 & B4 & B5).
    assert (AL: forall x, x < 2^64 -> x .& 18446744073709551600 = x - x mod 16) by exact land_align16.
    assert (CP1: cp (pushed s0 m) (s1 V_MEM64 [Ⓠs0 R_RSP ⊖ 8 := s0 R_R14] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBX]) d s k)
      by exact (cp_pushed s0 m _ d s k n CP KN NDS NSS).
    do 4 x64_step.
    + (* s is 4-aligned *)
      repeat x64_step.
      * (* d too: the 16-byte loop *)
        rewrite (AL (n - k)) by (clear - NL; change (2^64) with 18446744073709551616; lia).
        exists k, (n - k - (n - k) mod 16), 0. rewrite !N.add_0_r. clear BC BC0.
        split. st0_tac. exact KN. exact CP.
        split. clear; lia. split. clear - KN; lia. split. clear - KN; lia. split. clear; lia. split. reflexivity.
        split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
        split. addr. reflexivity.
      * sh_entry 2 k. piece CP1 KN NOV NB k 2. clear - N32; lia.
      * sh_entry 1 k. piece CP1 KN NOV NB k 1. clear - N32; lia.
      * sh_entry 3 k.
        lazymatch goal with |- cp ?m1 (setmem 64 LittleE 1 ?M ?a ?v) ?d ?s ?k' =>
          lazymatch v with getmem 64 LittleE 1 ?M0 ?sa =>
            apply (cp_step' m1 M0 M d s k (k + 2) k' n 1 a sa v eq_refl CP1 KN);
            [ piece CP1 KN NOV NB k 2; clear - N32; lia | exact NOV | exact NB | reflexivity
            | clear; lia | clear - N32; lia | addr | addr ] end end.
      * bc_norm; exists k; (split; [ st2_tac; [exact KN | exact CP1]
          | split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; arith_only; lia ]).
    + x64_step. x64_step.
      * match goal with H: (?x =? 0) = true |- _ => apply N.eqb_eq in H; rewrite H end.
        assert (KNE: k = n) by (arith_only; lia). subst k.
        repeat x64_step.
        -- exists n, 0, 0. rewrite !N.add_0_r. split. st0_tac. exact KN. exact CP.
           repeat split; try reflexivity; try (clear; lia); try sexact.
        -- unfold st0. split. exact KN. split. exact CP. conj_tac.
      * repeat x64_step. apply N.eqb_neq in BC0.
        exists (k + 1). split. st0_tac. clear - KN BC0; lia. piece CP KN NOV NB k 1. clear - KN BC0; lia.
        split. addr. split. addr. split; [|reflexivity].
        clear - BC0 NL. unfold msub. change (2^64) with 18446744073709551616. lia.
  - (* 123b50 16-byte loop *)
    destruct PRE as (k0 & q & j & (KN & CP & R8 & RSP & CS) & JQ & QN & NQ & Q16 & J16 & RDI & RSI & RAX & RCX & R10 & RDX & R9).
    repeat x64_step.
    all: rewrite (N.mod_small j) in BC by (clear - KN NL; change (2^64) with 18446744073709551616; lia).
    all: first [apply N.eqb_eq in BC; subst j | apply N.eqb_neq in BC].
    all: try (assert (RR: n - k0 ⊖ q = n - (k0 + q)) by (clear - QN NL; unfold msub; change (2^64) with 18446744073709551616; lia);
              rewrite RR; bits_norm BC0).
    + exists (k0 + q), (n - (k0 + q)). split. st0_tac. exact QN. exact CP.
      split. addr. split. addr. split. reflexivity. clear - QN NQ Q16 BC0. lia.
    + exists (k0 + q + 8), (n - (k0 + q)). split. st0_tac. clear - QN NQ Q16 BC0; lia.
      piece CP KN NOV NB (k0 + q) 8. clear - QN NQ Q16 BC0; lia.
      split. addr. split. addr. split. reflexivity. clear - QN NQ Q16 BC0. lia.
    + exists k0, q, (j + 16). split. st0_tac. clear - JQ QN BC Q16 J16; lia.
      piece CP KN NOV NB (k0 + j) 16. clear - JQ QN BC Q16 J16; lia.
      split. clear - JQ BC Q16 J16; lia. split. exact QN. split. exact NQ. split. exact Q16.
      split. clear - J16; lia. split. addr. split. addr. split. sexact. split. sexact. split. sexact. split. addr. sexact.
  - (* 123b77 *)
    destruct PRE as (k & r & (KN & CP & R8 & RSP & CS) & RAX & RDX & RCX & R16 & RK).
    repeat x64_step. all: bits_norm BC.
    + exists k, r. split. st0_tac. exact KN. exact CP. split. sexact. split. sexact. split. reflexivity. split. exact R16. clear - RK BC; lia.
    + exists (k + 4), r. split. st0_tac. clear - RK BC KN; lia. piece CP KN NOV NB k 4. clear - RK BC KN; lia.
      split. addr. split. addr. split. reflexivity. split. exact R16. clear - RK BC KN; lia.
  - (* 123b89 *)
    destruct PRE as (k & r & (KN & CP & R8 & RSP & CS) & RAX & RDX & RCX & R16 & RK).
    repeat x64_step. all: bits_norm BC.
    + exists k, r. split. st0_tac. exact KN. exact CP. split. sexact. split. sexact. split. reflexivity. split. exact R16. clear - RK BC; lia.
    + exists (k + 2), r. split. st0_tac. clear - RK BC KN; lia. piece CP KN NOV NB k 2. clear - RK BC KN; lia.
      split. addr. split. addr. split. reflexivity. split. exact R16. clear - RK BC KN; lia.
  - (* 123b9d *)
    destruct PRE as (k & r & (KN & CP & R8 & RSP & CS) & RAX & RDX & RCX & R16 & RK).
    repeat x64_step. all: first [apply N.eqb_eq in BC | apply N.eqb_neq in BC].
    + assert (KE: k = n) by (clear - KN RK BC; lia). subst k. unfold st0. split. exact KN. split. exact CP. conj_tac.
    + assert (KE: n = k + 1) by (clear - KN RK BC; lia). unfold st0.
      split. reflexivity. split. piece CP KN NOV NB k 1. exact KE. reflexivity. split. exact R8. split. exact RSP. conj_tac.
  - (* 123ba7 *)
    destruct PRE as (KN & CP & R8 & RSP & CS). repeat x64_step.
    destruct (post0 s0 m d s n s1 RB CP) as [P1 P2].
    split. reflexivity. split. exact P1. split. exact P2. conj_tac.
  - (* 123c04 *)
    destruct PRE as (k & (KN & CP & R8 & RSP & C1 & C2 & C3 & C4) & RSI & RDI & R9 & K32).
    repeat x64_step. all: bits_norm BC.
    + exists k, (n - k). split. st2_tac. exact KN. exact CP. split. sexact. split. addr. split. reflexivity. clear - BC K32; lia.
    + exists (k + 16), (n - k). split. st2_tac. clear - BC K32; lia. piece CP KN NOV NB k 16. clear - BC K32; lia.
      split. addr. split. addr. split. reflexivity. clear - BC K32; lia.
  - (* 123c1d *)
    destruct PRE as (k & r & (KN & CP & R8 & RSP & C1 & C2 & C3 & C4) & RSI & RAX & R9 & R32 & RK).
    repeat x64_step. all: bits_norm BC.
    + exists k, r. split. st2_tac. exact KN. exact CP. split. sexact. split. first [sexact | reflexivity | addr]. split. reflexivity. split. exact R32. clear - RK BC; lia.
    + exists (k + 8), r. split. st2_tac. clear - RK BC KN; lia. piece CP KN NOV NB k 8. clear - RK BC KN; lia.
      split. addr. split. addr. split. reflexivity. split. exact R32. clear - RK BC KN; lia.
  - (* 123c35 *)
    destruct PRE as (k & r & (KN & CP & R8 & RSP & C1 & C2 & C3 & C4) & RSI & RDI & R9 & R32 & RK).
    repeat x64_step. all: bits_norm BC.
    + exists k, r. split. st2_tac. exact KN. exact CP. split. sexact. split. sexact. split. reflexivity. split. exact R32. clear - RK BC; lia.
    + exists (k + 4), r. split. st2_tac. clear - RK BC KN; lia. piece CP KN NOV NB k 4. clear - RK BC KN; lia.
      split. addr. split. addr. split. reflexivity. split. exact R32. clear - RK BC KN; lia.
  - (* 123c48 *)
    destruct PRE as (k & r & (KN & CP & R8 & RSP & C1 & C2 & C3 & C4) & RSI & RDI & R9 & R32 & RK).
    repeat x64_step. all: bits_norm BC.
    + exists k, r. split. st2_tac. exact KN. exact CP. split. sexact. split. sexact. split. reflexivity. split. exact R32. clear - RK BC; lia.
    + exists (k + 2), r. split. st2_tac. clear - RK BC KN; lia. piece CP KN NOV NB k 2. clear - RK BC KN; lia.
      split. addr. split. addr. split. reflexivity. split. exact R32. clear - RK BC KN; lia.
  - (* 123c5d *)
    destruct PRE as (k & r & (KN & CP & R8 & RSP & C1 & C2 & C3 & C4) & RSI & RDI & R9 & R32 & RK).
    repeat x64_step. all: first [apply N.eqb_eq in BC | apply N.eqb_neq in BC].
    + assert (KE: k = n) by (clear - KN RK BC; lia). subst k. unfold st2. split. exact KN. split. exact CP. conj_tac.
    + assert (KE: n = k + 1) by (clear - KN RK BC; lia). unfold st2.
      split. reflexivity. split. piece CP KN NOV NB k 1. exact KE. reflexivity.
      split. exact R8. split. exact RSP. conj_tac.
  - (* 123c68 *)
    destruct PRE as (KN & CP & R8 & RSP & C1 & C2 & C3 & C4).
    destruct (slot2 _ _ _ _ _ _ _ CP KN NDS RB BXB R14B) as [SL1 SL2].
    destruct (post2 s0 m d s n s1 CP NSS) as [P1 P2].
    repeat x64_step.
    split. reflexivity. split. exact P1. split. exact P2. split. apply N.mod_small, RB.
    unfold callee_saved_eq. reg. rewrite SL1, SL2. repeat split; assumption.
Qed.
