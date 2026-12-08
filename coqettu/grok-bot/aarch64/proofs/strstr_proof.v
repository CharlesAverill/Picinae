(* strstr -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls strchr;
   inlined two-, three- and four-byte window searches; tail-calls twoway_strstr)

   SEMANTICS
   ---------
   musl src/string/strstr.c:
       char *strstr(const char *h, const char *n)
       { if (!n[0]) return (char * )h;
         h = strchr(h, *n);
         if (!h || !n[1]) return (char * )h;
         if (!h[1]) return 0;
         if (!n[2]) return twobyte_strstr((void * )h, (void * )n);
         if (!h[2]) return 0;
         if (!n[3]) return threebyte_strstr((void * )h, (void * )n);
         if (!h[3]) return 0;
         if (!n[4]) return fourbyte_strstr((void * )h, (void * )n);
         return twoway_strstr((void * )h, (void * )n); }
   twobyte/threebyte/fourbyte_strstr are inlined: a big-endian window of the
   last 2/3/4 haystack bytes (built with rev16 / shifts / rev) is compared with
   the same window of the needle, shifting in one byte per iteration, until it
   matches (return its start) or the haystack ends (return 0).
   The compiled code: 0x15f684 ldrb/cbnz (empty needle: ret h); 32-byte frame
   (x29, x30, n at sp-8); bl strchr (0x15ebcc); the byte tests above; the
   window loops at 0x15f720 (2), 0x15f768 (3), 0x15f79c (4); ret at 0x15f7c0;
   long needles restore the frame and `b twoway_strstr` (0x15f6f4).

   SPECIFICATION (man 3 strstr, Linux man-pages 6.9.1)
   ---------------------------------------------------
     The strstr() function finds the first occurrence of the substring
     needle in the string haystack.  The terminating null bytes ('\0') are
     not compared.
     RETURN VALUE: these functions return a pointer to the beginning of the
     located substring, or NULL if the substring is not found.  If needle is
     the empty string, the return value is always haystack itself.

   CALLEES
   -------
   strchr (and through it strchrnul and strlen) is proved code: the theorem
   is about the program ss_prog = strstr + strchr + strchrnul + strlen
   (any prog containing them, via prog_subset), and strchr's own theorem is
   reused unchanged at levels 0-2 beneath strstr's level 3
   (strstr_callees.v: strchr_correct_in_strstr, by satisfies_all_transfer).

   THE TAIL CALL TO twoway_strstr
   ------------------------------
   For needles of length >= 5 the exit is the branch 0x15f6f4 itself (before
   it executes): SP, X29, X30 as on entry, X1 = n, X0 = h + k where h + k is
   the first occurrence of n[0] in h, h[k..k+3] are non-zero, and no match
   starts before k (ss_post_tw).  twoway_strstr itself is not verified here.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            strstr at 0x5f684 (ELF vaddr); 0x15f684 in Ghidra (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/strstr_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = h (haystack), X1 = n (needle), SP = sp, X30 = raddr,
            X29 = x29, memory mem; the strings have lengths hl and nl
            (slen: bytes before the length non-zero, byte at the length 0);
            0 < h (strchr's NULL result must not be a valid match address);
            128 <= sp; neither string (with its terminator) overlaps the
            128 bytes below sp used by strstr and strchr's frames;
            h + hl < 2^64, n + nl < 2^64.
   Output:  RET 0x15f68c / 0x15f7c0 (ss_post): SP = sp, X30 = raddr,
            X29 = x29, the string bytes are unchanged, and either
            X0 = h + i where i is the first position with i + nl <= hl at
            which the needle occurs (matchat), or X0 = 0 and no such position
            exists.  This covers needles of length 0..4 and every needle when
            the haystack ends within 4 bytes of the first n[0].
            Tail call 0x15f6f4 (ss_post_tw): as described above.
            Partial correctness only.
 *)

From Stdlib Require Import Utf8 NArith Lia List Bool.
Require Import Picinae_armv8.
From Grok.lifted Require strchr_armv8 strchrnul_armv8 strlen_armv8.
From Grok.lifted Require strstr_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall.
From Grok.proofs Require strchr_callees strchr_proof.
From Grok.proofs Require Import strstr_defs strstr_callees strstr_vc_pre strstr_lib strstr_win strstr_loop2 strstr_loop3 strstr_loop4.
Import ARM8Notations.
Open Scope N.

Ltac ss_frame := split; [first [reflexivity | apply N.mod_small; assumption]|]; split; [assumption|]; split; [assumption|];
  try (split; [lia|]); split; [split; assumption|].

Theorem strstr_partial_correctness:
  ∀ prog s sp mem raddr x29 h n hl nl t xs'
    (P3: prog_subset strstr_armv8.strstr_armv8 prog) (P2: prog_subset strchr_armv8.strchr_armv8 prog)
    (P1: prog_subset strchrnul_armv8.strchrnul_armv8 prog) (P0: prog_subset strlen_armv8.strlen_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x15f684, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr) (X0: s R_X0 = h) (X1: s R_X1 = n) (X29: s R_X29 = x29)
    (HL: slen mem h hl) (NL: slen mem n nl) (S128: 128 <= sp)
    (HS: h + hl + 1 <= sp - 128 \/ sp <= h) (NS: n + nl + 1 <= sp - 128 \/ sp <= n)
    (HB: h + hl < 2^64) (NB: n + nl < 2^64) (HZ: 0 < h),
  satisfies_all prog (invs3 sp mem raddr x29 h n hl nl 0 0) (exits3 sp mem raddr x29 h n hl nl 0 0) (xs'::t).
Proof.
  intros.
  pose proof (MDL R_SP 64 eq_refl) as SB. rewrite SP in SB. simpl in SB.
  eapply satisfies_all_pmono with (p1:=ss_prog).
    apply ss_prog_mono; assumption.
    intros a s1 t1 EXIT NOCODE. unfold invs3, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X1 X29 HL NL S128 HS NS HB NB HZ SB START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply ss_prog_welltyped. intro MDL1.
  clear - PRE MDL1 HL NL S128 HS NS HB NB HZ SB. rename t1 into t.
  destruct_inv 64 PRE.
  - (* entry *)
    destruct PRE as (X0 & X1 & MEM & SP & X30 & X29).
    pose proof (MDL1 R_X29 64 eq_refl) as W29. pose proof (MDL1 R_X30 64 eq_refl) as W30.
    rewrite X29 in W29; rewrite X30 in W30; simpl in W29, W30.
    arm8_step. arm8_step.
    2: { (* empty needle: return h *)
         assert (NL0: nl = 0).
         { rewrite N.shiftr_0_r, N.mod_small in BC by (pose proof (byte_lt mem n); lia).
           apply negb_false_iff, N.eqb_eq in BC. destruct (N.eq_dec nl 0) as [|NZ]; [assumption|].
           exfalso. destruct NL as [NF _]. apply (NF 0). lia. rewrite N.add_0_r. exact BC. }
         subst nl.
         repeat split; try reflexivity; try (intros; reflexivity); try assumption.
         left. exists 0. split. lia. split. intros j J; lia. split. intros i' I'; lia. rewrite N.add_0_r; first [reflexivity | assumption]. }
    do 6 arm8_step.
    set (s2 := update _ _ _).
    eapply models_after_steps. eassumption. apply ss_prog_welltyped. intro MDL2.
    eapply (perform_call 2 3 eq_refl _ (invs sp mem raddr x29 h n hl nl (s2 V_MEM64) (s2 R_X1))).
    intros. eapply (strchr_correct_in_strstr sp mem raddr x29 h n hl nl); [eassumption | eassumption | ..].
    all: try reflexivity.
    exact X0.
    intros a' s' t2 ENT XP UT PRE. apply ssq_pre in PRE.
    destruct PRE as (-> & RSP' & R30' & R29' & m' & r & MEM' & MF & SPEC & R0).
    assert (C8: strchr_callees.c8 (s2 R_X1) = mem Ⓑ[n]).
    { unfold strchr_callees.c8. change (s2 R_X1) with (mem Ⓑ[n]). apply N.mod_small. apply byte_lt. }
    assert (M2: s2 V_MEM64 = mem [Ⓠ sp ⊖ 32 := x29] [Ⓠ sp ⊖ 24 := raddr] [Ⓠ sp ⊖ 8 := n]) by reflexivity.
    rewrite C8 in SPEC, R0.
    assert (N0: mem Ⓑ[n] <> 0).
    { rewrite N.shiftr_0_r, N.mod_small in BC by (pose proof (byte_lt mem n); lia).
      apply negb_true_iff, N.eqb_neq in BC. exact BC. }
    assert (AG: ss_ag sp mem raddr x29 h n hl nl m').
    { assert (AG0: ss_ag sp mem raddr x29 h n hl nl (s2 V_MEM64)).
      { rewrite M2. eapply ag_entry; try eassumption; lia. }
      edestruct (ag_chr sp mem raddr x29 h n hl nl) with (m := s2 V_MEM64) (cc := s2 R_X1) as [A1 A2].
      all: first [exact AG0 | assumption | (destruct MF as [-> | ->]; assumption)]. }
    destruct SPEC as (k & K64 & SC & HK & ->).
    assert (KL: k <= hl) by (eapply scan_le; eassumption).
    assert (HK': h ⊕ k = h + k) by (apply N.mod_small; lia).
    rewrite HK' in R0.
    assert (E0: m' Ⓑ[h + k] = mem Ⓑ[h + k]) by (eapply ag_h; eassumption).
    assert (SCm: ∀ i, i < k -> mem Ⓑ[h + i] <> 0 /\ mem Ⓑ[h + i] <> mem Ⓑ[n]).
    { intros i I. rewrite <- (ag_h sp mem raddr x29 h n hl nl m' i) by (assumption || lia). apply SC. exact I. }
    assert (Q8: m' Ⓠ[sp ⊖ 8] = n) by (apply AG).
    assert (NL1: 1 <= nl).
    { destruct NL as [_ NZ]. destruct (N.eq_dec nl 0) as [->|]; [|lia]. rewrite N.add_0_r in NZ. contradiction. }
    destruct (N.eqb_spec (m' Ⓑ[h + k]) (mem Ⓑ[n])) as [F|F]; rewrite ?(proj2 (N.eqb_eq _ _) F), ?(proj2 (N.eqb_neq _ _) F) in R0.
    + (* strchr found the first needle byte at h + k *)
      assert (KH: k < hl). { destruct (N.eq_dec k hl) as [->|]; [|lia]. destruct HL as [_ HZ0]. rewrite E0 in F. congruence. }
      pose proof AG as (AGh & AGn & A32 & A24 & A8).
      assert (NM0: ∀ i, i < k -> ∀ nl', 0 < nl' -> ¬ matchat mem h n nl' i).
      { intros i I nl' NZ M. apply (proj2 (SCm i I)). apply (matchat_first _ _ _ _ _ NZ M). }
      assert (EH0: mem Ⓑ[h + k] = mem Ⓑ[n]) by (rewrite <- E0; exact F).
      assert (EN0: m' Ⓑ[n] = mem Ⓑ[n]) by (pose proof (AGn 0 ltac:(lia)) as H0; rewrite N.add_0_r in H0; exact H0).
      assert (NFk: ∀ j, j < k + 1 -> mem Ⓑ[h + j] <> 0).
      { intros j J. destruct (N.lt_ge_cases j k) as [H|H]. apply (proj1 (SCm j H)). replace j with k by lia. rewrite EH0. exact N0. }
      clear MF SC HK' ENT XP UT.
      repeat arm8_step.
      all: rewrite ?Q8 in *.
      * (* X0 = 0 is impossible: h > 0 *)
        exfalso. apply N.eqb_eq in BC0. lia.
      * (* needle of length 1: match at k *)
        rewrite (tr_n m' mem n nl 1 AGn) in BC1 by lia. apply N.eqb_eq in BC1.
        pose proof (z_eq_n mem n nl 1 NL ltac:(lia) BC1) as NE. subst nl.
        ss_frame. left. exists k. split. lia. split.
        intros j J. assert (j = 0) by lia. subst j. rewrite !N.add_0_r. exact EH0.
        split. intros i' I'. apply NM0; lia. reflexivity.
      * (* haystack ends at k + 1 *)
        rewrite (tr_n m' mem n nl 1 AGn) in BC1 by lia. apply N.eqb_neq in BC1.
        pose proof (nz_lt mem n nl 1 NL ltac:(lia) BC1) as N2.
        rewrite (tr_h m' mem h hl k 1 AGh) in BC2 by lia. apply N.eqb_eq in BC2.
        pose proof (z_hl mem h hl k 1 HL ltac:(lia) BC2) as HE.
        ss_frame. right. split. reflexivity. intros i I. apply NM0; lia.
      * (* needle of length 2: enter the two-byte loop at k *)
        rewrite (tr_n m' mem n nl 1 AGn) in BC1 by lia. apply N.eqb_neq in BC1.
        pose proof (nz_lt mem n nl 1 NL ltac:(lia) BC1) as N2.
        rewrite (tr_h m' mem h hl k 1 AGh) in BC2 by lia. apply N.eqb_neq in BC2.
        pose proof (nz_lt_h mem h hl k 1 HL ltac:(lia) BC2) as H2.
        rewrite (tr_n m' mem n nl 2 AGn) in BC3 by lia. apply N.eqb_eq in BC3.
        pose proof (z_eq_n mem n nl 2 NL ltac:(lia) BC3) as NE. subst nl.
        exists k. split. reflexivity. split.
        { split. lia. split. intros j J. apply NFk. lia. split. intros i' I'. apply NM0; lia. exact AG. }
        split. rewrite N.mod_small by lia. lia.
        split. rewrite win2_mem, E0. rewrite (byte_idx m' (1 + (h + k)) (h + (k + 1))) by lia. rewrite AGh by lia.
          rewrite (byte_idx mem (h + (k + 1)) (h + k + 1)) by lia. reflexivity.
        split. rewrite win2_mem, EN0, (tr_n m' mem n 2 1 AGn) by lia. reflexivity.
        split. reflexivity. assumption.
      * (* haystack ends at k + 2 *)
        rewrite (tr_n m' mem n nl 1 AGn) in BC1 by lia. apply N.eqb_neq in BC1.
        pose proof (nz_lt mem n nl 1 NL ltac:(lia) BC1) as N2.
        rewrite (tr_h m' mem h hl k 1 AGh) in BC2 by lia. apply N.eqb_neq in BC2.
        pose proof (nz_lt_h mem h hl k 1 HL ltac:(lia) BC2) as H2.
        rewrite (tr_n m' mem n nl 2 AGn) in BC3 by lia. apply N.eqb_neq in BC3.
        pose proof (nz_lt mem n nl 2 NL ltac:(lia) BC3) as N3.
        rewrite (tr_h m' mem h hl k 2 AGh) in BC4 by lia. apply N.eqb_eq in BC4.
        pose proof (z_hl mem h hl k 2 HL ltac:(lia) BC4) as HE.
        ss_frame. right. split. reflexivity. intros i I. apply NM0; lia.
      * (* needle of length 3 *)
        rewrite (tr_n m' mem n nl 1 AGn) in BC1 by lia. apply N.eqb_neq in BC1.
        pose proof (nz_lt mem n nl 1 NL ltac:(lia) BC1) as N2.
        rewrite (tr_h m' mem h hl k 1 AGh) in BC2 by lia. apply N.eqb_neq in BC2.
        pose proof (nz_lt_h mem h hl k 1 HL ltac:(lia) BC2) as H2.
        rewrite (tr_n m' mem n nl 2 AGn) in BC3 by lia. apply N.eqb_neq in BC3.
        pose proof (nz_lt mem n nl 2 NL ltac:(lia) BC3) as N3.
        rewrite (tr_h m' mem h hl k 2 AGh) in BC4 by lia. apply N.eqb_neq in BC4.
        pose proof (nz_lt_h mem h hl k 2 HL ltac:(lia) BC4) as H3.
        rewrite (tr_n m' mem n nl 3 AGn) in BC5 by lia. apply N.eqb_eq in BC5.
        pose proof (z_eq_n mem n nl 3 NL ltac:(lia) BC5) as NE. subst nl.
        exists k. split. reflexivity. split.
        { split. lia. split. intros j J. destruct (N.lt_ge_cases j (k + 1)). apply NFk; assumption.
          replace j with (k + 1) by lia. rewrite (byte_idx mem (h + (k + 1)) (1 + h + k)) by lia. exact BC2.
          split. intros i' I'. apply NM0; lia. exact AG. }
        split. rewrite N.mod_small by lia. lia.
        split. try rewrite <- (N.add_assoc 1 h k), <- (N.add_assoc 2 h k).
          rewrite win3_mem, E0. rewrite (byte_idx m' (1 + (h + k)) (h + (k + 1))) by lia. rewrite AGh by lia.
          rewrite (byte_idx m' (2 + (h + k)) (h + (k + 2))) by lia. rewrite AGh by lia.
          rewrite (byte_idx mem (h + (k + 1)) (h + k + 1)) by lia. rewrite (byte_idx mem (h + (k + 2)) (h + k + 2)) by lia. reflexivity.
        split. rewrite win3_mem, EN0, (tr_n m' mem n 3 1 AGn), (tr_n m' mem n 3 2 AGn) by lia. reflexivity.
        split. reflexivity. assumption.
      * (* haystack ends at k + 3 *)
        rewrite (tr_n m' mem n nl 1 AGn) in BC1 by lia. apply N.eqb_neq in BC1.
        pose proof (nz_lt mem n nl 1 NL ltac:(lia) BC1) as N2.
        rewrite (tr_h m' mem h hl k 1 AGh) in BC2 by lia. apply N.eqb_neq in BC2.
        pose proof (nz_lt_h mem h hl k 1 HL ltac:(lia) BC2) as H2.
        rewrite (tr_n m' mem n nl 2 AGn) in BC3 by lia. apply N.eqb_neq in BC3.
        pose proof (nz_lt mem n nl 2 NL ltac:(lia) BC3) as N3.
        rewrite (tr_h m' mem h hl k 2 AGh) in BC4 by lia. apply N.eqb_neq in BC4.
        pose proof (nz_lt_h mem h hl k 2 HL ltac:(lia) BC4) as H3.
        rewrite (tr_n m' mem n nl 3 AGn) in BC5 by lia. apply N.eqb_neq in BC5.
        pose proof (nz_lt mem n nl 3 NL ltac:(lia) BC5) as N4.
        rewrite (tr_h m' mem h hl k 3 AGh) in BC6 by lia. apply N.eqb_eq in BC6.
        pose proof (z_hl mem h hl k 3 HL ltac:(lia) BC6) as HE.
        ss_frame. right. split. reflexivity. intros i I. apply NM0; lia.
      * (* needle of length 4 *)
        rewrite (tr_n m' mem n nl 1 AGn) in BC1 by lia. apply N.eqb_neq in BC1.
        pose proof (nz_lt mem n nl 1 NL ltac:(lia) BC1) as N2.
        rewrite (tr_h m' mem h hl k 1 AGh) in BC2 by lia. apply N.eqb_neq in BC2.
        pose proof (nz_lt_h mem h hl k 1 HL ltac:(lia) BC2) as H2.
        rewrite (tr_n m' mem n nl 2 AGn) in BC3 by lia. apply N.eqb_neq in BC3.
        pose proof (nz_lt mem n nl 2 NL ltac:(lia) BC3) as N3.
        rewrite (tr_h m' mem h hl k 2 AGh) in BC4 by lia. apply N.eqb_neq in BC4.
        pose proof (nz_lt_h mem h hl k 2 HL ltac:(lia) BC4) as H3.
        rewrite (tr_n m' mem n nl 3 AGn) in BC5 by lia. apply N.eqb_neq in BC5.
        pose proof (nz_lt mem n nl 3 NL ltac:(lia) BC5) as N4.
        rewrite (tr_h m' mem h hl k 3 AGh) in BC6 by lia. apply N.eqb_neq in BC6.
        pose proof (nz_lt_h mem h hl k 3 HL ltac:(lia) BC6) as H4.
        rewrite (tr_n m' mem n nl 4 AGn) in BC7 by lia. apply N.eqb_eq in BC7.
        pose proof (z_eq_n mem n nl 4 NL ltac:(lia) BC7) as NE. subst nl.
        exists k. split. reflexivity. split.
        { split. lia. split. intros j J. destruct (N.lt_ge_cases j (k + 1)). apply NFk; assumption.
          destruct (N.eq_dec j (k + 1)) as [->|].
          rewrite (byte_idx mem (h + (k + 1)) (1 + h + k)) by lia. exact BC2.
          replace j with (k + 2) by lia. rewrite (byte_idx mem (h + (k + 2)) (2 + h + k)) by lia. exact BC4.
          split. intros i' I'. apply NM0; lia. exact AG. }
        split. rewrite N.mod_small by lia. lia.
        split. rewrite win4_mem, E0. rewrite (byte_idx m' (1 + (h + k)) (h + (k + 1))) by lia. rewrite AGh by lia.
          rewrite (byte_idx m' (2 + (h + k)) (h + (k + 2))) by lia. rewrite AGh by lia.
          rewrite (byte_idx m' (3 + (h + k)) (h + (k + 3))) by lia. rewrite AGh by lia.
          rewrite (byte_idx mem (h + (k + 1)) (h + k + 1)) by lia. rewrite (byte_idx mem (h + (k + 2)) (h + k + 2)) by lia.
          rewrite (byte_idx mem (h + (k + 3)) (h + k + 3)) by lia. reflexivity.
        split. rewrite win4_mem, EN0, (tr_n m' mem n 4 1 AGn), (tr_n m' mem n 4 2 AGn), (tr_n m' mem n 4 3 AGn) by lia. reflexivity.
        split. reflexivity. assumption.
      * (* needle of length >= 5: tail call to twoway_strstr *)
        rewrite (tr_n m' mem n nl 1 AGn) in BC1 by lia. apply N.eqb_neq in BC1.
        pose proof (nz_lt mem n nl 1 NL ltac:(lia) BC1) as N2.
        rewrite (tr_h m' mem h hl k 1 AGh) in BC2 by lia. apply N.eqb_neq in BC2.
        pose proof (nz_lt_h mem h hl k 1 HL ltac:(lia) BC2) as H2.
        rewrite (tr_n m' mem n nl 2 AGn) in BC3 by lia. apply N.eqb_neq in BC3.
        pose proof (nz_lt mem n nl 2 NL ltac:(lia) BC3) as N3.
        rewrite (tr_h m' mem h hl k 2 AGh) in BC4 by lia. apply N.eqb_neq in BC4.
        pose proof (nz_lt_h mem h hl k 2 HL ltac:(lia) BC4) as H3.
        rewrite (tr_n m' mem n nl 3 AGn) in BC5 by lia. apply N.eqb_neq in BC5.
        pose proof (nz_lt mem n nl 3 NL ltac:(lia) BC5) as N4.
        rewrite (tr_h m' mem h hl k 3 AGh) in BC6 by lia. apply N.eqb_neq in BC6.
        pose proof (nz_lt_h mem h hl k 3 HL ltac:(lia) BC6) as H4.
        rewrite (tr_n m' mem n nl 4 AGn) in BC7 by lia. apply N.eqb_neq in BC7.
        pose proof (nz_lt mem n nl 4 NL ltac:(lia) BC7) as N5.
        ss_frame. exists k. split. lia. split. exact EH0. split. intros i I. apply (proj2 (SCm i I)).
        split. intros i I. apply NM0; lia. split; reflexivity.
    + (* not found: the haystack ends at h + k *)
      assert (KE: k = hl). { destruct HK as [HK|HK]; [|contradiction]. rewrite E0 in HK.
        eapply slen_unique. split; [|exact HK]. intros i I. apply SCm. exact I. exact HL. }
      pose proof AG as (AGh & AGn & A32 & A24 & A8).
      clear MF SC HK' ENT XP UT.
      repeat arm8_step.
      all: rewrite ?Q8 in *.
      ss_frame. right. split. reflexivity. intros i I M.
      apply (proj2 (SCm i ltac:(lia))). apply (matchat_first mem h n nl i ltac:(lia) M).
  - eapply ss_loop2_vc; eassumption.
  - eapply ss_loop3_vc; eassumption.
  - eapply ss_loop4_vc; eassumption.
Qed.
