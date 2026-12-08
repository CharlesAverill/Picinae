(* strcasestr -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C
   (calls strlen and strncasecmp; strncasecmp calls tolower)

   SEMANTICS
   ---------
   musl's src/string/strcasestr.c:
       char *strcasestr(const char *h, const char *n) {
           size_t l = strlen(n);
           for (; *h; h++) if (!strncasecmp(h, n, l)) return (char * )h;
           return 0;
       }
   The binary keeps h in X19, n in X20 and l in X21 (X21 is saved only when
   l != 0; l = 0 returns h at once).  It pushes a 48-byte frame (X29, X30,
   X19, X20 at sp-48..sp-24; X21 at sp-16), calls strlen (0x15efa8) once and
   strncasecmp (0x15f004) once per haystack position.  strlen's whole proof
   is reused via lib/GrokCall.v + lib/GrokKeep.v (X19..X23, X29 kept);
   strncasecmp's whole proof (itself composed with tolower) is reused per
   call via lib/GrokCall.v (it saves/restores X19..X23, X29, X30).

   SPECIFICATION (man 3 strcasestr, Linux man-pages)
   -------------------------------------------------
     char *strcasestr(const char *haystack, const char *needle);
     The strcasestr() function is like strstr(3), but ignores the case of
     both arguments.  It returns a pointer to the beginning of the located
     substring, or NULL if the substring is not found.  If needle is the
     empty string, the return value is always haystack itself.
   Here the per-position comparison is musl's: position j matches iff
   strncasecmp(h+j, n, l) == 0, with strncasecmp's result described by
   ncres (strcasestr_defs.v; tolower_spec is the C-locale tolower).

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            strcasestr at 0x5eb24 (ELF vaddr); 0x15eb24 in Ghidra (image base
            0x100000); callees strlen 0x15efa8, strncasecmp 0x15f004 (tolower
            0x11f2d0).
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/strcasestr_armv8.v,
            strncasecmp_armv8.v, tolower_armv8.v, strlen_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = haystack = h, X1 = needle = nd, X30 = raddr, SP = sp,
            X19..X23, X29 = x19..x23, x29; mem = memory on entry.
            Preconditions: 112 <= sp (frame plus strncasecmp's frame);
            nilfree mem h Lh, mem[h+Lh] = 0, h + Lh < sp - 112;
            nilfree mem nd Ln, mem[nd+Ln] = 0, nd + Ln < sp - 112
            (both strings with terminators lie below the stack frames).
   Output:  at the ret (0x15eb88): SP = sp, X30 = raddr, X29 = x29,
            X19..X23 = x19..x23, and (cs_post) either
            - Ln = 0 and X0 = h; or
            - Ln > 0 and there is i' <= Lh such that every j < i' does not
              match (nomatch), and either i' < Lh, position i' matches
              (ismatch) and X0 = h + i', or i' = Lh and X0 = 0 (NULL).
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strlen_armv8 strncasecmp_armv8 tolower_armv8.
From Grok.lifted Require strcasestr_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall GrokKeep GrokDisj.
From Grok.proofs Require strlen_proof.
From Grok.proofs Require Import tolower_proof strcasecmp_proof strncasecmp_proof.
From Grok.proofs Require Import strcasestr_defs strcasestr_callees strcasestr_xfer strcasestr_vc_pre strcasestr_lib strcasestr_lib2.
Import ARM8Notations.
Open Scope N.

Theorem strcasestr_partial_correctness:
  ∀ prog s sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln t xs'
    (P2: prog_subset strcasestr_armv8.strcasestr_armv8 prog)
    (P1: prog_subset strncasecmp_armv8.strncasecmp_armv8 prog) (PT: prog_subset tolower_armv8.tolower_armv8 prog)
    (P0: prog_subset strlen_armv8.strlen_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x15eb24, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr) (X0: s R_X0 = h) (X1: s R_X1 = nd)
    (X19: s R_X19 = x19) (X20: s R_X20 = x20) (X21: s R_X21 = x21) (X22: s R_X22 = x22) (X23: s R_X23 = x23)
    (X29: s R_X29 = x29)
    (S112: 112 <= sp) (NFH: nilfree mem h Lh) (ZH: mem Ⓑ[h + Lh] = 0) (BH: h + Lh < sp - 112)
    (NFN: nilfree mem nd Ln) (ZN: mem Ⓑ[nd + Ln] = 0) (BN: nd + Ln < sp - 112),
  satisfies_all prog (invs2 sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln 0 0)
                     (exits2 sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln 0 0) (xs'::t).
Proof.
  intros.
  pose proof (MDL R_SP 64 eq_refl) as SB. rewrite SP in SB. simpl in SB.
  eapply satisfies_all_pmono with (p1:=cs_prog).
    apply cs_prog_mono; assumption.
    intros a s1 t1 EXIT NOCODE. unfold invs2, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X1 X19 X20 X21 X22 X23 X29 S112 NFH ZH BH NFN ZN BN SB START.
    rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply cs_prog_welltyped. intro MDL1.
  clear - PRE MDL1 S112 NFH ZH BH NFN ZN BN SB. rename t1 into t.
  destruct_inv 64 PRE.
  2: shelve.
  (* entry *)
  destruct PRE as (X0 & X1 & MEM & SP & X30 & X19 & X20 & X21 & X22 & X23 & X29).
  do 7 arm8_step.
  set (s2 := update _ _ _).
  eapply models_after_steps. eassumption. apply cs_prog_welltyped. intro MDL2.
  eapply (perform_call 0 2 eq_refl _ (invs sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln 0 0)).
  intros. eapply (strlen_correct_in_cs sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln 0 0);
    [eassumption | eassumption | reflexivity | reflexivity | reflexivity | reflexivity | ].
    unfold cs_KS, keepl_st, fold_right, fst, snd. split. reflexivity. split. reflexivity.
    split. exact X21. split. exact X22. split. exact X23. split. reflexivity. exact I.
  reflexivity.
  intros a' s' t2 ENT XP UT PRE.
  apply cs_slpre in PRE.
  destruct PRE as (-> & (k & KL & R0 & NFk & Zk & MEM' & SP' & X30') & K19 & K20 & K21 & K22 & K23 & K29).
  pose proof (MDL1 R_X29 64 eq_refl) as W29. pose proof (MDL1 R_X30 64 eq_refl) as W30.
  pose proof (MDL1 R_X19 64 eq_refl) as W19. pose proof (MDL1 R_X20 64 eq_refl) as W20.
  pose proof (MDL1 R_X21 64 eq_refl) as W21.
  rewrite X29 in W29; rewrite X30 in W30; rewrite X19 in W19; rewrite X20 in W20; rewrite X21 in W21;
  simpl in W19, W20, W21, W29, W30.
  assert (MB: ∀ a, a < sp - 112 -> cs_M0 sp mem raddr x19 x20 x29 Ⓑ[a] = mem Ⓑ[a])
    by (intros a A; eapply M0_byte; eassumption).
  assert (NFN0: nilfree (cs_M0 sp mem raddr x19 x20 x29) nd Ln).
    intros j J. rewrite MB by (clear - J BN; lia). apply NFN; exact J.
  assert (ZN0: cs_M0 sp mem raddr x19 x20 x29 Ⓑ[nd + Ln] = 0).
    rewrite MB by (clear - BN; lia). exact ZN.
  assert (KE: k = Ln) by (eapply strlen_proof.strlen_post_unique; eassumption). subst k.
  arm8_step.
  repeat arm8_step.
  (* Ln = 0 *)
  apply N.eqb_eq in BC.
  assert (QQ: cs_M0 sp mem raddr x19 x20 x29 Ⓠ[sp ⊖ 48] = x29 /\ cs_M0 sp mem raddr x19 x20 x29 Ⓠ[sp ⊖ 40] = raddr /\
    cs_M0 sp mem raddr x19 x20 x29 Ⓠ[sp ⊖ 32] = x19 /\ cs_M0 sp mem raddr x19 x20 x29 Ⓠ[sp ⊖ 24] = x20)
    by (eapply M0_q; eassumption).
  destruct QQ as (Q1 & Q2 & Q3 & Q4).
  split. reflexivity. split. exact Q2. split. exact Q1. split. exact Q3. split. exact Q4.
  split. exact K21. split. exact K22. split. exact K23. left. split. exact BC. reflexivity.
  (* Ln <> 0: loop entry *)
  apply N.eqb_neq in BC.
  exists 0. split. apply N.le_0_l. split. intros j J. destruct j; discriminate J.
  split. destruct Ln; [contradiction BC; reflexivity | reflexivity].
  split. rewrite N.add_0_r. exact K19. split. exact K20. split. reflexivity.
  split. exact K22. split. exact K23.
  split. eapply ag_M1; eassumption. split. reflexivity. exact K29.
  Unshelve.
  (* loop head 0x15eb4c *)
  destruct PRE as (i & IL & NM & L0 & R19 & R20 & R21 & R22 & R23 & AG & RSP & R29).
  do 5 arm8_step.
  (* byte = 0: not found *)
  repeat arm8_step.
  apply N.eqb_eq in BC. destruct AG as (T & P & Q1 & Q2 & Q3 & Q4 & Q5).
  assert (IE: i = Lh).
    destruct (N.lt_ge_cases i Lh) as [H|H]; [exfalso; apply (NFH i H); rewrite <- (T i IL); exact BC | clear - IL H; lia].
  split. apply N.mod_small; exact SB.
  split. exact Q2. split. exact Q1. split. exact Q3. split. exact Q4. split. exact Q5.
  split. exact R22. split. exact R23. right. split. exact L0.
  exists i. split. exact IL. split. exact NM. right. split. exact IE. reflexivity.
  (* byte <> 0: call strncasecmp *)
  apply N.eqb_neq in BC.
  assert (IL': i < Lh).
    destruct (N.lt_ge_cases i Lh) as [H|H]; [exact H|]. exfalso. apply BC.
    destruct AG as (T & _). replace (h + i) with (h + Lh) by (clear - H IL; lia). rewrite (T Lh (N.le_refl _)). exact ZH.
  arm8_step.
  set (s2 := update _ _ _).
  eapply models_after_steps. eassumption. apply cs_prog_welltyped. intro MDL2.
  eapply (perform_call 1 2 eq_refl _ (invs sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln (s1 V_MEM64) i)).
  intros. eapply (ncase_correct_in_cs sp mem raddr x19 x20 x21 x22 x23 x29 h nd Lh Ln (s1 V_MEM64) i (Lh - i)).
    eapply ag_pre; eassumption.
    exact ENTRY. exact MDL2.
    all: first [reflexivity | assumption | idtac].
  intros a' s' t2 ENT XP UT PRE.
  apply cs_ncpre in PRE.
  destruct PRE as [(-> & PO) | (-> & PO)].
  2: (exfalso; destruct PO as (N0 & _); rewrite N0 in L0; exact (N.lt_irrefl 0 L0)).
  destruct PO as (k & KL & CE & NS & R0 & MEM' & SP' & K19 & K20 & K21 & K22 & K23 & K29 & K30).
  assert (NC: ncres (s1 V_MEM64) (h + i) nd Ln
     (msub 32 (tolower_spec (s1 V_MEM64 Ⓑ[h + i + k])) (tolower_spec (s1 V_MEM64 Ⓑ[nd + k])))).
    exists k. split. exact KL. split. exact CE. split. exact NS. reflexivity.
  assert (NC': ncres mem (h + i) nd Ln
     (msub 32 (tolower_spec (s1 V_MEM64 Ⓑ[h + i + k])) (tolower_spec (s1 V_MEM64 Ⓑ[nd + k])))).
    eapply ncres_ag; [exact AG | exact IL | exact ZH | exact ZN | exact NC].
  assert (AG': cs_ag sp mem raddr x19 x20 x21 x29 h nd Lh Ln
                 (ncase_frame (sp ⊖ 48) (s1 V_MEM64) 1436516 (h + i) nd Ln x22 x23 (sp ⊖ 48))).
    eapply ag_ncase; eassumption.
  clear NC.
  arm8_step. arm8_step.
  all: rewrite !TL32 in BC0.
  (* match *)
  apply N.eqb_eq in BC0.
  rewrite (proj2 (msub32_0 _ _ (tolower_lt32 _) (tolower_lt32 _)) BC0) in NC'.
  repeat arm8_step.
  pose proof AG' as AG''. destruct AG'' as (_ & _ & Q1 & Q2 & Q3 & Q4 & Q5).
  split. apply N.mod_small; exact SB.
  split. exact Q2. split. exact Q1. split. exact Q3. split. exact Q4. split. exact Q5.
  split. exact K22. split. exact K23. right. split. exact L0.
  exists i. split. exact IL. split. exact NM. left. split. exact IL'. split. exact NC'.
  first [reflexivity | exact K19].
  (* no match: next position *)
  apply N.eqb_neq in BC0.
  repeat arm8_step.
  assert (HB: h + Lh < 2^64).
    eapply N.lt_trans; [exact BH|]. eapply N.le_lt_trans; [apply N.le_sub_l | exact SB].
  exists (i + 1).
  split. clear - IL'; lia.
  split. intros j J. destruct (N.lt_ge_cases j i) as [H|H]. apply NM; exact H.
    replace j with i by (clear - J H; lia). eexists. split. exact NC'.
    intro E. apply BC0. apply (msub32_0 _ _ (tolower_lt32 _) (tolower_lt32 _)) in E. exact E.
  split. exact L0.
  split. rewrite N.mod_small; [clear; lia | change (2^64) with 18446744073709551616 in *; clear - HB IL'; lia].
  split. exact K20. split. exact K21. split. exact K22. split. exact K23.
  split. rewrite MEM'. exact AG'. split. exact SP'. exact K29.
Qed.
