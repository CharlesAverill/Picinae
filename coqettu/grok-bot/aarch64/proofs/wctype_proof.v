(* wctype -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (loop calling strcmp)

   SEMANTICS
   ---------
   musl's src/ctype/wctype.c:
       wctype_t wctype(const char *s) {
           int i; const char *p;
           static const char names[] = "alnum\0" "alpha\0" "blank\0" "cntrl\0" "digit\0" "graph\0"
                                       "lower\0" "print\0" "punct\0" "space\0" "upper\0" "xdigit";
           for (i=1, p=names; *p; i++, p+=6)
               if ( *s == *p && !strcmp(s, p)) return i;
           return 0;
       }
   compiled as a 48-byte frame (stp x29,x30 / stp x19,x20 / str x21), x19 = names
   (0x1730f0), w20 = i, x21 = s; loop head ldrb w0,[x19] / cbz; first-byte filter
   ldrb w1,[x21] / cmp / b.ne; bl strcmp (0x15eca4); return sxtw x0,w20 or 0.
   strcmp is re-proved inside the combined program wty_prog (wctype_defs.v).

   SPECIFICATION (man 3 wctype, Linux man-pages 6.9.1)
   ---------------------------------------------------
     SYNOPSIS
            #include <wctype.h>
            wctype_t wctype(const char *name);
     DESCRIPTION
            The wctype_t type represents a property which a wide character
            may or may not have. ... The wctype() function returns a property,
            given by its name.  The set of valid names depends on the LC_CTYPE
            category of the current locale, but the following names are valid
            in all locales: "alnum", "alpha", "blank", "cntrl", "digit",
            "graph", "lower", "print", "punct", "space", "upper", "xdigit".
     RETURN VALUE
            The wctype() function returns a property descriptor if the name
            is valid.  Otherwise, it returns (wctype_t) 0.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            wctype at 0x1f054 (ELF vaddr); 0x11f054 in Ghidra (image base 0x100000);
            callee strcmp 0x5eca4 / 0x15eca4; names table at 0x730f0 / 0x1730f0 (.rodata).
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes 1-3, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/wctype_armv8.v,
            ../lifted/strcmp_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = name (p), SP = sp, X30 = raddr, X19/X20/X21/X29 = x19/x20/x21/x29,
            memory mem, with 48 <= sp, the table terminator mem[TB+72] = 0
            (TB = 0x1730f0; 12 six-byte slots) and TB+73 <= sp-48 (table below the frame).
   Output:  If execution reaches the RET (0x11f0bc), with F = mem with x29, raddr,
            x19, x20, x21 stored at sp-48, sp-40, sp-32, sp-24, sp-16 (wty_frame):
            there is i such that every slot j < i is skipped (nonzero first byte and
            either first bytes of name and slot differ or strcmp(p, slot) stops on
            differing bytes; wskip), and either slot i starts with 0 and X0 = 0, or
            slot i's first byte equals name's, strcmp(p, slot i) stops on equal (both
            0) bytes and X0 = i+1 (wty_res).  Memory = F, SP = sp, X19/X20/X21/X29/X30
            are read back from F.  When name lies outside the frame, F agrees with mem
            on it, so this is the C behaviour above.  Partial correctness only.
 *)
From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require strcmp_armv8.
From Grok.lifted Require wctype_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokFrame GrokBits.
From Grok.proofs Require Import wctrans_defs wctype_defs.
Import ARM8Notations.
Open Scope N.

Ltac L64 := change (2^64) with 18446744073709551616 in *; unfold TB in *; lia.
Ltac memsimp := repeat first [rewrite getmem_setmem by L64 | rewrite getmem_setmem_below by L64 | rewrite getmem_setmem_above by L64].

Theorem wctype_partial_correctness:
  ∀ prog s sp mem raddr p x19 x20 x21 x29 t xs'
    (P1: prog_subset wctype_armv8.wctype_armv8 prog) (P0: prog_subset strcmp_armv8.strcmp_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x11f054, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr)
    (X0: s R_X0 = p) (X19: s R_X19 = x19) (X20: s R_X20 = x20) (X21: s R_X21 = x21) (X29: s R_X29 = x29)
    (SPL: 48 <= sp) (TBZ: mem Ⓑ[TB + 72] = 0) (SPD: TB + 73 <= sp - 48),
  satisfies_all prog (invs1 sp mem raddr p 0 x19 x20 x21 x29) (exits1 sp mem raddr p 0 x19 x20 x21 x29) (xs'::t).
Proof.
  intros.
  pose proof (reg64_lt _ R_SP MDL eq_refl) as SPW0. rewrite SP in SPW0.
  assert (PP: prog_subset wty_prog prog) by (apply wty_prog_mono; assumption).
  eapply satisfies_all_pmono with (p1:=wty_prog). exact PP.
    intros a s1 t1 EXIT NOCODE. unfold invs1, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X19 X20 X21 X29 START SPL TBZ SPD SPW0. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply wty_prog_welltyped. intro MDL1.
  clear - PRE MDL1 SPL TBZ SPD SPW0. rename t1 into t.
  pose proof (MDL1 R_SP 64 eq_refl) as SP64. simpl in SP64.
  destruct_inv 64 PRE.
  - destruct PRE as (X0 & MEM & SP & X30 & X19 & X20 & X21 & X29).
    repeat arm8_step.
    exists 0. splits; try reflexivity; try (clear; lia); try (intros j J; clear - J; lia).
  - destruct PRE as (i & ILE & X19 & X20 & X21 & SKIP & MEM & SP & X29).
    rewrite SP in SP64.
    assert (SPW: sp < 2^64) by exact SPW0.
    set (F := wty_frame sp mem raddr x19 x20 x21 x29) in *.
    assert (FZ: F Ⓑ[TB + 72] = 0).
    { clear - TBZ SPD SPL SPW. unfold F, wty_frame.
      rewrite !msub_small by L64. memsimp. exact TBZ. }
    do 2 arm8_step.
    + apply N.eqb_eq in BC. repeat arm8_step.
      change (wty_frame sp mem raddr x19 x20 x21 x29) with F.
      split; [|split; [reflexivity|split; [reflexivity|splits; reflexivity]]].
      exists i. split. exact SKIP. left. split. exact BC. reflexivity.
    + apply N.eqb_neq in BC. do 3 arm8_step.
      * apply N.eqb_eq in BC0.
        assert (I12: i < 12).
        { clear - BC FZ ILE. destruct (N.eq_dec i 12) as [->|NE]; [|lia]. exfalso. apply BC. exact FZ. }
        do 3 arm8_step.
        set (s2 := update _ _ _).
        eapply models_after_steps. eassumption. apply wty_prog_welltyped. intro MDL2.
        eapply (perform_call 0). reflexivity.
        intros. eapply strcmp_correct_in_wty; first [ exact (fun _ _ _ H => H) | eassumption ].
        reflexivity.
        intros.
        unfold s2 in PRE. psimpl in PRE.
        assert (MDL': models arm8typctx s').
          eapply preservation_exec_prog; try eassumption. apply wty_prog_welltyped.
        clearbody s2.
        clear - PRE MDL' SPL TBZ SPD SPW SKIP FZ BC BC0 I12 ILE MEM SP X29 X20.
        rename MDL' into MDL3. rename s' into s3.
        destruct_inv 64 PRE.
        destruct PRE as (k & SC & R0 & MEM3 & SP3 & X303 & X193 & X203 & X213 & X293).
        rewrite X20 in X203. rewrite SP in SP3. rewrite X29 in X293.
        assert (BL: msub 32 (F Ⓑ[p+k]) (F Ⓑ[TB + 6*i + k]) < 2^32) by (unfold msub; apply N.mod_upper_bound; discriminate).
        do 2 arm8_step.
        -- apply cbnz32_true in BC1; [|exact BL].
           assert (NEk: F Ⓑ[p+k] ≠ F Ⓑ[TB + 6*i + k]).
           { intro E. apply BC1. apply N.eqb_eq. rewrite msub32_bytes_zero by apply byte_lt8. apply N.eqb_eq. exact E. }
           clear BC1. repeat arm8_step.
           exists (i+1).
           split. clear - I12; lia.
           split. unfold TB. rewrite N.mod_small by (clear - I12; lia). clear - I12; lia.
           split. rewrite N.mod_small by (clear - I12; lia). clear; lia.
           split. first [reflexivity | exact X213].
           split. change (wty_frame sp mem raddr x19 x20 x21 x29) with F.
             intros j J. destruct (N.lt_ge_cases j i) as [JL|JG].
             apply SKIP; exact JL.
             replace j with i by (clear - J JG; lia). split; [exact BC | right; exists k; split; [exact SC | exact NEk]].
           split. first [reflexivity | assumption]. split; first [assumption | (rewrite ?SP3, ?X293; assumption) | reflexivity].
        -- apply cbnz32_false in BC1; [|exact BL].
           repeat arm8_step.
           assert (SC1: scast 32 64 ((i + 1 >> 0) mod 2^32) = i + 1).
           { clear - I12. rewrite N.shiftr_0_r, N.mod_small by lia. apply scast_small32. lia. }
           rewrite SC1. clear SC1.
           change (wty_frame sp mem raddr x19 x20 x21 x29) with F.
           split; [|split; [reflexivity|split; [reflexivity|splits; reflexivity]]].
           exists i. split. exact SKIP. right. split. exact BC. split. exact BC0.
           split; [|reflexivity]. exists k. split. exact SC.
           pose proof (msub32_bytes_zero (F Ⓑ[p+k]) (F Ⓑ[TB + 6*i + k]) (byte_lt8 _ _) (byte_lt8 _ _)) as Z.
           rewrite BC1 in Z. symmetry in Z. apply N.eqb_eq in Z. exact Z.
      * apply N.eqb_neq in BC0. repeat arm8_step.
        assert (I12: i < 12).
        { clear - BC FZ ILE. destruct (N.eq_dec i 12) as [->|NE]; [|lia]. exfalso. apply BC. exact FZ. }
        exists (i+1).
        split. clear - I12; lia.
        split. unfold TB. rewrite N.mod_small by (clear - I12; lia). clear - I12; lia.
        split. rewrite N.mod_small by (clear - I12; lia). clear; lia.
        split. reflexivity.
        split. change (wty_frame sp mem raddr x19 x20 x21 x29) with F.
          intros j J. destruct (N.lt_ge_cases j i) as [JL|JG].
          apply SKIP; exact JL.
          replace j with i by (clear - J JG; lia). split; [exact BC | left; exact BC0].
        split. reflexivity. split; assumption.
Qed.
