(* wctrans -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls strcmp twice)

   SEMANTICS
   ---------
   musl's src/ctype/wctrans.c:
       wctrans_t wctrans(const char *class) {
           if (!strcmp(class, "toupper")) return (wctrans_t)1;
           if (!strcmp(class, "tolower")) return (wctrans_t)2;
           return 0;
       }
   compiled as a 32-byte frame (stp x29,x30 / str x19), bl strcmp (0x15eca4)
   with x1 = "toupper" (0x19f8d0), cbnz w0; on a mismatch a second bl strcmp
   with x1 = "tolower" (0x19f8d8), cmp w0,#0 / cset / lsl #1.  strcmp is
   re-proved inside the combined program wct_prog (wctrans_defs.v).

   SPECIFICATION (man 3 wctrans, Linux man-pages 6.9.1)
   ----------------------------------------------------
     SYNOPSIS
            #include <wctype.h>
            wctrans_t wctrans(const char *name);
     DESCRIPTION
            The wctrans_t type represents a mapping which can map a wide
            character to another wide character.  The wctrans() function
            returns a mapping, given by its name.  The set of valid names
            depends on the LC_CTYPE category of the current locale, but the
            following names are valid in all locales: "tolower" and "toupper".
     RETURN VALUE
            The wctrans() function returns a mapping descriptor if the name
            is valid.  Otherwise, it returns (wctrans_t) 0.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            wctrans at 0x1f4a4 (ELF vaddr); 0x11f4a4 in Ghidra (image base 0x100000);
            callee strcmp 0x5eca4 / 0x15eca4; string literals at 0x9f8d0 / 0x19f8d0
            ("toupper") and 0x9f8d8 / 0x19f8d8 ("tolower") in .rodata.
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes 1-3, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/wctrans_armv8.v,
            ../lifted/strcmp_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = name (p), SP = sp with 32 <= sp, X30 = raddr, X19 = x19,
            X29 = x29; memory mem.
   Output:  If execution reaches the RET (0x11f4d0), with F = mem with x29,
            raddr, x19 stored at sp-32, sp-24, sp-16 (wct_frame): there is k1
            at which strcmp(p, 0x19f8d0) stops on F (scmp: bytes equal and
            nonzero below k1, and at k1 they differ or are both 0) and either
            the bytes at k1 are equal (strings equal) and X0 = 1, or they
            differ and there is k2 at which strcmp(p, 0x19f8d8) stops with
            X0 = 2 if the bytes at k2 are equal and X0 = 0 otherwise
            (wct_res).  Memory = F, SP = sp, X19/X29/X30 are read back from
            sp-16/sp-32/sp-24 of F.  When the strings lie outside the frame, F
            agrees with mem on them, so this is the C behaviour above.
            Partial correctness only.
 *)
From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require strcmp_armv8.
From Grok.lifted Require wctrans_armv8.
From Grok.lib Require Import GrokCommon GrokStep.
From Grok.proofs Require Import wctrans_defs.
Import ARM8Notations.
Open Scope N.

Theorem wctrans_partial_correctness:
  ∀ prog s sp mem raddr p x19 x29 t xs'
    (P1: prog_subset wctrans_armv8.wctrans_armv8 prog) (P0: prog_subset strcmp_armv8.strcmp_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x11f4a4, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr)
    (X0: s R_X0 = p) (X19: s R_X19 = x19) (X29: s R_X29 = x29) (SPL: 32 <= sp),
  satisfies_all prog (invs1 sp mem raddr p 0 x19 x29) (exits1 sp mem raddr p 0 x19 x29) (xs'::t).
Proof.
  intros.
  assert (PP: prog_subset wct_prog prog) by (apply wct_prog_mono; assumption).
  eapply satisfies_all_pmono with (p1:=wct_prog). exact PP.
    intros a s1 t1 EXIT NOCODE. unfold invs1, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X19 X29 START SPL. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply wct_prog_welltyped. intro MDL1.
  clear - PRE MDL1 SPL. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as (X0 & MEM & SP & X30 & X19 & X29).
  pose proof (MDL1 R_SP 64 eq_refl) as SP64. rewrite SP in SP64. simpl in SP64.
  pose proof (MDL1 R_X0 64 eq_refl) as P64. rewrite X0 in P64. simpl in P64.
  do 7 arm8_step.
  set (s2 := update _ _ _).
  eapply models_after_steps. eassumption. apply wct_prog_welltyped. intro MDL2.
  eapply (perform_call 0). reflexivity.
  intros. eapply strcmp_correct_in_wct; first [ exact (fun _ _ _ H => H) | eassumption ].
  reflexivity.
  intros.
  unfold s2 in PRE. psimpl in PRE.
  assert (MDL': models arm8typctx s').
    eapply preservation_exec_prog; try eassumption. apply wct_prog_welltyped.
  clearbody s2.
  clear - PRE MDL' SP64 P64 SPL.
  rename MDL' into MDL. rename s' into s0.
  destruct_inv 64 PRE.
  destruct PRE as (k1 & SC1 & R0 & MEM & SP & X30 & X19 & X29).
  set (F := mem [Ⓠ sp ⊖ 32 := x29 ] [Ⓠ sp ⊖ 24 := raddr ] [Ⓠ sp ⊖ 16 := x19 ]) in *.
  assert (BL1: msub 32 (F Ⓑ[p+k1]) (F Ⓑ[1702096+k1]) < 2^32) by (unfold msub; apply N.mod_upper_bound; discriminate).
  do 2 arm8_step.
  - (* first strcmp nonzero: second call *)
    apply cbnz32_true in BC; [|exact BL1].
    assert (NE1: F Ⓑ[p+k1] ≠ F Ⓑ[1702096+k1]).
    { intro E. apply BC. apply N.eqb_eq. rewrite msub32_bytes_zero by apply byte_lt8. apply N.eqb_eq. exact E. }
    clear BC.
    do 4 arm8_step.
    set (s3 := update _ _ _).
    eapply models_after_steps. eassumption. apply wct_prog_welltyped. intro MDL3.
    eapply (perform_call 0). reflexivity.
    intros. eapply strcmp_correct_in_wct; first [ exact (fun _ _ _ H => H) | eassumption ].
    reflexivity.
    intros.
    unfold s3 in PRE. psimpl in PRE.
    assert (MDL': models arm8typctx s').
      eapply preservation_exec_prog; try eassumption. apply wct_prog_welltyped.
    clearbody s3.
    clear - PRE MDL' SP64 P64 SC1 NE1 MEM SP SPL.
    rename MDL' into MDL4. rename s' into s4.
    destruct_inv 64 PRE.
    destruct PRE as (k2 & SC2 & R0' & MEM' & SP' & X30' & X19' & X29').
    assert (BL2: msub 32 (F Ⓑ[p+k2]) (F Ⓑ[1702096+8+k2]) < 2^32) by (unfold msub; apply N.mod_upper_bound; discriminate).
    repeat arm8_step.
    assert (SPW: sp < 2^64) by exact SP64.
    rewrite MEM, SP in *. change (wct_frame sp mem raddr x19 x29) with F.
    assert (E32: sp ⊖ 32 = sp - 32) by (apply msub_small; lia).
    assert (E16: sp ⊖ 16 = sp - 16) by (apply msub_small; lia).
    assert (E24: sp ⊖ 24 = sp - 24) by (apply msub_small; lia).
    rewrite E32, E16, E24.
    replace (16 + (sp - 32)) with (sp - 16) by lia.
    replace (8 + (sp - 32)) with (sp - 24) by lia.
    split; [|split; [reflexivity|split; [|split; [reflexivity|split; reflexivity]]]].
    + unfold wct_res, T_TOUPPER, T_TOLOWER. exists k1. split. exact SC1.
      right. split. exact NE1. exists k2. split. exact SC2. reflexivity.
    + replace (32 + (sp - 32)) with sp by lia. apply N.mod_small; assumption.
  - (* first strcmp zero: result 1 *)
    apply cbnz32_false in BC; [|exact BL1].
    repeat arm8_step.
    assert (SPW: sp < 2^64) by exact SP64.
    change (wct_frame sp mem raddr x19 x29) with F.
    split; [|split; [reflexivity|split; [apply N.mod_small; assumption|split; [reflexivity|split; reflexivity]]]].
    unfold wct_res, T_TOUPPER, T_TOLOWER. exists k1. split. exact SC1.
    left. split; [|reflexivity].
    pose proof (msub32_bytes_zero (F Ⓑ[p+k1]) (F Ⓑ[1702096+k1]) (byte_lt8 _ _) (byte_lt8 _ _)) as Z.
    rewrite BC in Z. symmetry in Z. apply N.eqb_eq in Z. exact Z.
Qed.
