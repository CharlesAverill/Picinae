(* wcpncpy -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C
   (calls wcsncpy and wcsnlen)

   SEMANTICS
   ---------
   musl's src/string/wcpncpy.c:
       wchar_t *wcpncpy(wchar_t *restrict d, const wchar_t *restrict s, size_t n)
       {
           return wcsncpy(d, s, n) + wcsnlen(s, n);
       }
   compiled as a 48-byte frame (stp x29,x30,[sp,#-48]! / stp x19,x20,[sp,#16] /
   str x21,[sp,#32]), x20 = s, x21 = n, bl wcsncpy (0x15fd70), x19 = result,
   x0 = s, x1 = n, bl wcsnlen (0x15fdb4), x0 = x19 + (x0 << 2), restore, ret.
   The wcsncpy proof (proofs/wcsncpy_proof.v, which itself contains wmemset)
   and the wcsnlen proof (proofs/wcsnlen_proof.v, which contains wmemchr) are
   reused whole (wcpncpy_callees.v, via GrokCall2 / GrokExits / GrokKeep), not
   re-proved.

   SPECIFICATION (man 3 wcpncpy, Linux man-pages 6.9.1)
   ----------------------------------------------------
     SYNOPSIS
            wchar_t *wcpncpy(wchar_t dest[restrict .n],
                             const wchar_t src[restrict .n], size_t n);
     DESCRIPTION
            The wcpncpy() function is the wide-character equivalent of the
            stpncpy(3) function.  It copies the wide-character string pointed
            to by src, including the terminating null wide character (L'\0'),
            to the array pointed to by dest.  Exactly n wide characters are
            written at dest.  If the length wcslen(src) is smaller than n, the
            remaining wide characters in the array pointed to by dest are
            filled with L'\0' characters.  If the length wcslen(src) is greater
            than or equal to n, the string pointed to by dest will not be
            L'\0' terminated.
     RETURN VALUE (verbatim, man-pages wcpncpy.3 on debixb)
            wcpncpy() returns a pointer to the last wide character written, that is,
            dest+n-1.
     Note: that sentence does not match musl.  musl implements the stpncpy
            convention: the result is dest + wcsnlen(src, n), i.e.
            dest + min(wcslen(src), n), a pointer past the copied wide
            characters; this is what the binary does and what is proved here.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            wcpncpy at 0x5fa34 (ELF vaddr); 0x15fa34 in Ghidra (image base
            0x100000); callees wcsncpy 0x5fd70 (-> wmemset 0x60294) and
            wcsnlen 0x5fdb4 (-> wmemchr 0x601d0) (+0x100000 in Ghidra)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck, project aarch64/ghidra2; see
            ../lifted/wcpncpy_armv8.v, wcsncpy_armv8.v, wmemset_armv8.v,
            wcsnlen_armv8.v, wmemchr_armv8.v (combined as wp_prog).
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = dest (d), X1 = src (q), X2 = n, SP = sp, X29 = x29,
            X19 = x19, X20 = x20, X21 = x21, X30 = return address raddr;
            memory mem.
   PRECONDITION (wp_pre sp mem d q n K):
            - K <= n; words q..q+4(K-1) are nonzero; K = n or the word at
              q+4K is zero (K = min(wcslen(src), n));
            - 0 < q; 80 <= sp < 2^64; d+4n <= sp-80 and q+4K+4 <= sp-80
              (both below wcpncpy's and wcsncpy's frames);
            - q+4K+4 <= d or d+4n <= q (src and dest do not overlap).
   Output:  If execution reaches the RET (0x15fa70): X0 = d + 4K, SP = sp,
            X30 = raddr, X19 = x19, X20 = x20, X21 = x21, X29 = x29, and
            memory = wp_W2 (wcpncpy_defs.v): mem with the saved frame
            (x29, raddr, x19, x20, x21 at sp-48 .. sp-16), then wcsncpy's
            frame, then the K words q[0..K-1] copied to d[0..K-1] and
            n-K zero words at d+4K .. d+4n-4, then wcsnlen's frame
            (all frame stores lie at or above sp-80, above d and q).
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require wcpncpy_armv8.
From Grok.lifted Require wcsncpy_armv8 wmemset_armv8 wcsnlen_armv8 wmemchr_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokKeep GrokFrame.
From Grok.proofs Require wcslen_proof wcscpy_proof wmemset_proof wcsncpy_proof wcsnlen_proof.
From Grok.proofs Require Import wcpncpy_defs wcpncpy_callees wcpncpy_lib.
Import ARM8Notations.
Open Scope N.

Theorem wcpncpy_partial_correctness:
  ∀ prog s sp mem raddr d q n x19 x20 x21 x29 K t xs'
    (PRE0: wp_pre sp mem d q n K)
    (P4: prog_subset wcpncpy_armv8.wcpncpy_armv8 prog) (P3: prog_subset wcsncpy_armv8.wcsncpy_armv8 prog)
    (P2: prog_subset wmemset_armv8.wmemset_armv8 prog) (P1: prog_subset wcsnlen_armv8.wcsnlen_armv8 prog)
    (P0: prog_subset wmemchr_armv8.wmemchr_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x15fa34, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr)
    (X0: s R_X0 = d) (X1: s R_X1 = q) (X2: s R_X2 = n)
    (X19: s R_X19 = x19) (X20: s R_X20 = x20) (X21: s R_X21 = x21) (X29: s R_X29 = x29),
  satisfies_all prog (wp_invs4 sp mem raddr d q n x19 x20 x21 x29 K)
                     (wp_exits4 sp mem raddr d q n x19 x20 x21 x29 K) (xs'::t).
Proof.
  intros.
  assert (PP: prog_subset wp_prog prog) by (apply wp_prog_mono; assumption).
  eapply satisfies_all_pmono with (p1:=wp_prog). exact PP.
    intros a s1 t1 EXIT NOCODE. unfold wp_invs4, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X1 X2 X19 X20 X21 X29 START PRE0. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply wp_prog_welltyped. intro MDL1.
  clear - PRE MDL1 PRE0. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as (X0 & X1 & X2 & MEM & SP & X30 & X19 & X20 & X21 & X29).
  pose proof (MDL1 R_SP 64 eq_refl) as SP64. rewrite SP in SP64. simpl in SP64.
  pose proof (MDL1 R_X29 64 eq_refl) as W29. rewrite X29 in W29. simpl in W29.
  pose proof (MDL1 R_X30 64 eq_refl) as W30. rewrite X30 in W30. simpl in W30.
  pose proof (MDL1 R_X19 64 eq_refl) as W19. rewrite X19 in W19. simpl in W19.
  pose proof (MDL1 R_X20 64 eq_refl) as W20. rewrite X20 in W20. simpl in W20.
  pose proof (MDL1 R_X21 64 eq_refl) as W21. rewrite X21 in W21. simpl in W21.
  pose proof (wp_ncpy_pre sp mem raddr d q n x19 x20 x21 x29 K PRE0) as NPRE.
  do 7 arm8_step.
  set (s2 := update _ _ _).
  eapply models_after_steps. eassumption. apply wp_prog_welltyped. intro MDL2.
  eapply (perform_call 1). reflexivity.
  intros. eapply (wcsncpy_correct_in_wcpncpy sp mem raddr d q n x19 x20 x21 x29 K);
    [exact NPRE | eassumption | eassumption | ..]; first [reflexivity | (unfold s2; simpl; first [eassumption | reflexivity])].
  reflexivity.
  intros.
  unfold s2 in PRE. psimpl in PRE.
  assert (MDL': models arm8typctx s').
    eapply preservation_exec_prog; try eassumption. apply wp_prog_welltyped.
  clearbody s2.
  clear - PRE MDL' SP64 W29 W30 W19 W20 W21 PRE0.
  rename MDL' into MDL. rename s' into s0.
  destruct_inv 64 PRE.
  destruct PRE as ((MEM1 & R0 & SP1 & X19' & X29' & X30') & K20).
  simpl in K20. destruct K20 as (K20 & K21 & _).
  assert (MEM1': s0 V_MEM64 = wp_W1 sp mem raddr d q n x19 x20 x21 x29 K) by exact MEM1.
  clear MEM1.
  do 5 arm8_step.
  set (s3 := update _ _ _).
  eapply models_after_steps. eassumption. apply wp_prog_welltyped. intro MDL3.
  eapply (perform_call 3). reflexivity.
  intros. eapply (wcsnlen_correct_in_wcpncpy sp mem raddr d q n x19 x20 x21 x29 K);
    [eassumption | eassumption | ..]; try (unfold s3; simpl; first [eassumption | reflexivity | congruence]).
  reflexivity.
  intros.
  unfold s3 in PRE. psimpl in PRE.
  clearbody s3.
  clear - PRE SP64 W29 W30 W19 W20 W21 PRE0.
  rename s' into s9.
  destruct_inv 64 PRE.
  destruct PRE as (MEM2 & SP2 & X30'' & X19'' & X20'' & X29'' & NL).
  assert (MEM2': s9 V_MEM64 = wp_W2 sp mem raddr d q n x19 x20 x21 x29 K) by exact MEM2.
  clear MEM2.
  assert (NL': wcsnlen_proof.wcsnlen_post (wp_W2 sp mem raddr d q n x19 x20 x21 x29 K) q n (s9 R_X0)) by exact NL.
  clear NL.
  apply wp_K in NL'; [|exact PRE0].
  pose proof (wp_rdf sp mem raddr d q n x19 x20 x21 x29 K PRE0) as RD.
  simpl in RD. destruct RD as (G48 & G40 & G32 & G24 & G16); try assumption.
  repeat arm8_step.
  destruct PRE0 as (KN & _ & _ & _ & _ & SPlt & BD & _).
  splits.
  - rewrite N.shiftl_mul_pow2. change (2^2) with 4. rewrite (N.mul_comm K 4). apply N.mod_small. L64.
  - apply N.mod_small. exact SPlt.
  - exact G40.
  - exact G32.
  - exact G24.
  - exact G16.
  - exact G48.
  - reflexivity.
Qed.
