(* strxfrm_l (__strxfrm_l) -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C
   (calls strlen and, when the buffer is large enough, strcpy -> stpcpy)

   SEMANTICS
   ---------
   musl's src/locale/strxfrm.c:
       size_t __strxfrm_l(char *restrict dest, const char *restrict src, size_t n, locale_t loc)
       {
           size_t l = strlen(src);
           if (n > l) strcpy(dest, src);
           return l;
       }
       weak_alias(__strxfrm_l, strxfrm_l);
   compiled as a 48-byte frame (stp x29,x30,[sp,#-48]! / str x19,[sp,#16] /
   stp x1,x2,[sp,#32]), mov x19,x0, bl strlen (0x15efa8) on src, reload
   x1,x2, cmp x0,x2 / b.cc (copy iff l < n, unsigned), and on the copy path
   mov x0,x19 / str x3,[sp,#32] / bl strcpy (0x15eccc, which calls
   __stpcpy 0x15e950) / ldr x3,[sp,#32]; both paths then restore x19,
   return x3 = l and pop the frame.  The locale argument is ignored.  All
   three callees are re-proved inside the combined program sx_prog
   (proofs/strxfrm_l_callees.v, adapted from the strcat development).

   SPECIFICATION (man 3 strxfrm, Linux man-pages 6.9.1; strxfrm_l is the
   POSIX variant taking an explicit locale)
   ----------------------------------------------------------------------
     SYNOPSIS
            size_t strxfrm(char dst[restrict .n], const char src[restrict .n],
                           size_t n);
     DESCRIPTION
            The strxfrm() function transforms the src string into a form such
            that the result of strcmp(3) on two strings that have been
            transformed with strxfrm() is the same as the result of
            strcoll(3) on the two strings before their transformation.  The
            first n bytes of the transformed string are placed in dst.  The
            transformation is based on the program's current locale for
            category LC_COLLATE.
     RETURN VALUE
            The strxfrm() function returns the number of bytes required to
            store the transformed string in dst excluding the terminating null
            byte.  If the value returned is n or more, the contents of dst are
            indeterminate.
   (musl's collation is the identity: the transformed string is src itself.)

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            __strxfrm_l / strxfrm_l (weak) at 0x28364 (ELF vaddr); 0x128364 in Ghidra
            (image base 0x100000); callees strlen 0x5efa8, strcpy 0x5eccc,
            stpcpy 0x5e950 (+0x100000 in Ghidra)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck, project aarch64/ghidra2; see
            ../lifted/strxfrm_l_armv8.v, strcpy_armv8.v, stpcpy_armv8.v,
            strlen_armv8.v (combined as sx_prog).
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = dest (d), X1 = src (q), X2 = n, SP = sp, X29 = x29, X19 = x19,
            X30 = return address raddr; memory mem (X3 = locale, ignored).
   PRECONDITION (sx_pre sp mem d q n Lq):
            - q holds a string of length Lq: bytes q..q+Lq-1 nonzero, byte q+Lq = 0;
            - 80 <= sp < 2^64 and q..q+Lq lies strictly below sp-80 (below the
              frames of strxfrm_l, sp-48..sp, and strcpy, sp-80..sp-48);
            - if Lq < n (the copy happens): d..d+Lq also lies below sp-80 and
              does not overlap the source (q+Lq < d or d+Lq < q); overlap is
              undefined behaviour (restrict).
   Output:  If execution reaches the RET (0x12839c): X0 = Lq, SP = sp,
            X29 = x29, X30 = raddr, X19 = x19, and with C0 = mem with x29,
            raddr, x19, q, n stored at sp-48, sp-40, sp-32, sp-16, sp-8:
            - if n <= Lq: memory = C0 (dest untouched);
            - if Lq < n:  memory = bcp F d q (Lq+1), where F is C0 with Lq
              stored at sp-16 and strcpy's frame (sp-48, 0x1283ac, d at sp-80,
              sp-72, sp-64): bytes q[0..Lq], terminator included, copied in
              order to d (see lib/GrokStr.v).
            Partial correctness only.
 *)
From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require strxfrm_l_armv8.
From Grok.lifted Require strcpy_armv8 stpcpy_armv8 strlen_armv8.
From Grok.lib Require Import GrokCommon GrokBits GrokStep GrokStr GrokFrame.
From Grok.proofs Require Import strxfrm_l_callees.
Import ARM8Notations.
Open Scope N.

Theorem strxfrm_l_partial_correctness:
  ∀ prog s sp mem raddr d q n x29 x19 Lq t xs'
    (PRE0: sx_pre sp mem d q n Lq)
    (P3: prog_subset strxfrm_l_armv8.strxfrm_l_armv8 prog) (P2: prog_subset strcpy_armv8.strcpy_armv8 prog)
    (P1: prog_subset stpcpy_armv8.stpcpy_armv8 prog) (P0: prog_subset strlen_armv8.strlen_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x128364, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr)
    (X0: s R_X0 = d) (X1: s R_X1 = q) (X2: s R_X2 = n) (X29: s R_X29 = x29) (X19: s R_X19 = x19),
  satisfies_all prog (invs3 sp mem raddr d q n x29 x19 Lq) (exits3 sp mem raddr d q n x29 x19 Lq) (xs'::t).
Proof.
  intros.
  assert (PP: prog_subset sx_prog prog) by (apply sx_prog_mono; assumption).
  eapply satisfies_all_pmono with (p1:=sx_prog). exact PP.
    intros a s1 t1 EXIT NOCODE. unfold invs3, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X1 X2 X29 X19 START PRE0. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply sx_prog_welltyped. intro MDL1.
  clear - PRE MDL1 PRE0. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as (X0 & X1 & X2 & MEM & SP & X30 & X29 & X19).
  pose proof (MDL1 R_SP 64 eq_refl) as SP64. rewrite SP in SP64. simpl in SP64.
  pose proof (MDL1 R_X0 64 eq_refl) as D64. rewrite X0 in D64. simpl in D64.
  pose proof (MDL1 R_X29 64 eq_refl) as W29. rewrite X29 in W29. simpl in W29.
  pose proof (MDL1 R_X30 64 eq_refl) as W30. rewrite X30 in W30. simpl in W30.
  pose proof (MDL1 R_X19 64 eq_refl) as W19. rewrite X19 in W19. simpl in W19.
  pose proof (MDL1 R_X1 64 eq_refl) as Q64. rewrite X1 in Q64. simpl in Q64.
  pose proof (MDL1 R_X2 64 eq_refl) as N64. rewrite X2 in N64. simpl in N64.
  do 7 arm8_step.
  set (s2 := update _ _ _).
  eapply models_after_steps. eassumption. apply sx_prog_welltyped. intro MDL2.
  eapply (perform_call 0). reflexivity.
  intros. eapply strlen_correct_in_strxfrm_l with (d := d) (n := n) (Lq:=Lq); first [ exact (fun _ _ _ H => H) | eassumption ].
  reflexivity.
  intros.
  unfold s2 in PRE. psimpl in PRE.
  assert (MDL': models arm8typctx s').
    eapply preservation_exec_prog; try eassumption. apply sx_prog_welltyped.
  clearbody s2.
  clear - PRE MDL' SP64 D64 Q64 N64 X0 PRE0 W29 W30 W19.
  rename MDL' into MDL. rename s' into s0.
  destruct_inv 64 PRE.
  destruct PRE as (L & LLT & R0 & NF & ZL & MEM & SP & X30 & X29 & X19).
  rename SP into SP1. rename MEM into MEM1.
  do 4 arm8_step.
  destruct PRE0 as (NFq & Zq & SP80 & SPlt & BQ & CPY).
  assert (WW: ∀ x, x < N.pos (2^64) -> x < 18446744073709551616) by (intros; assumption).
  apply WW in W29, W30, W19, Q64, N64, D64. clear WW SP64.
  change (2^64) with 18446744073709551616 in *.
  assert (MS: ∀ x y, y <= x -> x < 18446744073709551616 -> msub 64 x y = x - y) by (intros; apply msub_small; assumption).
  rewrite !(MS sp) in * by lia.
  rewrite (N.mod_small q) in * by exact Q64. rewrite (N.mod_small n) in * by exact N64.
  set (C0 := mem [Ⓠ sp - 48 := x29] [Ⓠ sp - 40 := raddr] [Ⓠ sp - 32 := x19] [Ⓠ sp - 16 := q] [Ⓠ sp - 8 := n]) in *.
  assert (CB: ∀ a, a + 1 <= sp - 80 -> C0 Ⓑ[a] = mem Ⓑ[a]).
  { intros a A. unfold C0. rewrite !getmem_setmem_above by L64. reflexivity. }
  assert (LE: Lq = L).
  { apply (first_zero_unique (fun i => mem Ⓑ[q+i]) (fun i => C0 Ⓑ[q+i])); cbv beta; try assumption.
    intros i I. apply CB. lia. }
  rewrite <- LE in *. clear LE.
  assert (R32: C0 Ⓠ[16 + (sp - 48)] = x19).
  { replace (16 + (sp - 48)) with (sp - 32) by lia. unfold C0. memsimp. apply N.mod_small. L64. }
  assert (R48: C0 Ⓠ[sp - 48] = x29).
  { unfold C0. memsimp. apply N.mod_small. L64. }
  assert (R40: C0 Ⓠ[8 + (sp - 48)] = raddr).
  { replace (8 + (sp - 48)) with (sp - 40) by lia. unfold C0. memsimp. apply N.mod_small. L64. }
  arm8_step.
  - (* n <= Lq: no copy *)
    repeat arm8_step.
    split. reflexivity. split. lia. split. exact R48. split. exact R40. split. exact R32.
    left. split.
    + apply N.leb_le. exact BC.
    + unfold sx_frame. rewrite !(MS sp) by lia. reflexivity.
  - (* Lq < n: strcpy(d, q) *)
    do 3 arm8_step.
    set (s3 := update _ _ _).
    eapply models_after_steps. eassumption. apply sx_prog_welltyped. intro MDL3.
    eapply (perform_call 2). reflexivity.
    intros. eapply strcpy_correct_in_strxfrm_l with (n:=n) (Lq:=Lq); first [ exact (fun _ _ _ H => H) | eassumption | reflexivity ].
    reflexivity.
    intros.
    unfold s3 in PRE. unfold strcpy_post, frame_mem in PRE. psimpl in PRE.
    assert (MDL': models arm8typctx s').
      eapply preservation_exec_prog; try eassumption. apply sx_prog_welltyped.
    clearbody s3.
    destruct_inv 64 PRE.
    destruct PRE as (k & NZ & Z & MEM & R0' & SP & X29' & X30' & X19').
    apply N.leb_gt in BC. destruct (CPY BC) as (BD & DISJ).
    clear - NZ Z MEM SP X29' X30' X19' MDL' BC BD DISJ NFq Zq SP80 SPlt BQ W29 W30 W19 D64 Q64 N64 MS CB R32 R48 R40 C0.
    unfold frame_mem in *. rewrite !(MS (sp - 48)) in * by lia.
    replace (sp - 48 - 32) with (sp - 80) in * by lia.
    replace (sp - 48 - 24) with (sp - 72) in * by lia.
    replace (sp - 48 - 16) with (sp - 64) in * by lia.
    replace (32 + (sp - 48)) with (sp - 16) in * by lia.
    set (F := C0 [Ⓠ sp - 16 := Lq] [Ⓠ sp - 80 := sp - 48] [Ⓠ sp - 72 := 1213356] [Ⓠ sp - 64 := d]) in *.
    assert (FB: ∀ a, a + 1 <= sp - 80 -> F Ⓑ[a] = mem Ⓑ[a]).
    { intros a A. unfold F. rewrite !getmem_setmem_above by L64. apply CB, A. }
    assert (KE: Lq = k).
    { apply (first_zero_unique (fun i => mem Ⓑ[q+i]) (fun i => bcp F d q (N.to_nat i) Ⓑ[q+i])); cbv beta; try assumption.
      intros i I. rewrite <- FB by lia.
      destruct DISJ as [DJ|DJ].
      - apply bcp_read_below; rewrite ?N2Nat.id; L64.
      - apply bcp_read_above; rewrite ?N2Nat.id; L64. }
    subst k.
    set (M := bcp F d q (N.to_nat (Lq + 1))) in *.
    assert (MQ: ∀ a, sp - 80 <= a -> a + 8 <= sp -> M Ⓠ[a] = F Ⓠ[a]).
    { intros a A1 A2. unfold M. apply bcp_read_above; rewrite ?N2Nat.id; L64. }
    assert (R72: M Ⓠ[sp - 72] = 1213356).
    { rewrite MQ by lia. unfold F. rewrite getmem_setmem_above by L64. rewrite getmem_setmem by L64. reflexivity. }
    assert (R80: M Ⓠ[sp - 80] = sp - 48).
    { rewrite MQ by lia. unfold F. rewrite !getmem_setmem_above by L64. rewrite getmem_setmem by L64. apply N.mod_small. L64. }
    assert (R64: M Ⓠ[sp - 64] = d).
    { rewrite MQ by lia. unfold F. rewrite getmem_setmem by L64. apply N.mod_small. L64. }
    assert (R16: M Ⓠ[sp - 16] = Lq).
    { rewrite MQ by lia. unfold F. memsimp. apply N.mod_small. L64. }
    assert (RM48: M Ⓠ[sp - 48] = x29).
    { rewrite MQ by lia. unfold F, C0. memsimp. apply N.mod_small. L64. }
    assert (RM40: M Ⓠ[8 + (sp - 48)] = raddr).
    { replace (8 + (sp - 48)) with (sp - 40) by lia. rewrite MQ by lia. unfold F, C0. memsimp. apply N.mod_small. L64. }
    assert (RM32: M Ⓠ[16 + (sp - 48)] = x19).
    { replace (16 + (sp - 48)) with (sp - 32) by lia. rewrite MQ by lia. unfold F, C0. memsimp. apply N.mod_small. L64. }
    rewrite R72 in *. rewrite R80 in *. rewrite R64 in *.
    repeat arm8_step.
    split. replace (32 + (sp - 48)) with (sp - 16) by lia. exact R16.
    split. change (48 ⊕ (sp - 48)) with ((48 + (sp - 48)) mod 2^64). replace (48 + (sp - 48)) with sp by lia.
      first [ reflexivity | (apply N.mod_small; lia) ].
    split. exact RM48. split. exact RM40. split. exact RM32.
    right. split. exact BC.
    unfold sx_frame, frame_mem. rewrite !(MS sp) by lia. rewrite !(MS (sp - 48)) by lia.
    replace (sp - 48 - 32) with (sp - 80) by lia. replace (sp - 48 - 24) with (sp - 72) by lia.
    replace (sp - 48 - 16) with (sp - 64) by lia. reflexivity.
Qed.
