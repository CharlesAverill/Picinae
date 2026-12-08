(* wcsxfrm_l (__wcsxfrm_l) -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C
   (calls wcslen and wmemcpy)

   SEMANTICS
   ---------
   musl's src/locale/wcsxfrm.c:
       size_t __wcsxfrm_l(wchar_t *restrict dest, const wchar_t *restrict src, size_t n, locale_t loc)
       {
           size_t l = wcslen(src);
           if (l < n) {
               wmemcpy(dest, src, l+1);
           } else if (n) {
               wmemcpy(dest, src, n-1);
               dest[n-1] = 0;
           }
           return l;
       }
       weak_alias(__wcsxfrm_l, wcsxfrm_l);
   compiled as a 48-byte frame (stp x29,x30,[sp,#-48]! / str x19,[sp,#16] /
   stp x1,x2,[sp,#32]), mov x19,x0, bl wcslen (0x15fc18) on src, reload x1,x2,
   cmp x0,x2 / b.cc: if l < n, x2 = l+1, str x3,[sp,#32], bl wmemcpy (0x16022c);
   else if n != 0, x2 = n-1, stp x2,x3,[sp,#32], bl wmemcpy, reload, str wzr,
   [x19,x2,lsl #2]; all paths restore x19, return x3 = l.  The locale argument
   is ignored.  The wcslen and wmemcpy proofs (proofs/wcslen_proof.v,
   proofs/wmemcpy_proof.v) are reused whole (wcsxfrm_l_callees.v, via
   GrokCall2 / GrokExits / GrokKeep), not re-proved.

   SPECIFICATION (man 3 wcsxfrm / POSIX wcsxfrm_l)
   -----------------------------------------------
     SYNOPSIS
            size_t wcsxfrm(wchar_t *restrict ws1, const wchar_t *restrict ws2, size_t n);
            size_t wcsxfrm_l(wchar_t *restrict ws1, const wchar_t *restrict ws2, size_t n,
                             locale_t locale);
     DESCRIPTION
            The wcsxfrm() function transforms the wide-character string ws2 and
            places the resulting wide-character string into the array ws1, such
            that wcscmp() on two transformed strings gives the same result as
            wcscoll() on the originals.  No more than n wide-character codes are
            placed into ws1, including the terminating null wide-character code.
     RETURN VALUE
            The length of the transformed wide-character string (not including
            the terminating null wide-character code).  If the value returned
            is n or more, the contents of ws1 are unspecified.
   (musl's collation is the identity: the transformed string is ws2 itself;
   when l >= n musl stores the first n-1 characters and a terminator.)

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            __wcsxfrm_l / wcsxfrm_l (weak) at 0x284c4 (ELF vaddr); 0x1284c4 in Ghidra
            (image base 0x100000); callees wcslen 0x5fc18, wmemcpy 0x6022c
            (+0x100000 in Ghidra)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck, project aarch64/ghidra2; see
            ../lifted/wcsxfrm_l_armv8.v, wcslen_armv8.v, wmemcpy_armv8.v
            (combined as wx_prog).
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = dest (d), X1 = src (q), X2 = n, SP = sp, X29 = x29, X19 = x19,
            X30 = return address raddr; memory mem (X3 = locale, ignored).
   PRECONDITION (wx_pre sp mem d q n L):
            - q holds a wide string of length L < 2^61: words q..q+4(L-1)
              nonzero, word at q+4L zero;
            - 48 <= sp < 2^64 and q..q+4L+4 lies below sp-48 (the frame);
            - if L < n: d + 4L + 4 <= sp-48; if n <= L: d + 4n <= sp-48.
   Output:  If execution reaches the RET (0x128500): X0 = L, SP = sp,
            X29 = x29, X30 = raddr, X19 = x19, and with C0 = mem with x29,
            raddr, x19, q, n stored at sp-48, sp-40, sp-32, sp-16, sp-8:
            - L < n:      memory = wcpy (C0 with L at sp-16) d q (L+1)
                          (wmemcpy_proof.wcpy: L+1 words q -> d in order);
            - n = 0:      memory = C0;
            - 0 < n <= L: memory = (wcpy (C0 with n-1 at sp-16, L at sp-8)
                          d q (n-1)) with a zero word stored at d + 4(n-1).
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require wcsxfrm_l_armv8.
From Grok.lifted Require wcslen_armv8 wmemcpy_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokKeep GrokFrame.
From Grok.proofs Require wcslen_proof wmemcpy_proof.
From Grok.proofs Require Import wcsxfrm_l_defs wcsxfrm_l_callees wcsxfrm_l_lib.
Import ARM8Notations.
Open Scope N.


Theorem wcsxfrm_l_partial_correctness:
  ∀ prog s sp mem raddr d q n x29 x19 L t xs'
    (PRE0: wx_pre sp mem d q n L)
    (P2: prog_subset wcsxfrm_l_armv8.wcsxfrm_l_armv8 prog) (P1: prog_subset wcslen_armv8.wcslen_armv8 prog)
    (P0: prog_subset wmemcpy_armv8.wmemcpy_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x1284c4, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr)
    (X0: s R_X0 = d) (X1: s R_X1 = q) (X2: s R_X2 = n) (X29: s R_X29 = x29) (X19: s R_X19 = x19),
  satisfies_all prog (wx_invs2 sp mem raddr d q n x29 x19 L 0 0 0) (wx_exits2 sp mem raddr d q n x29 x19 L 0 0 0) (xs'::t).
Proof.
  intros.
  assert (PP: prog_subset wx_prog prog) by (apply wx_prog_mono; assumption).
  eapply satisfies_all_pmono with (p1:=wx_prog). exact PP.
    intros a s1 t1 EXIT NOCODE. unfold wx_invs2, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X1 X2 X29 X19 START PRE0. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply wx_prog_welltyped. intro MDL1.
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
  eapply models_after_steps. eassumption. apply wx_prog_welltyped. intro MDL2.
  eapply (perform_call 0). reflexivity.
  intros. eapply (wcslen_correct_in_wcsxfrm_l sp mem raddr d q n x29 x19 L); [eassumption | eassumption | reflexivity ..].
  reflexivity.
  intros.
  unfold s2 in PRE. psimpl in PRE.
  assert (MDL': models arm8typctx s').
    eapply preservation_exec_prog; try eassumption. apply wx_prog_welltyped.
  clearbody s2.
  clear - PRE MDL' SP64 D64 Q64 N64 PRE0 W29 W30 W19.
  rename MDL' into MDL. rename s' into s0.
  destruct_inv 64 PRE.
  destruct PRE as ((k & KLT & R0 & NF & ZK & MEM & SP & X30) & (K19 & _)).
  destruct PRE0 as (NFq & Zq & L61 & SP48 & SPlt & BQ & CPA & CPB).
  assert (WW: ∀ x, x < N.pos (2^64) -> x < 18446744073709551616) by (intros; assumption).
  apply WW in W29, W30, W19, Q64, N64, D64. clear WW SP64.
  change (2^64) with 18446744073709551616 in *.
  assert (MS: ∀ x y, y <= x -> x < 18446744073709551616 -> msub 64 x y = x - y) by (intros; apply msub_small; assumption).
  assert (MQ: ∀ a, a + 4 <= sp - 48 -> wx_M sp mem raddr q n x29 x19 Ⓓ[a] = mem Ⓓ[a]).
  { intros a A. unfold wx_M, wx_frame. rewrite !(MS sp) by lia. rewrite !getmem_setmem_above by L64. reflexivity. }
  assert (KL: k = L).
  { apply (wcslen_proof.wcslen_post_unique (wx_M sp mem raddr q n x29 x19) q); try assumption.
    - intros i I. rewrite MQ by lia. apply NFq. exact I.
    - rewrite MQ by lia. exact Zq. }
  subst k.
  assert (SH: 4 * L >>> 2 = L).
  { rewrite ashiftr64_small by L64. rewrite N.shiftr_div_pow2. change (2^2) with 4.
    rewrite N.mul_comm, N.div_mul by discriminate. reflexivity. }
  rewrite SH in R0. clear SH NF ZK MQ.
  assert (GR: wx_M sp mem raddr q n x29 x19 Ⓠ[sp ⊖ 48] = x29 /\ wx_M sp mem raddr q n x29 x19 Ⓠ[sp ⊖ 40] = raddr /\
              wx_M sp mem raddr q n x29 x19 Ⓠ[sp ⊖ 32] = x19 /\ wx_M sp mem raddr q n x29 x19 Ⓠ[sp ⊖ 16] = q /\
              wx_M sp mem raddr q n x29 x19 Ⓠ[sp ⊖ 8] = n).
  { unfold wx_M, wx_frame. rewrite !(MS sp) by lia.
    repeat split;
    repeat first
     [ rewrite getmem_setmem by (rewrite ?N.mod_small; L64); apply N.mod_small; assumption
     | rewrite getmem_setmem_below by L64
     | rewrite getmem_setmem_above by L64 ]. }
  destruct GR as (G48 & G40 & G32 & G16 & G8).
  do 4 arm8_step.
  rewrite G8, G16.
  arm8_step.
  - (* n <= L *)
    simpl in K19.
    arm8_step.
    + (* 0 < n <= L *)
      do 4 arm8_step.
      set (s3 := update _ _ _).
      eapply models_after_steps. eassumption. apply wx_prog_welltyped. intro MDL3.
      eapply (perform_call 1). reflexivity.
      intros. eapply (wmemcpy_correct_in_wcsxfrm_l sp mem raddr d q n x29 x19 L); [eassumption | eassumption | reflexivity ..].
      reflexivity.
      intros.
      unfold s3 in PRE. psimpl in PRE.
      assert (MDL': models arm8typctx s').
        eapply preservation_exec_prog; try eassumption. apply wx_prog_welltyped.
      clearbody s3.
      destruct_inv 64 PRE.
      destruct PRE as ((R0' & MEM' & SP' & X30') & (K19' & _)).
      apply Bool.negb_true_iff, N.eqb_neq in BC0. apply N.leb_le in BC.
      rewrite (MS n 1) in MEM' by lia.
      pose proof (CPB BC) as DB.
      destruct (wx_rd sp mem raddr q n x29 x19 (n - 1) L d q (N.to_nat (n - 1))) as (R48 & R40 & R32 & R16 & R8);
        try (rewrite ?N2Nat.id; L64).
      set (W := wmemcpy_proof.wcpy (wx_frame sp mem raddr q n x29 x19 [Ⓠ sp ⊖ 16 := n - 1] [Ⓠ sp ⊖ 8 := L]) d q (N.to_nat (n - 1))) in *.
      change (wx_M sp mem raddr q n x29 x19) with (wx_frame sp mem raddr q n x29 x19) in MEM'. fold W in MEM'.
      repeat arm8_step.
      simpl in K19'. rewrite K19'.
      rewrite R16.
      replace (d + (n - 1 << 2)) with (d + 4 * (n - 1)) by (rewrite N.shiftl_mul_pow2; change (2^2) with 4; lia).
      pose proof (wx_rd_store W sp d (n - 1) 48 x29 ltac:(lia) ltac:(L64) ltac:(lia) ltac:(lia) R48) as S48.
      pose proof (wx_rd_store W sp d (n - 1) 40 raddr ltac:(lia) ltac:(L64) ltac:(lia) ltac:(lia) R40) as S40.
      pose proof (wx_rd_store W sp d (n - 1) 32 x19 ltac:(lia) ltac:(L64) ltac:(lia) ltac:(lia) R32) as S32.
      splits; try sreflexivity.
      all: lazymatch goal with
           | |- _ \/ _ => right; right; splits; [lia | exact BC | reflexivity]
           | |- _ => sassumption end.
    + (* n = 0 *)
      repeat arm8_step.
      apply Bool.negb_false_iff, N.eqb_eq in BC0. subst n.
      splits; try reflexivity; try assumption.
      right. left. split; reflexivity.
  - (* L < n *)
    simpl in K19.
    do 4 arm8_step.
    set (s3 := update _ _ _).
    eapply models_after_steps. eassumption. apply wx_prog_welltyped. intro MDL3.
    eapply (perform_call 1). reflexivity.
    intros. eapply (wmemcpy_correct_in_wcsxfrm_l sp mem raddr d q n x29 x19 L); [eassumption | eassumption | reflexivity ..].
    reflexivity.
    intros.
    unfold s3 in PRE. psimpl in PRE.
    assert (MDL': models arm8typctx s').
      eapply preservation_exec_prog; try eassumption. apply wx_prog_welltyped.
    clearbody s3.
    destruct_inv 64 PRE.
    destruct PRE as ((R0' & MEM' & SP' & X30') & (K19' & _)).
    apply N.leb_gt in BC.
    rewrite (N.add_comm 1 L) in MEM'.
    pose proof (CPA BC) as DA.
    destruct (wx_rd1 sp mem raddr q n x29 x19 L d q (N.to_nat (L + 1))) as (R48 & R40 & R32 & R16);
      try (rewrite ?N2Nat.id; L64).
    set (W := wmemcpy_proof.wcpy (wx_frame sp mem raddr q n x29 x19 [Ⓠ sp ⊖ 16 := L]) d q (N.to_nat (L + 1))) in *.
    change (wx_M sp mem raddr q n x29 x19) with (wx_frame sp mem raddr q n x29 x19) in MEM'. fold W in MEM'.
    repeat arm8_step.
    splits; try sreflexivity.
    all: lazymatch goal with
         | |- _ \/ _ => left; split; [exact BC | reflexivity]
         | |- _ => sassumption end.
Qed.
