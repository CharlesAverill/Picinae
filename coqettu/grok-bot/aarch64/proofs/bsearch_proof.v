(* bsearch -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls the
   caller-supplied comparator through blr x25)

   SEMANTICS
   ---------
   musl src/stdlib/bsearch.c:
       void *bsearch(const void *key, const void *base, size_t nel,
                     size_t width, int ( *cmp)(const void *, const void * ))
       { void *try; int sign;
         while (nel > 0) {
           try = (char * )base + width*(nel/2);
           sign = cmp(key, try);
           if (sign < 0) nel /= 2;
           else if (sign > 0) { base = (char * )try + width; nel -= nel/2+1; }
           else return try;
         }
         return NULL; }
   compiled to: frame of 80 bytes saving x29/x30, x19..x25; x19 = nel,
   x22 = base, x23 = width, x24 = key, x25 = cmp; loop head 0x15d120:
   cbz x19 -> return 0; x20 = x19 >> 1; x21 = x22 + x20 * x23; blr x25;
   tbnz w0,#31 -> x19 = x20; cbz w0 -> return x21; else x19 = x19 - 1 - x20,
   x22 = x21 + x23.

   SPECIFICATION (man 3 bsearch, Linux man-pages 6.9.1)
   ----------------------------------------------------
     The bsearch() function searches an array of nmemb objects, the initial
     member of which is pointed to by base, for a member that matches the
     object pointed to by key.  The size of each member of the array is
     specified by size.
     The contents of the array should be in ascending sorted order according
     to the comparison function referenced by compar.  The compar routine is
     expected to have two arguments which point to the key object and to an
     array member, in that order, and should return an integer less than,
     equal to, or greater than zero if the key object is found,
     respectively, to be less than, to match, or be greater than the array
     member.
     RETURN VALUE: The bsearch() function returns a pointer to a matching
     member of the array, or NULL if no match is found.  If there are
     multiple elements that match the key, the element returned is
     unspecified.

   THE COMPARATOR (HYPOTHESIS, NOT AN AXIOM)
   -----------------------------------------
   As for lfind (see lfind_proof.v): the theorem holds for every program
   prog containing bsearch and every comparator address cmp and function
   C : N -> N -> N with bs_cmp_contract prog cmp C (bsearch_defs.v): a run
   entered at cmp with X30 = 0x15d138 that returns there has SP and X19..X25
   as on entry, memory at or above its entry SP unchanged, X0 mod 2^32 =
   C key elt, and never re-enters bsearch.  The sign of the int result is
   bit 31: cneg c := 2^31 <= c, cpos c := c <> 0 /\ c < 2^31.
   Sortedness (bs_sorted) is NOT assumed by the theorem; it only appears
   inside the NULL case of the postcondition: "if the array is sorted with
   respect to key, no element matches".  A non-NULL result is always a
   matching element, sorted or not.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            bsearch at 0x5d0ec (ELF vaddr); 0x15d0ec in Ghidra (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/bsearch_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = key, X1 = base, X2 = nel, X3 = size (width), X4 = cmp;
            SP = sp >= 80; X30 = raddr; X19..X25, X29 = their entry values.
   Output:  If the RET (0x15d16c) is reached (bs_post): SP = sp, X30 = raddr,
            X29 and X19..X25 restored, and either X0 = elt_j for some j < nel
            with C key elt_j = 0, or X0 = 0 and (bs_sorted -> no j < nel has
            C key elt_j = 0), where elt_j = (base + j * size) mod 2^64.
            bs_sorted: for j1 <= j2 < nel, cpos (C key elt_j2) implies
            cpos (C key elt_j1) and cneg (C key elt_j1) implies cneg (C key elt_j2).
            Partial correctness only.
 *)
From Stdlib Require Import Utf8 NArith Lia.
From Stdlib Require Import FunctionalExtensionality.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset GrokCommon GrokStep GrokFrame GrokDisj GrokAbsProg.
From Grok.lifted Require bsearch_armv8.
From Grok.proofs Require Import bsearch_defs.
Import ARM8Notations.
Open Scope N.

Lemma bs_invs0_eq: ∀ C sp mem raddr key base nel size cmp x19 x20 x21 x22 x23 x24 x25 x29 s0 prog,
  make_invs 0 prog (bs_invs C sp mem raddr key base nel size cmp x19 x20 x21 x22 x23 x24 x25 x29 s0) =
  make_invs 0 prog (bs_cmp_invs C s0).
Proof.
  intros. extensionality tt. destruct tt as [|[[a|i] s1] t0]; try reflexivity.
  unfold make_invs. destruct (prog s1 a); [|reflexivity].
  destruct a as [|q]; [reflexivity|].
  do 21 (destruct q as [q|q|]; try reflexivity).
Qed.

Lemma bs_exits0_eq: ∀ C sp mem raddr key base nel size cmp x19 x20 x21 x22 x23 x24 x25 x29 s0 prog,
  make_exits 0 prog (bs_invs C sp mem raddr key base nel size cmp x19 x20 x21 x22 x23 x24 x25 x29 s0) =
  make_exits 0 prog (bs_cmp_invs C s0).
Proof.
  intros. extensionality tt. destruct tt as [|[[a|i] s1] t0]; try reflexivity.
  unfold make_exits. destruct (prog s1 a); [|reflexivity].
  destruct a as [|q]; [reflexivity|].
  do 21 (destruct q as [q|q|]; try reflexivity).
Qed.

Lemma bs_sf: ∀ C sp mem raddr key base nel size cmp x19 x20 x21 x22 x23 x24 x25 x29 s0 s0',
  same_invset_family (bs_invs C sp mem raddr key base nel size cmp x19 x20 x21 x22 x23 x24 x25 x29 s0)
                     (bs_invs C sp mem raddr key base nel size cmp x19 x20 x21 x22 x23 x24 x25 x29 s0').
Proof. intros. reflexivity. Qed.

Lemma bs_frame_keep: ∀ sp raddr x19 x20 x21 x22 x23 x24 x25 x29 m m',
  80 <= sp -> sp < 2^64 ->
  (∀ a len, sp - 80 <= a -> a + len <= 2^64 -> getmem 64 LittleE len m' a = getmem 64 LittleE len m a) ->
  bs_frame sp raddr x19 x20 x21 x22 x23 x24 x25 x29 m -> bs_frame sp raddr x19 x20 x21 x22 x23 x24 x25 x29 m'.
Proof.
  intros sp raddr x19 x20 x21 x22 x23 x24 x25 x29 m m' S80 SB H F. unfold bs_frame in *.
  change (2^64) with 18446744073709551616 in *.
  rewrite !H by lia. exact F.
Qed.

Lemma bs_elt_add: ∀ base size l k, (bs_elt base size l + k * size) mod 2^64 = bs_elt base size (l + k).
Proof. intros. unfold bs_elt. rewrite add_mod_l. f_equal. lia. Qed.

Lemma bs_elt_succ: ∀ base size i, (bs_elt base size i + size) mod 2^64 = bs_elt base size (i + 1).
Proof. intros. unfold bs_elt. rewrite add_mod_l. f_equal. lia. Qed.

Lemma bit31_split: ∀ x, x mod 2^32 = x mod 2^31 + 2^31 * ((x >> 31) mod 2).
Proof.
  intros. rewrite N.shiftr_div_pow2. change (2^32) with (2^31 * 2).
  first [ apply N.Div0.mod_mul_r | apply N.mod_mul_r; discriminate ].
Qed.

Lemma bit31_pos: ∀ x, (x >> 31) mod 2 = 0 -> x mod 2^32 < 2^31.
Proof.
  intros x H. rewrite bit31_split, H, N.mul_0_r, N.add_0_r. apply N.mod_lt. discriminate.
Qed.

Lemma bit31_neg: ∀ x, (x >> 31) mod 2 <> 0 -> 2^31 <= x mod 2^32.
Proof.
  intros x H. rewrite bit31_split.
  assert (B: (x >> 31) mod 2 < 2) by (apply N.mod_lt; discriminate).
  assert (E: (x >> 31) mod 2 = 1) by lia. rewrite E. lia.
Qed.

Lemma cneg_nz: ∀ c, cneg c -> c ≠ 0.
Proof. unfold cneg. intros c H E. subst. change (2^31) with 2147483648 in H. lia. Qed.

Theorem bsearch_partial_correctness:
  ∀ prog cmp C s sp mem raddr key base nel size x19 x20 x21 x22 x23 x24 x25 x29 t xs'
    (P: prog_subset bsearch_armv8.bsearch_armv8 prog)
    (CMP: bs_cmp_contract prog cmp C)
    (ENTRY: startof t xs' = (Addr 0x15d0ec, s)) (MDL: models arm8typctx s)
    (X0: s R_X0 = key) (X1: s R_X1 = base) (X2: s R_X2 = nel) (X3: s R_X3 = size) (X4: s R_X4 = cmp)
    (MEM: s V_MEM64 = mem) (SP: s R_SP = sp) (X30: s R_X30 = raddr) (X29: s R_X29 = x29)
    (X19: s R_X19 = x19) (X20: s R_X20 = x20) (X21: s R_X21 = x21) (X22: s R_X22 = x22)
    (X23: s R_X23 = x23) (X24: s R_X24 = x24) (X25: s R_X25 = x25)
    (S80: 80 <= sp),
  satisfies_all prog
    (make_invs 1 prog (bs_invs C sp mem raddr key base nel size cmp x19 x20 x21 x22 x23 x24 x25 x29 s))
    (make_exits 1 prog (bs_invs C sp mem raddr key base nel size cmp x19 x20 x21 x22 x23 x24 x25 x29 s))
    (xs'::t).
Proof.
  intros.
  apply prove_invs.
  - simpl. rewrite ENTRY. sub_here P.
    pose proof (reg64_lt s R_X1 MDL eq_refl) as BB. rewrite X1 in BB.
    pose proof (reg64_lt s R_X2 MDL eq_refl) as BN. rewrite X2 in BN.
    pose proof (reg64_lt s R_SP MDL eq_refl) as BSP. pose proof (reg64_lt s R_X30 MDL eq_refl) as B30.
    pose proof (reg64_lt s R_X29 MDL eq_refl) as B29. pose proof (reg64_lt s R_X19 MDL eq_refl) as B19.
    pose proof (reg64_lt s R_X20 MDL eq_refl) as B20. pose proof (reg64_lt s R_X21 MDL eq_refl) as B21.
    pose proof (reg64_lt s R_X22 MDL eq_refl) as B22. pose proof (reg64_lt s R_X23 MDL eq_refl) as B23.
    pose proof (reg64_lt s R_X24 MDL eq_refl) as B24. pose proof (reg64_lt s R_X25 MDL eq_refl) as B25.
    rewrite SP in BSP; rewrite X30 in B30; rewrite X29 in B29; rewrite X19 in B19; rewrite X20 in B20;
    rewrite X21 in B21; rewrite X22 in B22; rewrite X23 in B23; rewrite X24 in B24; rewrite X25 in B25.
    clear - X0 X1 X2 X3 X4 MEM SP X30 X29 X19 X20 X21 X22 X23 X24 X25 S80 BB BN BSP B30 B29 B19 B20 B21 B22 B23 B24 B25.
    repeat split; try assumption; lia.
  - intros. apply getpre_tot in PRE. clear - P CMP PRE.
    destruct_inv 64 PRE.
    + destruct PRE as (X0 & X1 & X2 & X3 & X4 & MEM & SP & X30 & X29 & X19 & X20 & X21 & X22 & X23 & X24 & X25 &
                       BB & BN & S80 & SB & B30 & B29 & B19 & B20 & B21 & B22 & B23 & B24 & B25).
      repeat sub_step P.
      change (2^64) with 18446744073709551616 in *.
      rewrite (msub_small 64 sp 80), (msub_small 64 sp 72), (msub_small 64 sp 64), (msub_small 64 sp 56),
              (msub_small 64 sp 48), (msub_small 64 sp 40), (msub_small 64 sp 32), (msub_small 64 sp 24),
              (msub_small 64 sp 16) by (change (2^64) with 18446744073709551616; lia).
      exists 0, nel. split. lia. split. intros SO; split; intros j J; lia.
      do 3 (split; [assumption|]).
      split. reflexivity. split. unfold bs_elt; rewrite N.add_0_r; symmetry; apply N.mod_small; exact BB.
      split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
      unfold bs_frame. repeat split; memsimp2; first [reflexivity | apply N.mod_small; assumption].
    + destruct PRE as (l & m & LM & PT & S80 & SB & BN & R19 & R22 & R23 & R24 & R25 & RSP & FR).
      repeat sub_step P.
      (* m = 0: return NULL *)
      apply N.eqb_eq in BC. subst m.
      unfold bs_frame in FR. destruct FR as (F29 & F30 & F19 & F20 & F21 & F22 & F23 & F24 & F25).
      change (2^64) with 18446744073709551616 in *.
      replace (8 + (sp - 80)) with (sp - 72) by lia. replace (16 + (sp - 80)) with (sp - 64) by lia.
      replace (24 + (sp - 80)) with (sp - 56) by lia. replace (32 + (sp - 80)) with (sp - 48) by lia.
      replace (40 + (sp - 80)) with (sp - 40) by lia. replace (48 + (sp - 80)) with (sp - 32) by lia.
      replace (56 + (sp - 80)) with (sp - 24) by lia. replace (64 + (sp - 80)) with (sp - 16) by lia.
      split. lia.
      repeat (split; [assumption|]).
      right. split. reflexivity. intros SO j J. destruct (PT SO) as (PL & PU).
      destruct (N.lt_ge_cases j l) as [JL|JL].
        destruct (PL j JL) as [NZ _]; exact NZ.
        apply cneg_nz, PU; lia.
      (* m > 0: call the comparator on element l + m/2 *)
      apply N.eqb_neq in BC.
      assert (KM: m >> 1 < m) by (rewrite N.shiftr_div_pow2; change (2^1) with 2; apply N.div_lt; lia).
      rewrite bs_elt_add in *.
      match goal with |- nextinv _ _ _ _ ((Addr _, ?st) :: _) => set (s2 := st) end.
      eapply (perform_call 0 1 eq_refl _ (bs_invs C sp mem raddr key base nel size cmp x19 x20 x21 x22 x23 x24 x25 x29 s2)).
      * intros. rewrite bs_invs0_eq, bs_exits0_eq. apply CMP. exact ENTRY. reflexivity.
      * apply bs_sf.
      * intros a' s' t2 ENT XP UT PRE. apply getpost_tot in PRE.
        destruct_inv 64 PRE.
        destruct PRE as (QSP & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q0 & QM).
        change (s2 R_SP) with (s1 R_SP) in *. rewrite RSP in *.
        change (s2 R_X19) with m in *. change (s2 R_X20) with (m >> 1) in *.
        change (s2 R_X21) with (bs_elt base size (l + (m >> 1))) in *.
        change (s2 R_X22) with (bs_elt base size l) in *. change (s2 R_X23) with size in *.
        change (s2 R_X24) with key in *. change (s2 R_X25) with cmp in *. change (s2 R_X0) with key in *.
        change (s2 R_X1) with (bs_elt base size (l + (m >> 1))) in *.
        change (s2 V_MEM64) with (s1 V_MEM64) in *.
        pose proof (bs_frame_keep _ _ _ _ _ _ _ _ _ _ _ _ S80 SB QM FR) as FR'.
        clear QM FR. clearbody s2.
        repeat sub_step P.
        -- (* zero: found *)
           apply N.eqb_eq in BC1. rewrite Q0 in BC1.
           unfold bs_frame in FR'. destruct FR' as (F29 & F30 & F19 & F20 & F21 & F22 & F23 & F24 & F25).
           change (2^64) with 18446744073709551616 in *.
           replace (8 + (sp - 80)) with (sp - 72) by lia. replace (16 + (sp - 80)) with (sp - 64) by lia.
           replace (24 + (sp - 80)) with (sp - 56) by lia. replace (32 + (sp - 80)) with (sp - 48) by lia.
           replace (40 + (sp - 80)) with (sp - 40) by lia. replace (48 + (sp - 80)) with (sp - 32) by lia.
           replace (56 + (sp - 80)) with (sp - 24) by lia. replace (64 + (sp - 80)) with (sp - 16) by lia.
           split. lia.
           repeat (split; [assumption|]).
           left. exists (l + (m >> 1)). split. lia. split. exact BC1. reflexivity.
        -- (* positive: continue right of mid *)
           apply N.eqb_eq in BC0. apply N.eqb_neq in BC1.
           assert (CP: cpos (cval C key base size (l + (m >> 1)))).
             unfold cval. rewrite <- Q0. split. exact BC1. apply bit31_pos. exact BC0.
           exists (l + (m >> 1) + 1), (m - 1 - (m >> 1)).
           split. lia. split.
           intros SO. destruct (PT SO) as (PL & PU). split.
             intros j J. destruct (N.lt_ge_cases j l) as [JL|JL]. apply PL; exact JL.
             apply (proj1 (SO j (l + (m >> 1)) ltac:(lia) ltac:(lia))). exact CP.
             intros j J1 J2. apply PU; lia.
           do 3 (split; [assumption|]).
           split. rewrite (msub_small 64 m 1), (msub_small 64 (m - 1) (m >> 1)); lia.
           split. apply bs_elt_succ.
           repeat (split; [first [assumption | reflexivity]|]). exact FR'.
        -- (* negative: continue left of mid *)
           apply N.eqb_neq in BC0.
           assert (CN: cneg (cval C key base size (l + (m >> 1)))).
             unfold cval, cneg. rewrite <- Q0. apply bit31_neg. exact BC0.
           exists l, (m >> 1).
           split. lia. split.
           intros SO. destruct (PT SO) as (PL & PU). split. exact PL.
             intros j J1 J2. destruct (N.lt_ge_cases j (l + m)) as [JM|JM].
             apply (proj2 (SO (l + (m >> 1)) j J1 J2)). exact CN.
             apply PU; lia.
           do 3 (split; [assumption|]).
           split. reflexivity.
           repeat (split; [first [assumption | reflexivity]|]). exact FR'.
Qed.

