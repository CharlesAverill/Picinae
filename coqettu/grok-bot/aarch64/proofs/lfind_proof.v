(* lfind -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls the
   caller-supplied comparator through blr x24)

   SEMANTICS
   ---------
   musl src/search/lsearch.c:
       void *lfind(const void *key, const void *base, size_t *nelp,
                   size_t width, int ( *compar)(const void *, const void * ))
       { char ( *p)[width] = (void * )base; size_t n = *nelp; size_t i;
         for (i = 0; i < n; i++)
           if (compar(key, p[i]) == 0) return p[i];
         return 0; }
   compiled to: save x29/x30 and x19..x25 in an 80-byte frame; x19 = base,
   x20 = i = 0, x22 = *nelp, x23 = key, x24 = compar, x25 = width; loop head
   0x151528: cmp x20,x22; b.eq -> return 0; x21 = x19; x1 = x19; x0 = key;
   blr x24; cbnz w0 -> (x19 += x25; x20 += 1; loop) else return x21; restore
   the frame and ret.

   SPECIFICATION (man 3 lfind, Linux man-pages 6.9.1)
   --------------------------------------------------
     lfind() and lsearch() perform a linear search for key in the array
     base which has *nmemb elements of size bytes each.  The comparison
     function referenced by compar is expected to have two arguments which
     point to the key object and to an array member, in that order, and
     which returns zero if the key object matches the array member, and
     nonzero otherwise.
     RETURN VALUE: lfind() returns a pointer to a matching member of the
     array, or NULL if no match is found.

   THE COMPARATOR (HYPOTHESIS, NOT AN AXIOM)
   -----------------------------------------
   compar is arbitrary code inside the whole program prog, so the theorem
   is stated for any prog containing lfind (P: prog_subset lfind_armv8 prog)
   and any comparator address cmp and comparison function C : N -> N -> N
   that satisfy lf_cmp_contract prog cmp C (lfind_defs.v): every run of prog
   entered at cmp with X30 = 0x151540 that returns to 0x151540 does so with
   SP and X19..X25 as on entry, memory at or above its entry SP unchanged, and
   the low 32 bits of X0 equal to C X0 X1 (the key and element pointers it was
   called with); it never reaches lfind's entry, loop head or RET (no
   re-entry into lfind).  This is the AAPCS64 callee contract plus "returns
   C key elt"; C is any function, so the theorem covers every comparator
   meeting it.  Lifting/stepping inside the abstract prog uses
   lib/GrokAbsProg.v (effinv_sub, getpre_tot, getpost_tot, sub_step).

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            lfind at 0x514ec (ELF vaddr); 0x1514ec in Ghidra (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/lfind_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = key, X1 = base, X2 = nelp, X3 = size (width), X4 = cmp;
            SP = sp; X30 = raddr; X19..X25, X29 = their values on entry;
            memory mem with n = mem Ⓠ[nelp];
            80 <= sp; nelp + 8 <= sp - 80 or sp <= nelp (the count is not in
            lfind's own frame); nelp + 8 <= 2^64.
   Output:  If the RET (0x151564) is reached (lf_post): SP = sp, X30 = raddr,
            X29 and X19..X25 are restored, and for some i <= n no element
            j < i matches (C key elt_j <> 0) and either i < n, C key elt_i = 0
            and X0 = elt_i, or i = n and X0 = 0, where
            elt_j = (base + j * size) mod 2^64 (lf_elt).
            Partial correctness only.
 *)
From Stdlib Require Import Utf8 NArith Lia.
From Stdlib Require Import FunctionalExtensionality.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset GrokCommon GrokStep GrokFrame GrokDisj GrokAbsProg.
From Grok.lifted Require lfind_armv8.
From Grok.proofs Require Import lfind_defs.
Import ARM8Notations.
Open Scope N.

Lemma lf_invs0_eq: ∀ C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x29 s0 prog,
  make_invs 0 prog (lf_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x29 s0) =
  make_invs 0 prog (cmp_invs C s0).
Proof.
  intros. extensionality tt. destruct tt as [|[[a|i] s1] t0]; try reflexivity.
  unfold make_invs. destruct (prog s1 a); [|reflexivity].
  destruct a as [|q]; [reflexivity|].
  do 21 (destruct q as [q|q|]; try reflexivity).
Qed.

Lemma lf_exits0_eq: ∀ C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x29 s0 prog,
  make_exits 0 prog (lf_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x29 s0) =
  make_exits 0 prog (cmp_invs C s0).
Proof.
  intros. extensionality tt. destruct tt as [|[[a|i] s1] t0]; try reflexivity.
  unfold make_exits. destruct (prog s1 a); [|reflexivity].
  destruct a as [|q]; [reflexivity|].
  do 21 (destruct q as [q|q|]; try reflexivity).
Qed.

Lemma lf_sf: ∀ C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x29 s0 s0',
  same_invset_family (lf_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x29 s0)
                     (lf_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x29 s0').
Proof. intros. reflexivity. Qed.

Lemma lf_frame_keep: ∀ sp raddr x19 x20 x21 x22 x23 x24 x25 x29 m m',
  80 <= sp -> sp < 2^64 ->
  (∀ a len, sp - 80 <= a -> a + len <= 2^64 -> getmem 64 LittleE len m' a = getmem 64 LittleE len m a) ->
  lf_frame sp raddr x19 x20 x21 x22 x23 x24 x25 x29 m -> lf_frame sp raddr x19 x20 x21 x22 x23 x24 x25 x29 m'.
Proof.
  intros sp raddr x19 x20 x21 x22 x23 x24 x25 x29 m m' S80 SB H F. unfold lf_frame in *.
  change (2^64) with 18446744073709551616 in *.
  rewrite !H by lia. exact F.
Qed.

Lemma lf_elt_succ: ∀ base size i, (lf_elt base size i + size) mod 2^64 = lf_elt base size (i + 1).
Proof.
  intros. unfold lf_elt. rewrite add_mod_l. f_equal. lia.
Qed.

Theorem lfind_partial_correctness:
  ∀ prog cmp C s sp mem raddr key base nelp size n x19 x20 x21 x22 x23 x24 x25 x29 t xs'
    (P: prog_subset lfind_armv8.lfind_armv8 prog)
    (CMP: lf_cmp_contract prog cmp C)
    (ENTRY: startof t xs' = (Addr 0x1514ec, s)) (MDL: models arm8typctx s)
    (X0: s R_X0 = key) (X1: s R_X1 = base) (X2: s R_X2 = nelp) (X3: s R_X3 = size) (X4: s R_X4 = cmp)
    (MEM: s V_MEM64 = mem) (SP: s R_SP = sp) (X30: s R_X30 = raddr) (X29: s R_X29 = x29)
    (X19: s R_X19 = x19) (X20: s R_X20 = x20) (X21: s R_X21 = x21) (X22: s R_X22 = x22)
    (X23: s R_X23 = x23) (X24: s R_X24 = x24) (X25: s R_X25 = x25)
    (NV: mem Ⓠ[nelp] = n) (S80: 80 <= sp) (NL: nelp + 8 <= sp - 80 \/ sp <= nelp) (NB: nelp + 8 <= 2^64),
  satisfies_all prog
    (make_invs 1 prog (lf_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x29 s))
    (make_exits 1 prog (lf_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x29 s))
    (xs'::t).
Proof.
  intros.
  apply prove_invs.
  - simpl. rewrite ENTRY. sub_here P.
    pose proof (reg64_lt s R_X1 MDL eq_refl) as BB. rewrite X1 in BB. pose proof (reg64_lt s R_SP MDL eq_refl) as BSP. pose proof (reg64_lt s R_X30 MDL eq_refl) as B30.
    pose proof (reg64_lt s R_X29 MDL eq_refl) as B29. pose proof (reg64_lt s R_X19 MDL eq_refl) as B19.
    pose proof (reg64_lt s R_X20 MDL eq_refl) as B20. pose proof (reg64_lt s R_X21 MDL eq_refl) as B21.
    pose proof (reg64_lt s R_X22 MDL eq_refl) as B22. pose proof (reg64_lt s R_X23 MDL eq_refl) as B23.
    pose proof (reg64_lt s R_X24 MDL eq_refl) as B24. pose proof (reg64_lt s R_X25 MDL eq_refl) as B25.
    rewrite SP in BSP; rewrite X30 in B30; rewrite X29 in B29; rewrite X19 in B19; rewrite X20 in B20;
    rewrite X21 in B21; rewrite X22 in B22; rewrite X23 in B23; rewrite X24 in B24; rewrite X25 in B25.
    clear - X0 X1 X2 X3 X4 MEM SP X30 X29 X19 X20 X21 X22 X23 X24 X25 NV S80 NL NB BB BSP B30 B29 B19 B20 B21 B22 B23 B24 B25.
    repeat split; try assumption; lia.
  - intros. apply getpre_tot in PRE. clear - P CMP PRE.
    destruct_inv 64 PRE.
    + destruct PRE as (X0 & X1 & X2 & X3 & X4 & MEM & SP & X30 & X29 & X19 & X20 & X21 & X22 & X23 & X24 & X25 &
                       BB & NV & S80 & SB & NL & NB & B30 & B29 & B19 & B20 & B21 & B22 & B23 & B24 & B25).
      repeat sub_step P.
      assert (NB64: n < 2^64) by (rewrite <- NV; apply qword_lt64).
      change (2^64) with 18446744073709551616 in *.
      rewrite (msub_small 64 sp 80), (msub_small 64 sp 72), (msub_small 64 sp 64), (msub_small 64 sp 56),
              (msub_small 64 sp 48), (msub_small 64 sp 40), (msub_small 64 sp 32), (msub_small 64 sp 24),
              (msub_small 64 sp 16) by (change (2^64) with 18446744073709551616; lia).
      exists 0. split. lia. split. intros j J; lia. split. unfold lf_bounds; lia.
      split. reflexivity. split. unfold lf_elt; rewrite N.add_0_r; symmetry; apply N.mod_small; exact BB.
      split. rewrite !getmem_setmem_disj by lia. exact NV.
      split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
      unfold lf_frame. repeat split; memsimp2; first [reflexivity | apply N.mod_small; assumption].
    + destruct PRE as (i & IN & SK & BD & R20 & R19 & R22 & R23 & R24 & R25 & RSP & FR).
      destruct BD as (S80 & SB & NB64).
      repeat sub_step P.
      (* i = n: return 0 *)
      assert (IE: i = n) by (rewrite !N.mod_small in BC by lia; apply N.eqb_eq; exact BC).
      rewrite IE in SK. unfold lf_frame in FR. destruct FR as (F29 & F30 & F19 & F20 & F21 & F22 & F23 & F24 & F25).
      change (2^64) with 18446744073709551616 in *.
      replace (8 + (sp - 80)) with (sp - 72) by lia. replace (16 + (sp - 80)) with (sp - 64) by lia.
      replace (24 + (sp - 80)) with (sp - 56) by lia. replace (32 + (sp - 80)) with (sp - 48) by lia.
      replace (40 + (sp - 80)) with (sp - 40) by lia. replace (48 + (sp - 80)) with (sp - 32) by lia.
      replace (56 + (sp - 80)) with (sp - 24) by lia. replace (64 + (sp - 80)) with (sp - 16) by lia.
      split. replace (80 + (sp - 80)) with sp by lia. first [reflexivity | apply N.mod_small; exact SB].
      repeat (split; [assumption|]).
      exists n. split. lia. split. exact SK. right. split; reflexivity.
      (* i < n: call the comparator *)
      assert (IL: i < n) by (rewrite !N.mod_small in BC by lia; apply N.eqb_neq in BC; lia).
      match goal with |- nextinv _ _ _ _ ((Addr _, ?st) :: _) => set (s2 := st) end.
      eapply (perform_call 0 1 eq_refl _ (lf_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x29 s2)).
      * intros. rewrite lf_invs0_eq, lf_exits0_eq. apply CMP. exact ENTRY. reflexivity.
      * apply lf_sf.
      * intros a' s' t2 ENT XP UT PRE. apply getpost_tot in PRE.
        destruct_inv 64 PRE.
        destruct PRE as (QSP & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q0 & QM).
        change (s2 R_SP) with (s1 R_SP) in *. rewrite RSP in *. change (s2 R_X19) with (lf_elt base size i) in *.
        change (s2 R_X20) with i in *. change (s2 R_X21) with (lf_elt base size i) in *.
        change (s2 R_X22) with n in *. change (s2 R_X23) with key in *. change (s2 R_X24) with cmp in *.
        change (s2 R_X25) with (s1 R_X25) in *. rewrite R25 in *. change (s2 R_X0) with key in *. change (s2 R_X1) with (lf_elt base size i) in *.
        change (s2 V_MEM64) with (s1 V_MEM64) in *.
        pose proof (lf_frame_keep _ _ _ _ _ _ _ _ _ _ _ _ S80 SB QM FR) as FR'.
        clear QM FR. clearbody s2.
        repeat sub_step P.
        -- (* no match: next element *)
           rewrite N.shiftr_0_r, Q0 in BC0. apply Bool.negb_true_iff, N.eqb_neq in BC0.
           exists (i + 1). split. lia. split.
           intros j J. destruct (N.eq_dec j i) as [->|NE]; [exact BC0 | apply SK; lia].
           split. unfold lf_bounds; lia.
           split. rewrite N.add_comm. apply N.mod_small. lia.
           split. apply lf_elt_succ.
           repeat (split; [first [assumption | reflexivity]|]). exact FR'.
        -- (* match: return element i *)
           rewrite N.shiftr_0_r, Q0 in BC0. apply Bool.negb_false_iff, N.eqb_eq in BC0.
           unfold lf_frame in FR'. destruct FR' as (F29 & F30 & F19 & F20 & F21 & F22 & F23 & F24 & F25).
           change (2^64) with 18446744073709551616 in *.
           replace (8 + (sp - 80)) with (sp - 72) by lia. replace (16 + (sp - 80)) with (sp - 64) by lia.
           replace (24 + (sp - 80)) with (sp - 56) by lia. replace (32 + (sp - 80)) with (sp - 48) by lia.
           replace (40 + (sp - 80)) with (sp - 40) by lia. replace (48 + (sp - 80)) with (sp - 32) by lia.
           replace (56 + (sp - 80)) with (sp - 24) by lia. replace (64 + (sp - 80)) with (sp - 16) by lia.
           split. lia.
           repeat (split; [assumption|]).
           exists i. split. lia. split. exact SK. left. split. exact IL. split. exact BC0. reflexivity.
Qed.

