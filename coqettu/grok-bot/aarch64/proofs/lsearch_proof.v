(* lsearch -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls the
   caller-supplied comparator through blr x24; tail-calls memcpy)

   SEMANTICS
   ---------
   musl src/search/lsearch.c:
       void *lsearch(const void *key, void *base, size_t *nelp, size_t width,
                     int ( *compar)(const void *, const void * ))
       { char ( *p)[width] = base; size_t n = *nelp; size_t i;
         for (i = 0; i < n; i++)
           if (compar(key, p[i]) == 0) return p[i];
         *nelp = n+1;
         return memcpy(p[n], key, width); }
   compiled to: save x29/x30 and x19..x26 in an 80-byte frame; x19 = i = 0,
   x20 = p[i] = base, x21 = width, x22 = key, x23 = *nelp, x24 = compar,
   x25 = nelp, x26 = base; loop head 0x15148c: cmp x19,x23; b.eq -> append;
   x1 = x20; x0 = key; blr x24; cbnz w0 -> (x20 += x21; x19 += 1; loop)
   else x0 = x20, restore the frame and ret (0x1514bc).  Append path
   0x1514c0: *nelp = i+1; x2 = width; x0 = base + width*i; x1 = key;
   restore the frame; b memcpy (0x1514e8, tail call to 0x118270).

   SPECIFICATION (man 3 lsearch, Linux man-pages 6.9.1)
   ----------------------------------------------------
     lfind() and lsearch() perform a linear search for key in the array
     base which has *nmemb elements of size bytes each.  The comparison
     function referenced by compar is expected to have two arguments which
     point to the key object and to an array member, in that order, and
     which returns zero if the key object matches the array member, and
     nonzero otherwise.
     lsearch() is similar to lfind(), but if key is not found, it is added
     to the end of the array, and *nmemb is incremented.
     RETURN VALUE: lsearch() returns a pointer to a matching member of the
     array, or to the newly added member if no match is found.

   THE COMPARATOR (HYPOTHESIS, NOT AN AXIOM)
   -----------------------------------------
   compar is arbitrary code inside the whole program prog, so the theorem
   is stated for any prog containing lsearch (P: prog_subset lsearch_armv8
   prog) and any comparator address cmp and comparison function
   C : N -> N -> N satisfying ls_cmp_contract prog cmp C (lsearch_defs.v):
   every run of prog entered at cmp with X30 = 0x1514a0 that returns to
   0x1514a0 does so with SP and X19..X26 as on entry, memory at or above its
   entry SP unchanged, and the low 32 bits of X0 equal to C X0 X1 (the key and
   element pointers it was called with); it never reaches lsearch's entry,
   loop head, RET or tail-call instruction (no re-entry into lsearch).
   This is the AAPCS64 callee contract plus "returns C key elt".

   THE TAIL CALL TO memcpy
   -----------------------
   The not-found path ends in `b memcpy`.  The theorem's exit for that path is
   the branch instruction 0x1514e8 itself (before it executes): there lsearch's
   frame is fully restored (SP, X29, X30, X19..X26 as on entry), X0 = p[n],
   X1 = key, X2 = width and memory is some m0 with *nelp := n+1 stored on top,
   i.e. exactly the state of a fresh call memcpy(p[n], key, width) that will
   return to lsearch's caller.  What memcpy then does is memcpy_proof.v's
   theorem (n <= 128: overlap allowed; n > 128: disjoint buffers).  m0 is
   existential because the comparator may write memory below its SP.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            lsearch at 0x51448 (ELF vaddr); 0x151448 in Ghidra (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/lsearch_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = key, X1 = base, X2 = nelp, X3 = size (width), X4 = cmp;
            SP = sp; X30 = raddr; X19..X26, X29 = their values on entry;
            memory mem with n = mem Ⓠ[nelp];
            80 <= sp; nelp + 8 <= sp - 80 or sp <= nelp (the count is not in
            lsearch's own frame); nelp + 8 <= 2^64.
   Output:  elt_j = (base + j * size) mod 2^64 (ls_elt).
            RET 0x1514bc (ls_post_found): SP = sp, X30 = raddr, X29 and
            X19..X26 restored; for some i < n no element j < i matches
            (C key elt_j <> 0), C key elt_i = 0 and X0 = elt_i.
            Tail call 0x1514e8 (ls_post_append): registers restored as above;
            no element j < n matches; X0 = elt_n, X1 = key, X2 = size; memory
            = m0 [Ⓠ nelp := (n+1) mod 2^64] for some m0.
            Partial correctness only.
 *)
From Stdlib Require Import Utf8 NArith Lia.
From Stdlib Require Import FunctionalExtensionality.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset GrokCommon GrokStep GrokFrame GrokDisj GrokAbsProg.
From Grok.lifted Require lsearch_armv8.
From Grok.proofs Require Import lsearch_defs.
Import ARM8Notations.
Open Scope N.

Lemma ls_invs0_eq: ∀ C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x26 x29 s0 prog,
  make_invs 0 prog (ls_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x26 x29 s0) =
  make_invs 0 prog (ls_cmp_invs C s0).
Proof.
  intros. extensionality tt. destruct tt as [|[[a|i] s1] t0]; try reflexivity.
  unfold make_invs. destruct (prog s1 a); [|reflexivity].
  destruct a as [|q]; [reflexivity|].
  do 21 (destruct q as [q|q|]; try reflexivity).
Qed.

Lemma ls_exits0_eq: ∀ C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x26 x29 s0 prog,
  make_exits 0 prog (ls_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x26 x29 s0) =
  make_exits 0 prog (ls_cmp_invs C s0).
Proof.
  intros. extensionality tt. destruct tt as [|[[a|i] s1] t0]; try reflexivity.
  unfold make_exits. destruct (prog s1 a); [|reflexivity].
  destruct a as [|q]; [reflexivity|].
  do 21 (destruct q as [q|q|]; try reflexivity).
Qed.

Lemma ls_sf: ∀ C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x26 x29 s0 s0',
  same_invset_family (ls_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x26 x29 s0)
                     (ls_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x26 x29 s0').
Proof. intros. reflexivity. Qed.

Lemma ls_frame_keep: ∀ sp raddr x19 x20 x21 x22 x23 x24 x25 x26 x29 m m',
  80 <= sp -> sp < 2^64 ->
  (∀ a len, sp - 80 <= a -> a + len <= 2^64 -> getmem 64 LittleE len m' a = getmem 64 LittleE len m a) ->
  ls_frame sp raddr x19 x20 x21 x22 x23 x24 x25 x26 x29 m -> ls_frame sp raddr x19 x20 x21 x22 x23 x24 x25 x26 x29 m'.
Proof.
  intros sp raddr x19 x20 x21 x22 x23 x24 x25 x26 x29 m m' S80 SB H F. unfold ls_frame in *.
  change (2^64) with 18446744073709551616 in *.
  rewrite !H by lia. exact F.
Qed.

Lemma ls_elt_succ: ∀ base size i, (ls_elt base size i + size) mod 2^64 = ls_elt base size (i + 1).
Proof.
  intros. unfold ls_elt. rewrite add_mod_l. f_equal. lia.
Qed.

Theorem lsearch_partial_correctness:
  ∀ prog cmp C s sp mem raddr key base nelp size n x19 x20 x21 x22 x23 x24 x25 x26 x29 t xs'
    (P: prog_subset lsearch_armv8.lsearch_armv8 prog)
    (CMP: ls_cmp_contract prog cmp C)
    (ENTRY: startof t xs' = (Addr 0x151448, s)) (MDL: models arm8typctx s)
    (X0: s R_X0 = key) (X1: s R_X1 = base) (X2: s R_X2 = nelp) (X3: s R_X3 = size) (X4: s R_X4 = cmp)
    (MEM: s V_MEM64 = mem) (SP: s R_SP = sp) (X30: s R_X30 = raddr) (X29: s R_X29 = x29)
    (X19: s R_X19 = x19) (X20: s R_X20 = x20) (X21: s R_X21 = x21) (X22: s R_X22 = x22)
    (X23: s R_X23 = x23) (X24: s R_X24 = x24) (X25: s R_X25 = x25) (X26: s R_X26 = x26)
    (NV: mem Ⓠ[nelp] = n) (S80: 80 <= sp) (NL: nelp + 8 <= sp - 80 \/ sp <= nelp) (NB: nelp + 8 <= 2^64),
  satisfies_all prog
    (make_invs 1 prog (ls_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x26 x29 s))
    (make_exits 1 prog (ls_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x26 x29 s))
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
    pose proof (reg64_lt s R_X26 MDL eq_refl) as B26.
    rewrite SP in BSP; rewrite X30 in B30; rewrite X29 in B29; rewrite X19 in B19; rewrite X20 in B20;
    rewrite X21 in B21; rewrite X22 in B22; rewrite X23 in B23; rewrite X24 in B24; rewrite X25 in B25; rewrite X26 in B26.
    clear - X0 X1 X2 X3 X4 MEM SP X30 X29 X19 X20 X21 X22 X23 X24 X25 X26 NV S80 NL NB BB BSP B30 B29 B19 B20 B21 B22 B23 B24 B25 B26.
    repeat split; try assumption; lia.
  - intros. apply getpre_tot in PRE. clear - P CMP PRE.
    destruct_inv 64 PRE.
    + destruct PRE as (X0 & X1 & X2 & X3 & X4 & MEM & SP & X30 & X29 & X19 & X20 & X21 & X22 & X23 & X24 & X25 & X26 &
                       BB & NV & S80 & SB & NL & NB & B30 & B29 & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26).
      repeat sub_step P.
      assert (NB64: n < 2^64) by (rewrite <- NV; apply qword_lt64).
      change (2^64) with 18446744073709551616 in *.
      rewrite (msub_small 64 sp 80), (msub_small 64 sp 72), (msub_small 64 sp 64), (msub_small 64 sp 56),
              (msub_small 64 sp 48), (msub_small 64 sp 40), (msub_small 64 sp 32), (msub_small 64 sp 24),
              (msub_small 64 sp 16), (msub_small 64 sp 8) by (change (2^64) with 18446744073709551616; lia).
      exists 0. split. lia. split. intros j J; lia. split. unfold ls_bounds; lia.
      split. reflexivity. split. unfold ls_elt; rewrite N.add_0_r; symmetry; apply N.mod_small; exact BB.
      split. reflexivity. split. reflexivity. split. rewrite !getmem_setmem_disj by lia. exact NV.
      repeat (split; [reflexivity|]).
      unfold ls_frame. repeat split; memsimp2; first [reflexivity | apply N.mod_small; assumption].
    + destruct PRE as (i & IN & SK & BD & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & RSP & FR).
      destruct BD as (S80 & SB & NB64 & NL & NB).
      repeat sub_step P.
      (* i = n: append, then tail-call memcpy *)
      assert (IE: i = n) by (rewrite !N.mod_small in BC by lia; apply N.eqb_eq; exact BC).
      rewrite IE in *. unfold ls_frame in FR. destruct FR as (F29 & F30 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26).
      split.
      { unfold ls_restored.
        repeat first [rewrite update_updated | rewrite update_frame; [|discriminate 1]].
        change (2^64) with 18446744073709551616 in *.
        replace (8 + (sp - 80)) with (sp - 72) by lia. replace (16 + (sp - 80)) with (sp - 64) by lia.
        replace (24 + (sp - 80)) with (sp - 56) by lia. replace (32 + (sp - 80)) with (sp - 48) by lia.
        replace (40 + (sp - 80)) with (sp - 40) by lia. replace (48 + (sp - 80)) with (sp - 32) by lia.
        replace (56 + (sp - 80)) with (sp - 24) by lia. replace (64 + (sp - 80)) with (sp - 16) by lia.
        replace (72 + (sp - 80)) with (sp - 8) by lia. replace (80 + (sp - 80)) with sp by lia.
        rewrite !getmem_setmem_disj by lia.
        repeat split; assumption. }
      split. exact SK.
      split. unfold ls_elt. f_equal. lia.
      split. reflexivity. split. reflexivity.
      exists (s1 V_MEM64). rewrite <- (setmem_mod_r _ _ 8 (s1 V_MEM64) nelp (1 + n)).
      reflexivity.
      (* i < n: call the comparator *)
      assert (IL: i < n) by (rewrite !N.mod_small in BC by lia; apply N.eqb_neq in BC; lia).
      match goal with |- nextinv _ _ _ _ ((Addr _, ?st) :: _) => set (s2 := st) end.
      eapply (perform_call 0 1 eq_refl _ (ls_invs C sp mem raddr key base nelp size cmp n x19 x20 x21 x22 x23 x24 x25 x26 x29 s2)).
      * intros. rewrite ls_invs0_eq, ls_exits0_eq. apply CMP. exact ENTRY. reflexivity.
      * apply ls_sf.
      * intros a' s' t2 ENT XP UT PRE. apply getpost_tot in PRE.
        destruct_inv 64 PRE.
        destruct PRE as (QSP & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q26 & Q0 & QM).
        change (s2 R_SP) with (s1 R_SP) in *. rewrite RSP in *.
        change (s2 R_X19) with i in *. change (s2 R_X20) with (ls_elt base size i) in *.
        change (s2 R_X21) with (s1 R_X21) in *. rewrite R21 in *.
        change (s2 R_X22) with key in *. change (s2 R_X23) with n in *. change (s2 R_X24) with cmp in *.
        change (s2 R_X25) with (s1 R_X25) in *. rewrite R25 in *.
        change (s2 R_X26) with (s1 R_X26) in *. rewrite R26 in *.
        change (s2 R_X0) with key in *. change (s2 R_X1) with (ls_elt base size i) in *.
        change (s2 V_MEM64) with (s1 V_MEM64) in *.
        pose proof (ls_frame_keep _ _ _ _ _ _ _ _ _ _ _ _ _ S80 SB QM FR) as FR'.
        clear QM FR. clearbody s2.
        repeat sub_step P.
        -- (* no match: next element *)
           rewrite N.shiftr_0_r, Q0 in BC0. apply Bool.negb_true_iff, N.eqb_neq in BC0.
           exists (i + 1). split. lia. split.
           intros j J. destruct (N.eq_dec j i) as [->|NE]; [exact BC0 | apply SK; lia].
           split. unfold ls_bounds; lia.
           split. first [rewrite N.add_comm; apply N.mod_small; lia | apply N.mod_small; lia].
           split. apply ls_elt_succ.
           repeat (split; [first [assumption | reflexivity]|]). exact FR'.
        -- (* match: return element i *)
           rewrite N.shiftr_0_r, Q0 in BC0. apply Bool.negb_false_iff, N.eqb_eq in BC0.
           unfold ls_frame in FR'. destruct FR' as (F29 & F30 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26).
           unfold ls_post_found, ls_restored.
           repeat first [rewrite update_updated | rewrite update_frame; [|discriminate 1]].
           change (2^64) with 18446744073709551616 in *.
           replace (8 + (sp - 80)) with (sp - 72) by lia. replace (16 + (sp - 80)) with (sp - 64) by lia.
           replace (24 + (sp - 80)) with (sp - 56) by lia. replace (32 + (sp - 80)) with (sp - 48) by lia.
           replace (40 + (sp - 80)) with (sp - 40) by lia. replace (48 + (sp - 80)) with (sp - 32) by lia.
           replace (56 + (sp - 80)) with (sp - 24) by lia. replace (64 + (sp - 80)) with (sp - 16) by lia.
           replace (72 + (sp - 80)) with (sp - 8) by lia.
           split. split. first [lia | replace (80 + (sp - 80)) with sp by lia; reflexivity].
           repeat (split; [assumption|]). assumption.
           exists i. split. exact IL. split. exact SK. split. exact BC0. reflexivity.
Qed.

