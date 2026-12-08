(* strdup -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls strlen
   and malloc; tail-calls memcpy)

   SEMANTICS
   ---------
   musl src/string/strdup.c:
       char *strdup(const char *s)
       { size_t l = strlen(s);
         char *d = malloc(l+1);
         if (!d) return NULL;
         return memcpy(d, s, l+1); }
   compiled to: 48-byte frame (x29, x30 at sp-48, x19 at sp-32); x19 = s;
   bl strlen (0x15efa8); x2 = x0 + 1 stored at sp-8; bl malloc (0x1135d0);
   cbz x0 -> restore, ret (0x15ede4); else x2 = l+1, x1 = x19, restore,
   b memcpy (0x15edd8, tail call to 0x118270).

   SPECIFICATION (man 3 strdup, Linux man-pages 6.9.1)
   ---------------------------------------------------
     The strdup() function returns a pointer to a new string which is a
     duplicate of the string s.  Memory for the new string is obtained with
     malloc(3), and can be freed with free(3).
     RETURN VALUE: On success, the strdup() function returns a pointer to the
     duplicated string.  It returns NULL if insufficient memory was available.

   CALLEES
   -------
   strlen is proved code: its proof is replayed at level 0 of strdup's
   invariant family (dup_strlen.v, strlen_in_strdup), with X19 = s added.
   malloc is NOT verified; it is a theorem HYPOTHESIS (never an axiom),
   dup_malloc_contract prog q ql (strdup_defs.v), stated for this string:
   every run of prog entered at 0x1135d0 with X30 = 0x15edc4 that returns to
   0x15edc4 does so with SP and X19 as on entry, memory at or above its entry
   SP unchanged, the string bytes q .. q+ql unchanged, and X0 either 0 or a
   block p with p + size <= 2^64 not overlapping the string (size = X0 on
   entry); it never reaches strdup's or strlen's code points (mal_invs).

   THE TAIL CALL TO memcpy
   -----------------------
   The success exit is the branch 0x15edd8 itself (before it executes):
   strdup's frame is restored (SP, X29, X30, X19 as on entry), X0 = p <> 0,
   X1 = q, X2 = ql + 1, the destination block fits and does not overlap the
   string, and the string bytes are unchanged (dup_tail): the state of a
   fresh call memcpy(p, q, ql + 1) returning to strdup's caller.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            strdup at 0x5eda0 (ELF vaddr); 0x15eda0 in Ghidra (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/strdup_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = q (the string), SP = sp, X30 = raddr, X29 = x29, X19 = x19,
            memory mem; the string has length ql (bytes q .. q+ql-1 non-zero,
            byte q+ql zero); 48 <= sp; the string with its terminator does not
            overlap strdup's frame [sp-48, sp); q + ql < 2^64.
   Output:  RET 0x15ede4 (dup_null): SP = sp, X30 = raddr, X29 = x29,
            X19 = x19, X0 = 0 (malloc failed).
            Tail call 0x15edd8 (dup_tail): as above.
            Partial correctness only.
 *)

(* see header above *)
From Stdlib Require Import Utf8 NArith Lia Bool.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokDisj GrokAbsProg.
From Grok.lifted Require strlen_armv8.
From Grok.lifted Require strdup_armv8.
From Grok.proofs Require Import strdup_defs strdup_strlen.
Import ARM8Notations.
Open Scope N.

Theorem strdup_partial_correctness:
  ∀ prog s sp mem raddr x19 x29 q ql t xs'
    (P1: prog_subset strdup_armv8.strdup_armv8 prog) (P0: prog_subset strlen_armv8.strlen_armv8 prog)
    (MALLOC: dup_malloc_contract prog q ql)
    (ENTRY: startof t xs' = (Addr 0x15eda0, s)) (MDL: models arm8typctx s)
    (X0: s R_X0 = q) (MEM: s V_MEM64 = mem) (SP: s R_SP = sp) (X30: s R_X30 = raddr)
    (X29: s R_X29 = x29) (X19: s R_X19 = x19)
    (QN: nilfree mem q ql) (QZ: mem Ⓑ[q + ql] = 0)
    (S48: 48 <= sp) (QS: q + ql + 1 <= sp - 48 \/ sp <= q) (QB: q + ql < 2^64),
  satisfies_all prog (make_invs 1 prog (dup_invs sp mem raddr x19 x29 q ql 0 mem (fun _ => False)))
                     (make_exits 1 prog (dup_invs sp mem raddr x19 x29 q ql 0 mem (fun _ => False))) (xs'::t).
Proof.
  intros.
  pose proof (reg64_lt s R_SP MDL eq_refl) as SB. rewrite SP in SB.
  pose proof (reg64_lt s R_X30 MDL eq_refl) as B30. rewrite X30 in B30.
  pose proof (reg64_lt s R_X29 MDL eq_refl) as B29. rewrite X29 in B29.
  pose proof (reg64_lt s R_X19 MDL eq_refl) as B19. rewrite X19 in B19.
  apply prove_invs.
  - simpl. match goal with |- nextinv _ _ _ _ (?x1 :: nil) => replace x1 with (Addr 0x15eda0, s) by (symmetry; exact ENTRY) end. sub_here P1. repeat split; assumption.
  - intros. apply getpre_tot in PRE.
    clear - P1 P0 MALLOC PRE QN QZ S48 QS QB SB B30 B29 B19.
    destruct_inv 64 PRE.
    destruct PRE as (X0 & MEM & SP & X30 & X29 & X19).
    do 5 sub_step P1.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?st) :: _) => set (s2 := st) end.
    eapply (perform_call 0 1 eq_refl _ (dup_invs sp mem raddr x19 x29 q ql (s2 R_SP) (s2 V_MEM64) (fun _ => False))).
    + intros. eapply strlen_in_strdup; [exact P0 | exact ENTRY | lia | ..]; reflexivity.
    + apply dup_sf2.
    + intros a' s' t2 ENT XP UT PRE. apply getpost_tot in PRE.
      destruct_inv 64 PRE.
      destruct PRE as (k & K64 & RX0 & NF & Z & MEM' & SP' & X30' & X19').
      assert (M2: s2 V_MEM64 = mem [Ⓠ sp ⊖ 48 := x29] [Ⓠ sp ⊖ 40 := raddr] [Ⓠ sp ⊖ 32 := x19]) by reflexivity.
      assert (SP2: s2 R_SP = sp ⊖ 48) by reflexivity.
      rewrite SP2 in SP'.
      rewrite ?(msub_small 64 sp 48), ?(msub_small 64 sp 40), ?(msub_small 64 sp 32) in M2, SP' by L64d.
      assert (SM: ∀ i, i <= ql -> s2 V_MEM64 Ⓑ[q + i] = mem Ⓑ[q + i]).
      { intros i I. rewrite M2. memsimp2. reflexivity. }
      assert (KE: k = ql).
      { destruct (N.lt_trichotomy k ql) as [L|[E|L]]; [|exact E|].
        - exfalso. apply (QN k L). rewrite <- SM by lia. exact Z.
        - exfalso. apply (NF ql L). rewrite SM by lia. exact QZ. }
      subst k.
      sub_step P0.
      do 4 sub_step P1.
      match goal with |- nextinv _ _ _ _ ((Addr _, ?st) :: _) => set (s3 := st) end.
      assert (S3SP: s3 R_SP = sp - 48) by first [ (transitivity (sp ⊖ 48); [timeout 20 reflexivity | apply msub_small; L64d]) | timeout 20 exact (eq_refl (sp - 48)) ].
      assert (S3X19: s3 R_X19 = q) by (timeout 20 exact X19').
      assert (S3X0: s3 R_X0 = 1 + ql) by first [ (transitivity (1 ⊕ ql); [timeout 20 reflexivity | apply N.mod_small; L64d]) | timeout 20 exact (eq_refl (1 + ql)) ].
      assert (S3X30: s3 R_X30 = 0x15edc4) by (timeout 20 reflexivity).
      assert (S3M0: s3 V_MEM64 = s2 V_MEM64 [Ⓠ 40 + (sp - 48) := 1 + ql]) by reflexivity.
      assert (S3M: s3 V_MEM64 = mem [Ⓠ sp - 48 := x29] [Ⓠ sp - 40 := raddr] [Ⓠ sp - 32 := x19] [Ⓠ sp - 8 := 1 + ql]).
      { rewrite S3M0, M2, ?(msub_small 64 sp 40), ?(msub_small 64 sp 32) by L64d.
        replace (40 + (sp - 48)) with (sp - 8) by lia. reflexivity. }
      clearbody s3.
      eapply (perform_call 0 1 eq_refl _ (mal_invs q ql s3)).
      * intros. apply MALLOC. exact ENTRY. exact S3X30.
      * apply dup_sf.
      * intros a'' s'' t3 ENT2 XP2 UT2 PRE2. apply getpost_tot in PRE2.
        destruct_inv 64 PRE2.
        destruct PRE2 as (SP'' & X19'' & MF & MS & RES).
        rewrite S3SP in MF, SP''. rewrite S3M in MF, MS. rewrite S3X0 in RES. rewrite S3X19 in X19''.
        repeat sub_step P1.
        all: rewrite ?S3SP, ?S3X19 in *.
        -- (* malloc returned NULL: return NULL *)
           apply N.eqb_eq in BC.
           rewrite (MF (8 + (sp - 48)) 8), (MF (sp - 48) 8), (MF (16 + (sp - 48)) 8) by L64d.
           replace (8 + (sp - 48)) with (sp - 40) by lia. replace (16 + (sp - 48)) with (sp - 32) by lia.
           memsimp2.
           repeat match goal with |- _ /\ _ => split end.
           all: first [ assumption | reflexivity | lia | (replace (48 + (sp - 48)) with sp by lia; apply N.mod_small; assumption)
                      | (apply N.mod_small; assumption) ].
        -- (* tail call memcpy(p, q, ql + 1) *)
           apply N.eqb_neq in BC.
           destruct RES as [R0|(RB & RD)]; [contradiction|].
           rewrite (MF (8 + (sp - 48)) 8), (MF (sp - 48) 8), (MF (16 + (sp - 48)) 8), (MF (40 + (sp - 48)) 8) by L64d.
           replace (8 + (sp - 48)) with (sp - 40) by lia. replace (16 + (sp - 48)) with (sp - 32) by lia.
           replace (40 + (sp - 48)) with (sp - 8) by lia.
           memsimp2.
           repeat match goal with |- _ /\ _ => split end.
           all: first [ assumption | reflexivity | lia | (replace (48 + (sp - 48)) with sp by lia; apply N.mod_small; assumption)
                      | (apply N.mod_small; first [assumption | L64d]) | L64d
                      | (intros i I; rewrite MS by assumption; memsimp2; first [reflexivity | apply SM; assumption]) ].
Qed.
