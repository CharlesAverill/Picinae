(* strtok_r -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C
   (calls strspn and strcspn; strcspn calls memset)

   SEMANTICS
   ---------
   musl's src/string/strtok_r.c:
       char *strtok_r(char *restrict s, const char *restrict sep, char **restrict p) {
           if (!s && !(s = *p)) return NULL;
           s += strspn(s, sep);
           if (!*s) return *p = 0;
           *p = s + strcspn(s, sep);
           if ( **p) *( *p)++ = 0;
           else *p = 0;
           return s;
       }
   compiled as: 48-byte frame (stp x29,x30,[sp,#-48]!; x19,x20 at sp-32/-24,
   x21,x22 at sp-16/-8), x21 = the saveptr argument sv (x2); cbz x0 ->
   ldr x19,[sv], cbnz x19 -> join 0x15f874, else return 0 (memory untouched);
   join: bl strspn (0x15f2e8); x22 = s+K; ldrb w0,[x19,x0]; if zero
   str xzr,[sv] and return 0; else bl strcspn (0x15ecf0) on x22;
   ldrb w2,[x22,x0]; if zero str xzr,[sv]; else strb wzr,[end] and
   str (end+1),[sv]; return x22.  Both callee proofs (strspn_proof.v,
   strcspn_proof.v) are reused through lib/GrokCall.v
   (satisfies_all_transfer), carrying the caller's X19/X20/X21/X29 across
   strspn and X21 (sv) / X22 (token start) across strcspn with
   lib/GrokKeep.v (keepl).  Same structure as proofs/strtok_proof.v, with
   the static pointer replaced by *sv.  Restriction: strlen(sep) >= 2 (the
   strcspn bitmap path; strcspn's own restriction, as for strtok).

   SPECIFICATION (man 3 strtok_r, Linux man-pages 6.9.1)
   -----------------------------------------------------
     SYNOPSIS
            char *strtok_r(char *restrict str, const char *restrict delim,
                           char **restrict saveptr);
     DESCRIPTION
            The strtok_r() function is a reentrant version of strtok().  The
            saveptr argument is a pointer to a char * variable that is used
            internally by strtok_r() in order to maintain context between
            successive calls that parse the same string.
            On the first call to strtok_r(), str should point to the string to
            be parsed, and the value of *saveptr is ignored (but see NOTES).
            In subsequent calls, str should be NULL, and saveptr (and the
            buffer that it points to) should be unchanged since the previous
            call.
     (strtok: the string is broken into nonempty tokens separated by runs of
     bytes from delim; each token is terminated by overwriting the delimiter
     that ends it with a null byte; leading/trailing delimiters are ignored;
     NULL is returned when no more tokens are found.)
     RETURN VALUE
            The strtok() and strtok_r() functions return a pointer to the next
            token, or NULL if there are no more tokens.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            strtok_r at 0x5f858 (ELF vaddr); 0x15f858 in Ghidra (image base 0x100000);
            callees strspn 0x5f2e8 / 0x15f2e8, strcspn 0x5ecf0 / 0x15ecf0,
            memset 0x18400 / 0x118400
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun, with the local sleigh
            patch of ../ghidra_patches, which does not touch these instructions)
            + pcode2coq_headless.py, our copy in ../lifter (picinae-llm
            tools/ghidra-lifter at a4bae9c + local fixes 1-3, see
            ../lifter/README_GROK.md), options --globalAddressing --typeCheck;
            see ../lifted/strtok_r_armv8.v, ../lifted/strspn_armv8.v,
            ../lifted/strcspn_armv8.v and ../lifted/memset_armv8.v (combined
            as tr_prog).
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = s (s0), X1 = sep (c), X2 = saveptr (sv), SP = sp, X30 = raddr,
            X19..X22 = x19..x22, X29 = x29; memory mem.
   PRECONDITION (tr_pre sp mem s0 sv p c Ks Lc), stated explicitly:
            - p is the string actually scanned: s0 <> 0 and p = s0, or
              s0 = 0 and p = mem Ⓠ[sv];
            - the 8-byte word at sv is outside the stack frames:
              sv+8+128 <= sp or sp <= sv (e.g. in the caller's frame), and
              sv+8 <= 2^64;
            - 0x19e6d0+128 <= sp < 2^64;
            - p = 0, or: Ks = strlen(p), Lc = strlen(c), 2 <= Lc, the two
              16-byte rodata words read by strspn's one-byte fast path
              (0x19e6b0, 0x19e6c0) are zero (as in the binary), and
              p+Ks+129 <= sp, c+Lc+129 <= sp (strings below the stack frames).
   Output:  At the RET 0x15f8c0 (tr_post): SP = sp, X19..X22 = x19..x22,
            X29 = x29, X30 = raddr, and, with M the final memory and
            "M agrees with N" meaning M[a] = N[a] for every a outside
            sp-128..sp-1 (tr_out):
            - p = 0: X0 = 0 and M agrees with mem;
            - else for K1 <= Ks with every p[i], i < K1, in c[0..Lc)
              (K1 = strspn(p, c)):
              - K1 = Ks (only delimiters left): X0 = 0, M agrees with mem[Ⓠ sv := 0];
              - K1 < Ks, p[K1] not in c: X0 = p+K1, and for K2 with
                K1+K2 <= Ks and no p[K1+i], i < K2, in c (K2 = strcspn(p+K1, c)):
                - K1+K2 = Ks: M agrees with mem[Ⓠ sv := 0];
                - K1+K2 < Ks, p[K1+K2] in c: M agrees with
                  mem[Ⓑ p+K1+K2 := 0][Ⓠ sv := p+K1+K2+1].
            X23..X28 and Z8..Z15 are never written
            (strtok_r_preserves_other_callee_saved).  Partial correctness only.
 *)
From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strtok_r_armv8 strspn_armv8 strcspn_armv8 memset_armv8.
From Grok.lib Require Import GrokCommon GrokCall GrokKeep.
From Grok.proofs Require Import strtok_r_defs strtok_r_callees strtok_r_join.
From Grok.proofs Require strcspn_defs.
Import ARM8Notations.
Open Scope N.

Theorem strtok_r_partial_correctness:
  ∀ prog s sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 t xs'
    (PRE0: tr_pre sp mem s0 sv p c Ks Lc)
    (P3: prog_subset strtok_r_armv8.strtok_r_armv8 prog) (P2: prog_subset strspn_armv8.strspn_armv8 prog)
    (P1: prog_subset strcspn_armv8.strcspn_armv8 prog) (P0: prog_subset memset_armv8.memset_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x15f858, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr)
    (X0: s R_X0 = s0) (X1: s R_X1 = c) (X2: s R_X2 = sv)
    (X19: s R_X19 = x19) (X20: s R_X20 = x20) (X21: s R_X21 = x21) (X22: s R_X22 = x22) (X29: s R_X29 = x29),
  satisfies_all prog (tr_invs2 sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 mem 0)
                     (tr_exits2 sp mem raddr s0 sv p c Ks Lc x19 x20 x21 x22 x29 mem 0) (xs'::t).
Proof.
  intros.
  pose proof (MDL R_X19 64 eq_refl) as W19. rewrite X19 in W19. simpl in W19.
  pose proof (MDL R_X20 64 eq_refl) as W20. rewrite X20 in W20. simpl in W20.
  pose proof (MDL R_X21 64 eq_refl) as W21. rewrite X21 in W21. simpl in W21.
  pose proof (MDL R_X22 64 eq_refl) as W22. rewrite X22 in W22. simpl in W22.
  pose proof (MDL R_X29 64 eq_refl) as W29. rewrite X29 in W29. simpl in W29.
  pose proof (MDL R_X30 64 eq_refl) as W30. rewrite X30 in W30. simpl in W30.
  pose proof (MDL R_X0 64 eq_refl) as W0. rewrite X0 in W0. simpl in W0.
  pose proof (MDL R_X1 64 eq_refl) as W1. rewrite X1 in W1. simpl in W1.
  pose proof (MDL R_X2 64 eq_refl) as W2. rewrite X2 in W2. simpl in W2.
  assert (PP: prog_subset tr_prog prog) by (apply tr_prog_mono; assumption).
  eapply satisfies_all_pmono with (p1:=tr_prog). exact PP.
    intros a s1 t1 EXIT NOCODE. unfold tr_invs2, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X1 X2 X19 X20 X21 X22 X29 START PRE0 W19 W20 W21 W22 W29 W30 W0 W1 W2.
    rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply tr_prog_welltyped. intro MDL1.
  clear - PRE MDL1 PRE0 W19 W20 W21 W22 W29 W30 W0 W1 W2. rename t1 into t.
  destruct_inv 64 PRE.
  - eapply tr_case_entry; eassumption.
  - eapply tr_case_join; eassumption.
Qed.

Theorem strtok_r_preserves_other_callee_saved:
  ∀ r, In r (R_X23 :: R_X24 :: R_X25 :: R_X26 :: R_X27 :: R_X28 ::
             R_Z8 :: R_Z9 :: R_Z10 :: R_Z11 :: R_Z12 :: R_Z13 :: R_Z14 :: R_Z15 :: nil) ->
  forall_endstates tr_prog (fun _ s _ s' => s r = s' r).
Proof. prove_regs_noassign. Qed.
