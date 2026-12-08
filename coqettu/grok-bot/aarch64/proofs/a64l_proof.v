(* a64l -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls strchr)

   SEMANTICS
   ---------
   musl's src/misc/a64l.c:
       static const char digits[] =
           "./0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
       long a64l(const char *s) {
           int e; uint32_t x = 0;
           for (e=0; e<36 && *s; e+=6, s++) {
               const char *d = strchr(digits, *s);
               if (!d) break;
               x |= (uint32_t)(d-digits)<<e;
           }
           return (int32_t)x;
       }
   The binary pushes a 48-byte frame (X29, X30, X19-X22), keeps e in W19, s in
   X20, x in W21 and digits (rodata TBL = 0x19dab0) in X22, and calls strchr
   (0x15ebcc) once per character.  strchr's whole proof (strchr_proof.v,
   itself composed with strchrnul and strlen) is reused via lib/GrokCall.v and
   lib/GrokKeep.v (X19-X22 are never assigned by strchr/strchrnul/strlen).

   SPECIFICATION (man 3 a64l, Linux man-pages)
   -------------------------------------------
     long a64l(const char *str64);
     a64l() takes a pointer to a null-terminated string of up to six base-64
     digits (characters "." = 0, "/" = 1, "0"-"9" = 2-11, "A"-"Z" = 12-37,
     "a"-"z" = 38-63), least significant digit first, and returns the
     corresponding long value (its low 32 bits, sign-extended).
   Here a digit's value is its index k in the table: digit m b k says the
   first k table bytes are neither NUL nor b and the byte at TBL+k is b.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            a64l at 0x3b0e4 (ELF vaddr); 0x13b0e4 in Ghidra (image base 0x100000);
            callee strchr 0x15ebcc (which calls strchrnul 0x15ebf4, strlen 0x15efa8).
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/a64l_armv8.v,
            strchr_armv8.v, strchrnul_armv8.v, strlen_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = str64 = p, X30 = raddr, SP = sp, X29 = x29, X19-X22 = x19-x22;
            mem = memory on entry.  Preconditions: 112 <= sp (frame plus
            strchr's frames); the 65 table bytes [TBL, TBL+65) and the six
            string bytes [p, p+6) lie outside [sp-112, sp); p+6 < 2^64; and
            mem[TBL+64] = 0 (the table's terminator).
   Output:  at the ret (0x13b148), SP = sp, X30 = raddr, X29 = x29,
            X19-X22 = x19-x22, and there are n, acc with a64acc mem p n acc
            (acc = OR of digit_i << 6i over the first n characters, mod 2^32),
            a64stop mem p n (n = 6, or byte n is NUL, or byte n is not in the
            table) and X0 = scast 32 64 acc (the int32_t sign extension).
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strchr_armv8 strchrnul_armv8 strlen_armv8.
From Grok.lifted Require a64l_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall GrokKeep GrokSigned.
From Grok.proofs Require strchr_callees strchr_proof.
From Grok.proofs Require Import a64l_defs a64l_callees a64l_lib a64l_vc_pre.
Import ARM8Notations.
Open Scope N.

Theorem a64l_partial_correctness:
  ∀ prog s sp mem raddr x19 x20 x21 x22 x29 p t xs'
    (P3: prog_subset a64l_armv8.a64l_armv8 prog) (P2: prog_subset strchr_armv8.strchr_armv8 prog)
    (P1: prog_subset strchrnul_armv8.strchrnul_armv8 prog) (P0: prog_subset strlen_armv8.strlen_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x13b0e4, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr) (X0: s R_X0 = p)
    (X19: s R_X19 = x19) (X20: s R_X20 = x20) (X21: s R_X21 = x21) (X22: s R_X22 = x22) (X29: s R_X29 = x29)
    (S112: 112 <= sp) (TS: TBL + 65 <= sp - 112 \/ sp <= TBL) (PS: p + 6 <= sp - 112 \/ sp <= p) (PB: p + 6 < 2^64)
    (TZ: mem Ⓑ[TBL + 64] = 0),
  satisfies_all prog (invs3 sp mem raddr x19 x20 x21 x22 x29 p 0 0 0 0)
                     (exits3 sp mem raddr x19 x20 x21 x22 x29 p 0 0 0 0) (xs'::t).
Proof.
  intros.
  pose proof (MDL R_SP 64 eq_refl) as SB. rewrite SP in SB. simpl in SB.
  eapply satisfies_all_pmono with (p1:=a6_prog).
    apply a6_prog_mono; assumption.
    intros a s1 t1 EXIT NOCODE. unfold invs3, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X19 X20 X21 X22 X29 S112 TS PS PB TZ SB START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply a6_prog_welltyped. intro MDL1.
  clear - PRE MDL1 S112 TS PS PB TZ SB. rename t1 into t.
  destruct_inv 64 PRE.
  2: shelve.
  (* entry *)
  destruct PRE as (X0 & MEM & SP & X30 & X19 & X20 & X21 & X22 & X29).
  pose proof (MDL1 R_X29 64 eq_refl) as W29. pose proof (MDL1 R_X30 64 eq_refl) as W30.
  pose proof (MDL1 R_X19 64 eq_refl) as W19. pose proof (MDL1 R_X20 64 eq_refl) as W20.
  pose proof (MDL1 R_X21 64 eq_refl) as W21. pose proof (MDL1 R_X22 64 eq_refl) as W22.
  rewrite X29 in W29; rewrite X30 in W30; rewrite X19 in W19; rewrite X20 in W20;
  rewrite X21 in W21; rewrite X22 in W22; simpl in W19, W20, W21, W22, W29, W30.
  repeat arm8_step.
  exists 0, 0. split. reflexivity. split. apply a64_0. split. reflexivity.
  split. reflexivity. split. symmetry; apply N.add_0_r. split. reflexivity. split. reflexivity.
  split. apply ag_entry'; assumption. split; reflexivity.
  Unshelve.
  destruct PRE as (n & acc & N6 & AC & A32 & R19 & R20 & R21 & R22 & AG & RSP & R29).
  arm8_step. arm8_step.
  (* byte = 0: exit *)
  apply N.eqb_eq in BC.
  repeat arm8_step.
  destruct AG as (T & P & Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
  split. apply N.mod_small; exact SB.
  split. exact Q2. split. exact Q1. split. exact Q3. split. exact Q4. split. exact Q5. split. exact Q6.
  exists n, acc. split. exact AC. split. right; left; rewrite <- (P n N6); exact BC.
  rewrite N.shiftr_0_r, (N.mod_small acc) by exact A32. reflexivity.
  (* byte <> 0: call strchr *)
  apply N.eqb_neq in BC.
  arm8_step. arm8_step.
  set (s2 := update _ _ _).
  eapply models_after_steps. eassumption. apply a6_prog_welltyped. intro MDL2.
  eapply (perform_call 2 3 eq_refl _ (invs sp mem raddr x19 x20 x21 x22 x29 p (s1 V_MEM64) (s1 V_MEM64 Ⓑ[p + n]) n acc)).
  intros. eapply (strchr_correct_in_a64l sp mem raddr x19 x20 x21 x22 x29 p); [eassumption | eassumption | ..].
  exact RSP. reflexivity. reflexivity. reflexivity. reflexivity. exact R29.
  split. exact R19. split. reflexivity. split. exact R21. split. reflexivity. exact I.
  apply a6_sf.
  intros a' s' t2 ENT XP UT PRE.
  apply a6q_pre in PRE.
  destruct PRE as (-> & (RSP' & R30' & R29' & m' & r & MEM' & MF & SPEC & R0) & K19 & K20 & K21 & K22).
  arm8_step.
  set (b := s1 V_MEM64 Ⓑ[p + n]) in *.
  pose proof (getmem_bound 64 LittleE 1 (s1 V_MEM64) (p + n)) as BB. change (2^(1*8)) with 256 in BB. fold b in BB.
  assert (C8: strchr_callees.c8 b = b) by (unfold strchr_callees.c8; apply N.mod_small; exact BB).
  rewrite C8 in SPEC, R0.
  assert (AG': a6_ag sp mem raddr x19 x20 x21 x22 x29 p m').
    destruct (ag_chr sp mem raddr x19 x20 x21 x22 x29 p S112 SB TS PS PB (s1 V_MEM64) b AG) as [G1 G2].
    destruct MF as [MF|MF]; rewrite MF; assumption.
  destruct SPEC as (k & KL & SC & ST & RE).
  pose proof (scan_le64 sp mem raddr x19 x20 x21 x22 x29 p m' b k AG' TZ SC) as K64.
  assert (RE': r = TBL + k) by (rewrite RE; apply N.mod_small; clear - K64; unfold TBL; change (2^64) with 18446744073709551616; lia).
  clear RE. rewrite RE' in R0.
  destruct (m' Ⓑ[TBL + k] =? b) eqn:F.
  (* found *)
  apply N.eqb_eq in F.
  arm8_step.
  match goal with H: (_ =? 0) = true |- _ => apply N.eqb_eq in H; exfalso; clear - H; unfold TBL in H; lia end.
  2: shelve.
  repeat arm8_step.
  all: assert (SH: (6 * n) mod 32 = 6 * n) by (apply N.mod_small; clear - N6; lia); rewrite SH.
  all: assert (DG: digit mem b k /\ mem Ⓑ[p + n] = b) by (
    destruct AG as (T & P & _); destruct AG' as (T' & _);
    split; [split; [intros i I; rewrite <- !(T' i) by (clear - I K64; lia); apply SC; exact I
                   | rewrite <- (T' k K64); exact F]
           | rewrite <- (P n N6); reflexivity]).
  all: destruct DG as (DG & PB0).
  all: assert (AC1: a64acc mem p (n + 1) (N.lor acc ((k << (6 * n)) mod 2^32)))
         by (apply a64_S; [exact AC | rewrite PB0; exact BC | rewrite PB0; exact DG]).
  all: assert (A1: N.lor acc ((k << (6 * n)) mod 2^32) < 2^32)
         by (apply lor_bound; [exact A32 | apply N.mod_lt; discriminate]).
  (* n = 5: exit *)
  apply N.eqb_eq in BC1. rewrite (N.mod_small (6 * n)) in BC1 by (clear - N6; lia).
  destruct AG' as (T' & P' & Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
  split. apply N.mod_small; exact SB.
  split. exact Q2. split. exact Q1. split. exact Q3. split. exact Q4. split. exact Q5. split. exact Q6.
  exists (n + 1), (N.lor acc ((k << (6 * n)) mod 2^32)). split. exact AC1. split.
    left. clear - BC1. lia.
  rewrite N.shiftr_0_r, (N.mod_small (N.lor _ _)) by exact A1. reflexivity.
  (* n < 5: loop *)
  apply N.eqb_neq in BC1. rewrite (N.mod_small (6 * n)) in BC1 by (clear - N6; lia).
  exists (n + 1), (N.lor acc ((k << (6 * n)) mod 2^32)).
  split. clear - N6 BC1; lia. split. exact AC1. split. exact A1.
  split. rewrite N.mod_small by (clear - N6; lia). ring.
  split. clear - N6 PB. rewrite N.mod_small; change (2^64) with 18446744073709551616 in *; lia.
  split. reflexivity. split. reflexivity.
  split. rewrite MEM'; exact AG'. split. exact RSP'. exact R29'.
  Unshelve.
  (* not found *)
  apply N.eqb_neq in F.
  destruct AG as (T & P & _).
  destruct AG' as (T' & P' & Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
  repeat arm8_step.
  split. apply N.mod_small; exact SB.
  split. exact Q2. split. exact Q1. split. exact Q3. split. exact Q4. split. exact Q5. split. exact Q6.
  exists n, acc. split. exact AC. split.
    right; right. exists k. rewrite <- (P n N6). fold b. split.
      intros i I. rewrite <- !(T' i) by (clear - I K64; lia). apply SC; exact I.
      rewrite <- (T' k K64). destruct ST as [ST|ST]; [exact ST | contradiction].
  rewrite N.shiftr_0_r, (N.mod_small acc) by exact A32. reflexivity.
Qed.
