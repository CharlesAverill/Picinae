(* dirname -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls strlen)

   SEMANTICS
   ---------
   musl's src/misc/dirname.c:
       if (!s || !*s) return ".";
       i = strlen(s)-1;
       for (; s[i]=='/'; i--) if (!i) return "/";
       for (; s[i]!='/'; i--) if (!i) return ".";
       for (; s[i]=='/'; i--) if (!i) return "/";
       s[i+1] = 0;
       return s;
   NULL or "" returns "." (rodata 0x19fa68) without a frame.  Otherwise the
   binary pushes a 32-bit frame (X29, X30 at sp-32/sp-24, s at sp-8), calls
   strlen (0x15efa8), reloads s into X2 and runs the three backward scans with
   X1 = i.  "/" is rodata 0x19fcb8.  The only store to the string is the
   terminator written at s[i+1] by the last scan.  strlen's whole proof
   (strlen_proof.v) is reused via lib/GrokCall.v (satisfies_all_transfer);
   s survives the call in the frame slot (strlen writes no memory).

   SPECIFICATION (man 3 dirname, Linux man-pages)
   ----------------------------------------------
     SYNOPSIS
            #include <libgen.h>
            char *dirname(char *path);

     DESCRIPTION
            dirname() returns the string up to, but not including, the final
            '/'.  If path does not contain a slash, dirname() returns the
            string ".".  If path is the string "/", then dirname() returns
            the string "/".  If path is a null pointer or points to an empty
            string, then dirname() returns the string ".".
            Both dirname() and basename() may modify the contents of path.
            Trailing '/' characters are not counted as part of the pathname.

     RETURN VALUE
            dirname() returns a pointer to a null-terminated string.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            dirname at 0x3b1f4 (ELF vaddr); 0x13b1f4 in Ghidra (image base 0x100000);
            callee strlen 0x15efa8.
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/dirname_armv8.v,
            strlen_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = s = p, X30 = raddr, SP = sp, X29 = x29; mem = memory on entry.
            Let M = dn_frame sp mem raddr x29 p (mem with the 32-byte frame
            stored).  Preconditions: k is the length of the string at p in M
            (nilfree M p k, M[p+k] = 0), p + k < 2^64, 32 <= sp, and the
            string with its terminator does not overlap the frame
            (p + k + 1 <= sp - 32 or sp <= p).
   Output:  At either RET (0x13b208, 0x13b218): SP = sp, X30 = raddr,
            X29 = x29, and exactly one of (dn_post):
            - X0 = "." and memory = mem, when p = NULL or mem[p] = 0;
            - X0 = "." and memory = M, when, with e the last non-'/' byte
              (bytes e+1..k-1 all '/'), no byte in [0, e] is '/';
            - X0 = "/" and memory = M, when every byte is '/', or the bytes
              before the last component c+1..e are preceded by a '/' run
              covering all of [0, c];
            - X0 = p and memory = M[p + d + 1 := 0], where e is the last
              non-'/' byte, c < e the last '/' before it (bytes c+1..e have
              no '/'), and d < c the last non-'/' byte before that '/' run
              (bytes d+1..c are all '/').
            X19..X28 and Z8..Z15 are never written by dirname or strlen.
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strlen_armv8.
From Grok.lifted Require dirname_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall GrokSigned.
From Grok.proofs Require Import strlen_proof.
From Grok.proofs Require Import dirname_defs dirname_callees dirname_lib.
Import ARM8Notations.
Open Scope N.

Ltac b2p := repeat match goal with
 | H: negb _ = true |- _ => apply Bool.negb_true_iff in H
 | H: negb _ = false |- _ => apply Bool.negb_false_iff in H
 | H: (?a =? ?b) = true |- _ => apply N.eqb_eq in H
 | H: (?a =? ?b) = false |- _ => apply N.eqb_neq in H
 end.
Ltac m1 := repeat match goal with
 | H: context [msub 64 ?x 1] |- _ => rewrite (msub64_1 x) in H by dnl
 | |- context [msub 64 ?x 1] => rewrite (msub64_1 x) by dnl end.
Ltac tr := match goal with H: trail _ _ _ _ _ _ _ |- _ => first [exact (proj1 H) | exact (proj2 H)] end.
Ltac ar := first [assumption|reflexivity].
Ltac fpost := split; [apply N.mod_small; dnl|];
  split; [apply dn_x30; assumption|]; split; [apply dn_x29; assumption|].
Ltac fpostz := split; [apply N.mod_small; dnl|];
  split; [eapply dn_x30z; [eassumption..|dnl|dnl]|]; split; [eapply dn_x29z; [eassumption..|dnl|dnl]|].

Theorem dirname_partial_correctness:
  ∀ prog s sp mem raddr x29 p k t xs'
    (P1: prog_subset dirname_armv8.dirname_armv8 prog) (P0: prog_subset strlen_armv8.strlen_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x13b1f4, s)) (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr) (X0: s R_X0 = p) (X29: s R_X29 = x29)
    (NF: nilfree (dn_frame sp mem raddr x29 p) p k) (NZ: dn_frame sp mem raddr x29 p Ⓑ[p + k] = 0)
    (S32: 32 <= sp) (SEP: p + k + 1 <= sp - 32 \/ sp <= p) (PN: p + k < 2^64),
  satisfies_all prog (invs1 sp mem raddr x29 p k) (exits1 sp mem raddr x29 p k) (xs'::t).
Proof.
  intros.
  pose proof (MDL R_SP 64 eq_refl) as SB. rewrite SP in SB. simpl in SB.
  pose proof (MDL R_X30 64 eq_refl) as RB. rewrite X30 in RB. simpl in RB.
  pose proof (MDL R_X29 64 eq_refl) as WB. rewrite X29 in WB. simpl in WB.
  assert (PB: p < 2^64) by dnl.
  eapply satisfies_all_pmono with (p1:=dn_prog).
    apply dn_prog_mono; assumption.
    intros a s1 t1 EXIT NOCODE. unfold invs1, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X29 NF NZ PN S32 SEP SB RB WB PB START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply dn_prog_welltyped. intro MDL1.
  clear - PRE MDL1 NF NZ PN S32 SEP SB RB WB PB. rename t1 into t.
  destruct_inv 64 PRE.
  - (* entry 0x13b1f4 *)
    destruct PRE as (X0 & MEM & SP & X30 & X29).
    do 3 arm8_step.
    + (* s = NULL *)
      b2p. split; [ar|split; [ar|split; [ar|]]].
      left. split; [reflexivity|split; [ar|left; assumption]].
    + (* non-empty: call strlen *)
      apply Bool.negb_true_iff, N.eqb_neq in BC0. rewrite N.shiftr_0_r, N.mod_small in BC0 by apply byte_lt32.
      do 4 arm8_step.
      set (s2 := update _ _ _).
      eapply models_after_steps. eassumption. apply dn_prog_welltyped. intro MDL2.
      eapply (perform_call 0). reflexivity.
      intros. eapply strlen_correct_in_dirname; first [ eassumption | reflexivity ].
      reflexivity.
      intros.
      unfold s2 in PRE. psimpl in PRE.
      assert (MDL': models arm8typctx s').
        eapply preservation_exec_prog; try eassumption. apply dn_prog_welltyped.
      set (t' := t2++t0++_::t) in *. clearbody s2 t'.
      clear - PRE MDL' NF NZ PN S32 SEP SB RB WB PB BC0.
      rename MDL' into MDL. rename s' into s.
      destruct_inv 64 PRE.
      destruct PRE as (k' & KLT & R0 & NF' & Z & MEM & SP & X30).
      assert (k' = k) by (eapply strlen_post_unique; eassumption). subst k'.
      assert (K0: 0 < k).
      { destruct k as [|k]; [|lia]. exfalso. apply BC0. rewrite <- (dn_byte sp mem raddr x29 p) by dnl.
        rewrite N.add_0_r in NZ. exact NZ. }
      repeat arm8_step.
      exists (k - 1). m1. rewrite ?dn_x0 by assumption.
      repeat split; try assumption; try reflexivity; try tr; try lia. all: intros j J; lia.
    + (* empty string *)
      apply cbnz32_false in BC0; [|apply byte_lt32].
      repeat arm8_step.
      split; [ar|split; [ar|split; [ar|]]].
      left. split; [reflexivity|split; [ar|right; assumption]].
  - (* L1: strip trailing '/' (0x13b234) *)
    destruct PRE as (i & IK & X1 & SL & X2 & MEM & SP).
    repeat arm8_step; b2p.
    + (* all '/' -> "/" *)
      fpost. right. right. left. split; [reflexivity|split; [reflexivity|]]. left.
      intros j J. destruct (N.eq_dec j i). subst j. exact BC. apply SL. lia.
    + exists (i - 1). m1. repeat split; try assumption; try reflexivity; try tr; try lia.
      intros j J. destruct (N.eq_dec j i). subst j. exact BC. apply SL. lia.
    + exists i, i. repeat split; try assumption; try reflexivity; try tr; try lia.
      intros j J. replace j with i by lia. exact BC.
  - (* L2: skip the last component (0x13b24c) *)
    destruct PRE as (e & i & IE & EK & X1 & TR & NS & X2 & MEM & SP).
    repeat arm8_step; b2p; m1.
    + (* no '/' before it -> "." *)
      fpost. right. left. split; [reflexivity|split; [reflexivity|]].
      exists e. repeat split; try assumption; try apply TR. intros j J. apply NS. lia.
    + exists e, (i - 1), (i - 1). replace (p + i - 1) with (p + (i - 1)) in BC0 by lia.
      repeat split; try assumption; try reflexivity; try tr; try lia.
      all: intros j J; first [lia | apply NS; lia].
    + exists e, (i - 1). replace (p + i - 1) with (p + (i - 1)) in BC0 by lia.
      repeat split; try assumption; try reflexivity; try tr; try lia.
      all: intros j J; destruct (N.eq_dec j (i - 1)); [subst j; exact BC0 | apply NS; lia].
  - (* L3: strip the '/' run before the last component (0x13b268) *)
    destruct PRE as (e & c & i & IC & CE & EK & X1 & TR & NS & SC & SL & X2 & MEM & SP).
    repeat arm8_step; b2p; m1.
    + exists e, c, (i - 1). repeat split; try assumption; try reflexivity; try tr; try lia.
      intros j J. destruct (N.eq_dec j i). subst j. exact BC. apply SL. lia.
    + fpost. right. right. left. split; [reflexivity|split; [reflexivity|]]. right.
      exists e, c. repeat split; try assumption; try reflexivity; try tr; try lia.
      intros j J. destruct (N.eq_dec j i). subst j. exact BC. apply SL. lia.
    + assert (IC': i < c). { destruct (N.eq_dec i c) as [E|E]; [exfalso; apply BC; rewrite E; exact SC | lia]. }
      fpostz. right. right. right. split; [reflexivity|].
      replace (1 + p + i) with (p + (i + 1)) by lia.
      exists e, c, i. split; [lia|]. split; [lia|]. split; [exact TR|]. split; [exact NS|].
      split; [exact SL|]. split; [exact BC|reflexivity].
Qed.

(* Frame: the AAPCS64 callee-saved registers other than X29/X30 are never
   written by dirname or strlen. *)
Theorem dirname_preserves_other_callee_saved:
  ∀ r, In r (R_X19 :: R_X20 :: R_X21 :: R_X22 :: R_X23 :: R_X24 :: R_X25 :: R_X26 :: R_X27 :: R_X28 ::
             R_Z8 :: R_Z9 :: R_Z10 :: R_Z11 :: R_Z12 :: R_Z13 :: R_Z14 :: R_Z15 :: nil) ->
  forall_endstates dn_prog (fun _ s _ s' => s r = s' r).
Proof. prove_regs_noassign. Qed.
