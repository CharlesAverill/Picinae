(* basename -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls strlen)

   SEMANTICS
   ---------
   musl's src/misc/basename.c:
       if (!s || !*s) return ".";
       i = strlen(s)-1;
       for (; i && s[i]=='/'; i--) s[i] = 0;
       for (; i && s[i-1]!='/'; i--);
       return s+i;
   NULL or "" returns "." (rodata 0x19fa68) without a frame.  Otherwise the
   binary pushes a 32-byte frame (X29, X30 at sp-32/sp-24, s at sp-8; the same
   layout as dirname, so dirname_defs.v's dn_frame is reused), calls strlen
   (0x15efa8), reloads s into X2, zeroes the trailing '/' bytes from the end
   (never s[0]), then scans back to just after the previous '/'.  strlen's
   whole proof (strlen_proof.v) is reused via lib/GrokCall.v
   (satisfies_all_transfer).  The zeroed tail is modelled by zf
   (basename_defs.v): zf M p (k-1) c is M with bytes p+k-1, ..., p+k-c zeroed.

   SPECIFICATION (man 3 basename, Linux man-pages)
   -----------------------------------------------
     SYNOPSIS
            #include <libgen.h>
            char *basename(char *path);

     DESCRIPTION
            basename() breaks a null-terminated pathname string into
            directory and filename components.  basename() returns the
            component following the final '/'.  Trailing '/' characters are
            not counted as part of the pathname.  If path does not contain a
            slash, basename() returns a copy of path.  If path is the string
            "/", then basename() returns the string "/".  If path is a null
            pointer or points to an empty string, then basename() returns
            the string ".".
            Both dirname() and basename() may modify the contents of path.

     RETURN VALUE
            basename() returns a pointer to a null-terminated string.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            basename at 0x3b180 (ELF vaddr); 0x13b180 in Ghidra (image base 0x100000);
            callee strlen 0x15efa8.
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see ../lifted/basename_armv8.v,
            strlen_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = s = p, X30 = raddr, SP = sp, X29 = x29; mem = memory on entry.
            Let M = dn_frame sp mem raddr x29 p (mem with the 32-byte frame
            stored) and bsl j  <->  M[p+j] = '/'.  Preconditions: k is the
            length of the string at p in M (nilfree M p k, M[p+k] = 0),
            p + k < 2^64, 32 <= sp, and the string with its terminator does
            not overlap the frame (p + k + 1 <= sp - 32 or sp <= p).
   Output:  At either RET (0x13b194, 0x13b1f0): SP = sp, X30 = raddr,
            X29 = x29, and either (bn_post)
            - X0 = "." and memory = mem, when p = NULL or mem[p] = 0; or
            - for some e < k, r and c: bytes e+1..k-1 are '/', and e = 0 or
              byte e is not '/' (e is where the trailing-'/' strip stopped);
              r <= e, bytes r..e-1 are not '/', and r = 0 or byte r-1 is '/';
              c + e = k - 1; X0 = p + r; memory = zf M p (k-1) c, i.e. M
              with bytes e+1..k-1 set to 0.
            X19..X28 and Z8..Z15 are never written by basename or strlen
            (basename_preserves_other_callee_saved).
 *)
From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require strlen_armv8.
From Grok.lifted Require basename_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokCall GrokSigned.
From Grok.proofs Require Import strlen_proof.
From Grok.proofs Require Import dirname_defs dirname_lib basename_defs basename_callees basename_lib.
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
Ltac ar := first [assumption|reflexivity].
Ltac bpost := split; [first [ar | apply N.mod_small; dnl]|];
  split; [first [ar | apply bn_x30; assumption]|]; split; [first [ar | apply bn_x29; assumption]|].
Ltac byt := match goal with
 | H: bn_Z _ _ _ _ _ _ _ Ⓑ[_] = 47 |- _ => rewrite bn_byte in H by first [assumption | lia]
 | H: bn_Z _ _ _ _ _ _ _ Ⓑ[_] ≠ 47 |- _ => rewrite bn_byte in H by first [assumption | lia]
 end.
Ltac post9 := refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).

Theorem basename_partial_correctness:
  ∀ prog s sp mem raddr x29 p k t xs'
    (P1: prog_subset basename_armv8.basename_armv8 prog) (P0: prog_subset strlen_armv8.strlen_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x13b180, s)) (MDL: models arm8typctx s)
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
  eapply satisfies_all_pmono with (p1:=bn_prog).
    apply bn_prog_mono; assumption.
    intros a s1 t1 EXIT NOCODE. unfold invs1, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X29 NF NZ PN S32 SEP SB RB WB PB START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply bn_prog_welltyped. intro MDL1.
  clear - PRE MDL1 NF NZ PN S32 SEP SB RB WB PB. rename t1 into t.
  destruct_inv 64 PRE.
  - (* entry 0x13b180 *)
    destruct PRE as (X0 & MEM & SP & X30 & X29).
    do 3 arm8_step.
    + b2p. split; [ar|split; [ar|split; [ar|]]].
      left. split; [reflexivity|split; [ar|left; assumption]].
    + apply Bool.negb_true_iff, N.eqb_neq in BC0. rewrite N.shiftr_0_r, N.mod_small in BC0 by apply byte_lt32.
      do 4 arm8_step.
      set (s2 := update _ _ _).
      eapply models_after_steps. eassumption. apply bn_prog_welltyped. intro MDL2.
      eapply (perform_call 0). reflexivity.
      intros. eapply strlen_correct_in_basename; first [ eassumption | reflexivity ].
      reflexivity.
      intros.
      unfold s2 in PRE. psimpl in PRE.
      assert (MDL': models arm8typctx s').
        eapply preservation_exec_prog; try eassumption. apply bn_prog_welltyped.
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
      exists (k - 1), O. m1. rewrite ?dn_x0 by assumption.
      split; [lia|]. split; [simpl; lia|]. split; [reflexivity|]. split; [intros j J; lia|].
      split; [reflexivity|]. split; [reflexivity|reflexivity].
    + apply cbnz32_false in BC0; [|apply byte_lt32].
      repeat arm8_step.
      split; [ar|split; [ar|split; [ar|]]].
      left. split; [reflexivity|split; [ar|right; assumption]].
  - (* L1 0x13b1b0: zero trailing '/' *)
    destruct PRE as (i & c & IK & IC & X1 & SL & X2 & MEM & SP).
    repeat arm8_step; b2p; m1; try byt.
    + (* i = 0: return s *)
      bpost. right. exists 0, 0, c. post9.
      * lia.
      * intros j J. apply SL. lia.
      * left; reflexivity.
      * lia.
      * intros j J; lia.
      * left; reflexivity.
      * lia.
      * rewrite N.add_0_r. subst i. first [ar | apply N.mod_small; dnl].
      * ar.
    + (* '/' : store 0, continue *)
      exists (i - 1), (S c). m1.
      split; [lia|]. split; [rewrite Nat2N.inj_succ; lia|]. split; [ar|].
      split; [intros j J; destruct (N.eq_dec j i) as [E|E]; [rewrite E; assumption | apply SL; lia]|].
      split; [ar|]. split; [unfold bn_Z; apply zf_succ; lia | ar].
    + (* not '/' *)
      exists i, c, i.
      split; [lia|]. split; [lia|]. split; [exact SL|]. split; [assumption|].
      split; [lia|]. split; [ar|]. split; [intros j J; lia|].
      split; [ar|]. split; ar.
  - (* L2 0x13b1d0: scan back to the previous '/' *)
    destruct PRE as (e & c & i & EK & EC & TR & NE & IE & X1 & NS & X2 & MEM & SP).
    repeat arm8_step; b2p; m1;
      try replace (p + i - 1) with (p + (i - 1)) in * by lia; try byt.
    + (* i = 0 *)
      bpost. right. exists e, 0, c. post9.
      * exact EK.
      * exact TR.
      * right; exact NE.
      * lia.
      * intros j J. apply NS. lia.
      * left; reflexivity.
      * exact EC.
      * rewrite N.add_0_r. first [ar | apply N.mod_small; dnl].
      * ar.
    + (* found '/' at i-1: return s + i *)
      bpost. right. exists e, i, c. post9.
      * exact EK.
      * exact TR.
      * right; exact NE.
      * exact IE.
      * exact NS.
      * right. assumption.
      * exact EC.
      * first [ar | apply N.mod_small; dnl].
      * ar.
    + exists e, c, (i - 1).
      split; [exact EK|]. split; [exact EC|]. split; [exact TR|]. split; [exact NE|].
      split; [lia|]. split; [ar|].
      split; [intros j J; destruct (N.eq_dec j (i - 1)) as [E|E]; [rewrite E; assumption | apply NS; lia]|].
      split; [ar|]. split; ar.
Qed.

Theorem basename_preserves_other_callee_saved:
  ∀ r, In r (R_X19 :: R_X20 :: R_X21 :: R_X22 :: R_X23 :: R_X24 :: R_X25 :: R_X26 :: R_X27 :: R_X28 ::
             R_Z8 :: R_Z9 :: R_Z10 :: R_Z11 :: R_Z12 :: R_Z13 :: R_Z14 :: R_Z15 :: nil) ->
  forall_endstates bn_prog (fun _ s _ s' => s r = s' r).
Proof. prove_regs_noassign. Qed.
