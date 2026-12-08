(* cfsetspeed -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls cfsetospeed, cfsetispeed)

   SEMANTICS
   ---------
   musl:  int cfsetspeed(struct termios *tio, speed_t speed)
          { return cfsetospeed(tio, speed) ? -1 : cfsetispeed(tio, 0); }
   cfsetospeed and cfsetispeed are those of proofs/cfsetospeed_proof.v and
   proofs/cfsetispeed_proof.v (re-executed here inside the composed program;
   no loops, so the whole function is one symbolic execution).
   The callee __errno_location is "mrs x0, tpidr_el0; sub x0, x0, #0xa4;
   ret".  The lifter does not model TPIDR_EL0 (the mrs is a Nop), so in the
   lifted program the errno address is X0 - 0xa4 with X0 still holding the
   termios pointer a: the model's errno word is css_errno a = a ⊖ 0xa4.
   Modelling-only preconditions css_nov / css_tio: the errno word and the
   c_cflag word do not overlap the 64 bytes of stack below sp used here.

   SPECIFICATION
   -------------
   cfsetspeed (BSD extension, documented in man cfsetospeed): sets both the
   input and output baud rate; returns 0, or -1 with errno = EINVAL if speed
   is invalid.  musl records the speed in the output field and writes 0
   (= "same as output speed") to the input field.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            cfsetspeed at 0x60690 (ELF vaddr); 0x160690 in Ghidra (image base 0x100000)
            callees cfsetospeed 0x160604, cfsetispeed 0x160648, __errno_location 0x120408 (Ghidra)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck, project aarch64/ghidra2;
            see ../lifted/cfsetspeed_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = a, X1 = speed, X30 = raddr, X29 = x29, X19 = x19, SP = sp
            (64 <= sp), memory mem; css_nov sp a, css_tio sp a; the program
            contains cfsetspeed, cfsetospeed, cfsetispeed, __errno_location.
   Output:  at the RET (0x1606b8): SP, X30, X29, X19 restored, and
            either  speed .& 0xffffeff0 = 0, X0 = 0, memory =
                    mem [frame: Ⓠ sp-48 := x29, Ⓠ sp-40 := raddr, Ⓠ sp-32 := x19, Ⓓ sp-4 := 0]
                        [Ⓓ a + 8 := ((mem Ⓓ[a + 8] .& 0xffffeff0) .| speed) .& 0xeff0ffff]
            or      speed .& 0xffffeff0 <> 0, X0 = 0xffffffff, memory =
                    mem [frame stores, cfsetospeed's frame at sp-64] [Ⓓ css_errno a := 22]
            (exactly as in css_post).
 *)

From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import cfsetspeed_armv8 cfsetospeed_armv8 cfsetispeed_armv8 __errno_location_armv8.
From Grok.lib Require Import GrokProgSubset GrokCommon GrokStep GrokLeaf GrokLeaf2 GrokFrame GrokDisj.
Import ARM8Notations.
Open Scope N.

Definition css_prog : program :=
  updateall2 (updateall2 (updateall2 cfsetspeed_armv8 cfsetospeed_armv8) cfsetispeed_armv8) __errno_location_armv8.

Lemma css_mono: ∀ prog, prog_subset cfsetspeed_armv8 prog -> prog_subset cfsetospeed_armv8 prog ->
  prog_subset cfsetispeed_armv8 prog -> prog_subset __errno_location_armv8 prog -> prog_subset css_prog prog.
Proof.
  intros prog P3 P2 P1 P0. unfold css_prog.
  rewrite <- (updateall2_prog_subset _ _ P0). apply updateall2_prog_mono.
  rewrite <- (updateall2_prog_subset _ _ P1). apply updateall2_prog_mono.
  rewrite <- (updateall2_prog_subset _ _ P2). apply updateall2_prog_mono. exact P3.
Qed.

Theorem css_welltyped: welltyped_prog arm8typctx css_prog.
Proof.
  intros s a. unfold css_prog, updateall2, updateall.
  destruct (__errno_location_armv8 s a) as [[sz q]|] eqn:T3.
    pose proof (__errno_location_armv8.welltyped s a) as WT. rewrite T3 in WT. exact WT.
  destruct (cfsetispeed_armv8 s a) as [[sz q]|] eqn:T2.
    pose proof (cfsetispeed_armv8.welltyped s a) as WT. rewrite T2 in WT. exact WT.
  destruct (cfsetospeed_armv8 s a) as [[sz q]|] eqn:T1.
    pose proof (cfsetospeed_armv8.welltyped s a) as WT. rewrite T1 in WT. exact WT.
    apply cfsetspeed_armv8.welltyped.
Qed.

(* model errno address (see header) and the modelling-only disjointness
   preconditions: the errno word and the c_cflag word lie outside
   [sp-64, sp), the stack used by cfsetspeed and its callees *)
Definition css_errno (a:N) := a ⊖ 164.
Definition css_nov (sp a:N) := css_errno a + 4 <= sp - 64 \/ (sp <= css_errno a /\ css_errno a + 4 <= 2^64).
Definition css_tio (sp a:N) := a + 12 <= sp - 64 \/ (sp <= a + 8 /\ a + 12 <= 2^64).

Section Invariants.
  Variables (sp mem raddr x29 x19 a speed : N).
  Definition css_post (s:store) :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\ s R_X19 = x19 /\
    ((speed .& 0xffffeff0 = 0 /\ s R_X0 = 0 /\
      s V_MEM64 = mem [Ⓠ sp - 48 := x29] [Ⓠ sp - 40 := raddr] [Ⓠ sp - 32 := x19] [Ⓓ sp - 4 := 0]
                      [Ⓓ a + 8 := ((mem Ⓓ[a + 8] .& 0xffffeff0) .| speed) .& 0xeff0ffff]) \/
     (speed .& 0xffffeff0 <> 0 /\ s R_X0 = 0xffffffff /\
      s V_MEM64 = mem [Ⓠ sp - 48 := x29] [Ⓠ sp - 40 := raddr] [Ⓠ sp - 32 := x19]
                      [Ⓠ sp - 64 := sp - 48] [Ⓠ sp - 56 := 0x1606a4] [Ⓓ css_errno a := 22])).
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (x:addr) : T :=
    match x with
    | 0x160690 => Inv 0 (s R_X0 = a /\ s R_X1 = speed /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\
                         s R_X29 = x29 /\ s R_X19 = x19)
    | 0x1606b8 => Post 0 (css_post s)
    | _ => NoInv
    end.
  Definition cfsetspeed_exits := make_exits 0 css_prog invs.
  Definition cfsetspeed_invs := make_invs 0 css_prog invs.
End Invariants.

Theorem cfsetspeed_partial_correctness:
  ∀ prog s sp mem raddr x29 x19 a speed t xs'
    (P3: prog_subset cfsetspeed_armv8 prog) (P2: prog_subset cfsetospeed_armv8 prog)
    (P1: prog_subset cfsetispeed_armv8 prog) (P0: prog_subset __errno_location_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x160690, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr) (X29: s R_X29 = x29) (X19: s R_X19 = x19)
    (X0: s R_X0 = a) (X1: s R_X1 = speed) (SPL: 64 <= sp) (NOV: css_nov sp a) (TIO: css_tio sp a),
  satisfies_all prog (cfsetspeed_invs sp mem raddr x29 x19 a speed) (cfsetspeed_exits sp mem raddr x29 x19 a speed) (xs'::t).
Proof.
  intros.
  assert (PP: prog_subset css_prog prog) by (apply css_mono; assumption).
  pose proof (reg64_lt _ R_SP MDL eq_refl) as WSP. rewrite SP in WSP.
  pose proof (reg64_lt _ R_X30 MDL eq_refl) as B30. rewrite X30 in B30.
  pose proof (reg64_lt _ R_X29 MDL eq_refl) as B29. rewrite X29 in B29.
  pose proof (reg64_lt _ R_X19 MDL eq_refl) as B19. rewrite X19 in B19.
  eapply satisfies_all_pmono with (p1:=css_prog). exact PP.
    intros x s1 t1 EXIT NOCODE. unfold cfsetspeed_invs, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X29 X19 X0 X1 SPL NOV TIO WSP B30 B29 B19 START.
    rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply css_welltyped. intro MDL1.
  clear - PRE MDL1 SPL NOV TIO WSP B30 B29 B19. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as (X0 & X1 & MEM & SP & X30 & X29 & X19).
  unfold css_nov, css_tio, css_errno in *.
  repeat (first [ grok_step | progress (rewrite (msub_small 64 sp) by L64d) | progress memsimp2 ]).
  all: unfold css_post, css_errno.
  all: change (2^(8*8)) with 18446744073709551616 in *; change (2^(4*8)) with 4294967296 in *.
  all: splits.
  all: try (memsimp2; apply N.mod_small; L64d).
  all: try L64d.
  all: try (replace (8 + (sp - 48)) with (sp - 40) by lia; memsimp2; apply N.mod_small; L64d).
  all: try (replace (16 + (sp - 48)) with (sp - 32) by lia; memsimp2; apply N.mod_small; L64d).
  all: try (left; splits; [apply N.eqb_eq; exact BC | reflexivity |
                          rewrite land_mod32 by (apply N.ltb_lt; reflexivity); reflexivity]).
  all: try (right; splits; [apply N.eqb_neq; exact BC | reflexivity | reflexivity]).
Qed.
