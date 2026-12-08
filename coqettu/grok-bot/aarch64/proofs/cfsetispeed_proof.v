(* cfsetispeed -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls __errno_location)

   SEMANTICS
   ---------
   musl:  int cfsetispeed(struct termios *tio, speed_t speed)
          { if (speed & ~CBAUD) { errno = EINVAL; return -1; }
            tio->c_cflag &= ~(CBAUD<<16); tio->c_cflag |= speed<<16; return 0; }
   with CBAUD = 0x100f (~CBAUD = 0xffffeff0, ~(CBAUD<<16) = 0xeff0ffff),
   the input-speed field CIBAUD = CBAUD<<16, and c_cflag at offset 8.
   The callee __errno_location is "mrs x0, tpidr_el0; sub x0, x0, #0xa4;
   ret".  The lifter does not model TPIDR_EL0 (the mrs is a Nop), so in the
   lifted program the errno address is X0 - 0xa4 with X0 still holding the
   termios pointer a: the model's errno word is csi_errno a = a ⊖ 0xa4.  The
   specification therefore says "22 is stored at the model's errno address"
   and needs one modelling-only precondition, csi_nov: that word does not
   overlap this function's stack frame (on real hardware errno is in
   thread-local storage).

   SPECIFICATION
   -------------
   man cfsetispeed: sets the input baud rate stored in the termios
   structure to speed, which must be one of the Bnnn constants; returns 0
   on success, or -1 with errno set to EINVAL if speed is invalid.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            cfsetispeed at 0x60648 (ELF vaddr); 0x160648 in Ghidra (image base 0x100000)
            __errno_location at 0x20408 (ELF); 0x120408 in Ghidra
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck, project aarch64/ghidra2;
            see ../lifted/cfsetispeed_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = a (struct termios * ), X1 = speed (only its low 32 bits
            matter: the mask is 32-bit and the store is a 32-bit word);
            X30 = raddr, X29 = x29, SP = sp (16 <= sp), memory mem;
            csi_nov sp a; the program contains cfsetispeed and __errno_location.
   Output:  at either RET (0x16066c, 0x16068c): SP = sp, X30 = raddr, X29 = x29, and
            either  speed .& 0xffffeff0 = 0, X0 = 0 and
                    memory = mem [Ⓓ a + 8 := (mem Ⓓ[a + 8] .& 0xeff0ffff) .| (speed << 16)]
            or      speed .& 0xffffeff0 <> 0, X0 = 0xffffffff (W0 = -1) and
                    memory = mem [Ⓠ sp - 16 := x29] [Ⓠ sp - 8 := raddr] [Ⓓ csi_errno a := 22]
                    (the frame of the errno call, then errno = EINVAL).
 *)

From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import cfsetispeed_armv8 __errno_location_armv8.
From Grok.lib Require Import GrokProgSubset GrokCommon GrokStep GrokLeaf GrokLeaf2 GrokFrame GrokDisj.
Import ARM8Notations.
Open Scope N.

Definition csi_prog : program := updateall2 cfsetispeed_armv8 __errno_location_armv8.

Ltac contains_tac SC :=
  repeat first
  [ exact SC | discriminate SC | (rewrite SC; reflexivity)
  | match goal with |- context [match ?n with _ => _ end] => is_var n; destruct n end ].

Lemma csi_contains1: prog_subset cfsetispeed_armv8 csi_prog.
Proof. intros s a insn SC. unfold csi_prog, updateall2, updateall, __errno_location_armv8. contains_tac SC. Qed.

Lemma csi_mono: ∀ prog, prog_subset cfsetispeed_armv8 prog -> prog_subset __errno_location_armv8 prog ->
  prog_subset csi_prog prog.
Proof.
  intros prog P1 P0. unfold csi_prog.
  rewrite <- (updateall2_prog_subset _ _ P0). apply updateall2_prog_mono. exact P1.
Qed.

Theorem csi_welltyped: welltyped_prog arm8typctx csi_prog.
Proof.
  intros s a. unfold csi_prog, updateall2, updateall.
  destruct (__errno_location_armv8 s a) as [[sz q]|] eqn:TL.
    pose proof (__errno_location_armv8.welltyped s a) as WT. rewrite TL in WT. exact WT.
    apply cfsetispeed_armv8.welltyped.
Qed.

(* The lifter does not model TPIDR_EL0 (mrs is a Nop), so in the lifted
   program __errno_location returns X0 - 0xa4 with X0 still holding the
   termios pointer: this is the errno address of the model. *)
Definition csi_errno (a:N) := a ⊖ 164.
Definition csi_nov (sp a:N) := csi_errno a + 4 <= sp - 16 \/ (sp <= csi_errno a /\ csi_errno a + 4 <= 2^64).


Section Invariants.
  Variables (sp mem raddr x29 a speed : N).
  Definition csi_post (s:store) :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\
    ((speed .& 0xffffeff0 = 0 /\ s R_X0 = 0 /\
      s V_MEM64 = mem [Ⓓ a + 8 := (mem Ⓓ[a + 8] .& 0xeff0ffff) .| (speed << 16)]) \/
     (speed .& 0xffffeff0 <> 0 /\ s R_X0 = 0xffffffff /\
      s V_MEM64 = mem [Ⓠ sp - 16 := x29] [Ⓠ sp - 8 := raddr] [Ⓓ csi_errno a := 22])).
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (x:addr) : T :=
    match x with
    | 0x160648 => Inv 0 (s R_X0 = a /\ s R_X1 = speed /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29)
    | 0x16066c | 0x16068c => Post 0 (csi_post s)
    | _ => NoInv
    end.
  Definition cfsetispeed_exits := make_exits 0 csi_prog invs.
  Definition cfsetispeed_invs := make_invs 0 csi_prog invs.
End Invariants.

Theorem cfsetispeed_partial_correctness:
  ∀ prog s sp mem raddr x29 a speed t xs'
    (P1: prog_subset cfsetispeed_armv8 prog) (P0: prog_subset __errno_location_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x160648, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr) (X29: s R_X29 = x29)
    (X0: s R_X0 = a) (X1: s R_X1 = speed) (SPL: 16 <= sp) (NOV: csi_nov sp a),
  satisfies_all prog (cfsetispeed_invs sp mem raddr x29 a speed) (cfsetispeed_exits sp mem raddr x29 a speed) (xs'::t).
Proof.
  intros.
  assert (PP: prog_subset csi_prog prog) by (apply csi_mono; assumption).
  pose proof (reg64_lt _ R_SP MDL eq_refl) as WSP. rewrite SP in WSP.
  pose proof (reg64_lt _ R_X30 MDL eq_refl) as B30. rewrite X30 in B30.
  pose proof (reg64_lt _ R_X29 MDL eq_refl) as B29. rewrite X29 in B29.
  eapply satisfies_all_pmono with (p1:=csi_prog). exact PP.
    intros x s1 t1 EXIT NOCODE. unfold cfsetispeed_invs, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X29 X0 X1 SPL NOV WSP B29 B30 START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply csi_welltyped. intro MDL1.
  clear - PRE MDL1 SPL NOV WSP B29 B30. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as (X0 & X1 & MEM & SP & X30 & X29).
  unfold csi_nov, csi_errno in *.
  repeat (first [ grok_step | progress (rewrite (msub_small 64 sp) by L64d) | progress memsimp2 ]).
  all: unfold csi_post, csi_errno.
  all: change (2^(8*8)) with 18446744073709551616 in *; change (2^(4*8)) with 4294967296 in *.
  all: splits.
  all: try (memsimp2; apply N.mod_small; L64d).
  all: try L64d.
Qed.
