(* nrand48 -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (calls the
   internal __rand48_step, Ghidra FUN_00147e20)

   SEMANTICS
   ---------
   musl src/prng/nrand48.c and __rand48_step.c:
       long nrand48(unsigned short s[3]) { return __rand48_step(s, __seed48+3) >> 17; }
       uint64_t __rand48_step(unsigned short *xi, unsigned short *lc)
       { uint64_t a, x;
         x = xi[0] | xi[1]+0U<<16 | xi[2]+0ULL<<32;
         a = lc[0] | lc[1]+0U<<16 | lc[2]+0ULL<<32;
         x = a*x + lc[3];
         xi[0] = x; xi[1] = x>>16; xi[2] = x>>32;
         return x & 0xffffffffffffull; }
   compiled to
       nrand48:  stp x29,x30,[sp,#-16]!; adrp x1,0x1c0000; add x1,x1,#0xb6;
                 mov x29,sp; bl __rand48_step; ldp x29,x30,[sp],#16;
                 lsr x0,x0,#17; ret
       __rand48_step: ldr w3,[x0]; ldrh w2,[x0,#4]; ldr w4,[x1];
                 orr x2,x3,x2,lsl #32; ldrh w3,[x1,#4]; ldrh w1,[x1,#6];
                 orr x3,x4,x3,lsl #32; madd x1,x2,x3,x1; str w1,[x0];
                 lsr x2,x1,#32; strh w2,[x0,#4]; and x0,x1,#0xffffffffffff; ret
   __seed48+3 (the multiplier a in three shorts, then the addend c) is at
   Ghidra 0x1c00b6 (ELF 0xc00b6, in .data, since lcong48/seed48 write it).
   In this file r48_x m xi is the 48-bit state read from xi, r48_a m the
   48-bit multiplier, r48_c m the 16-bit addend, and
   r48 m xi = r48_c m + r48_x m xi * r48_a m (unbounded; every use is
   truncated: the 32-bit and 16-bit stores and the 48-bit mask).
   This file verifies the composition nrand48 + __rand48_step
   (nr_prog = both lifts) as one straight-line program, with an internal
   invariant at the callee entry 0x147e20 that abstracts the memory after
   the frame push (nr_frame) to keep goals small.

   SPECIFICATION (man 3 nrand48, Linux man-pages 6.9.1)
   ----------------------------------------------------
     SYNOPSIS
            long nrand48(unsigned short xsubi[3]);
     DESCRIPTION
            These functions generate pseudo-random numbers using the linear
            congruential algorithm and 48-bit integer arithmetic.
            The lrand48() and nrand48() functions return nonnegative long
            integers uniformly distributed over the interval [0, 2^31).
            ... The functions erand48(), nrand48(), and jrand48() require the
            calling program to provide storage for the successive Xi values
            in the array argument xsubi.  The functions are initialized by
            placing the initial value of Xi into the array before calling
            the function for the first time.
            ... X(n+1) = (aX(n) + c) mod m, where n >= 0 ... m = 2^48 ...
            The value returned by any of the functions drand48(), erand48(),
            lrand48(), nrand48(), mrand48(), or jrand48() is computed by first
            generating the next 48-bit Xi in the sequence.  Then the
            appropriate number of bits, according to the type of data item to
            be returned, is copied from the high-order bits of Xi and
            transformed into the returned value.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            nrand48 at 0x47ea4 (ELF vaddr); 0x147ea4 in Ghidra (image base 0x100000)
            __rand48_step (local) at 0x47e20 (ELF); 0x147e20 in Ghidra
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck, project aarch64/ghidra2;
            see ../lifted/nrand48_armv8.v and ../lifted/FUN_00147e20_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = xi (unsigned short xsubi[3]), X30 = raddr, X29 = x29,
            SP = sp (16 <= sp), memory mem; nr_disj sp xi: the six bytes at
            xi and the seed words at 0x1c00b6..0x1c00bd do not overlap the
            16-byte frame below sp (no wrap); the program contains nrand48
            and __rand48_step.
   Output:  at RET 0x147ec0: SP = sp, X30 = raddr, X29 = x29,
            X0 = (r48 mem xi mod 2^48) >> 17  (the top 31 bits of the new Xi),
            memory = mem [Ⓠ sp - 16 := x29] [Ⓠ sp - 8 := raddr]
                         [Ⓓ xi := r48 mem xi] [Ⓦ 4 + xi := r48 mem xi >> 32]
            (frame of the call, then the new 48-bit Xi written back to xsubi).
 *)

From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import nrand48_armv8 FUN_00147e20_armv8.
From Grok.lib Require Import GrokProgSubset GrokCommon GrokStep GrokLeaf GrokLeaf2 GrokFrame GrokDisj GrokR48.
Import ARM8Notations.
Open Scope N.

Definition nr_prog : program := updateall2 nrand48_armv8 FUN_00147e20_armv8.

Lemma nr_mono: ∀ prog, prog_subset nrand48_armv8 prog -> prog_subset FUN_00147e20_armv8 prog ->
  prog_subset nr_prog prog.
Proof.
  intros prog P1 P0. unfold nr_prog.
  rewrite <- (updateall2_prog_subset _ _ P0). apply updateall2_prog_mono. exact P1.
Qed.

Theorem nr_welltyped: welltyped_prog arm8typctx nr_prog.
Proof.
  intros s a. unfold nr_prog, updateall2, updateall.
  destruct (FUN_00147e20_armv8 s a) as [[sz q]|] eqn:TL.
    pose proof (FUN_00147e20_armv8.welltyped s a) as WT. rewrite TL in WT. exact WT.
    apply nrand48_armv8.welltyped.
Qed.

Definition r48_x (m: memory) (xi: N) := N.lor (m Ⓓ[xi]) (N.shiftl (m Ⓦ[4 + xi]) 32).
Definition r48_a (m: memory) := N.lor (m Ⓓ[0x1c00b6]) (N.shiftl (m Ⓦ[0x1c00ba]) 32).
Definition r48_c (m: memory) := m Ⓦ[0x1c00bc].
Definition r48 (m: memory) (xi: N) := r48_c m + r48_x m xi * r48_a m.

Definition nr_frame (m1 mem: memory) (sp x29 raddr: N) := m1 = mem [Ⓠ sp - 16 := x29] [Ⓠ sp - 8 := raddr].
Global Opaque nr_frame.

Section Invariants.
  Variables (sp: N) (mem: memory) (raddr x29 xi : N).
  Definition nr_post (s:store) :=
    s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\
    s R_X0 = (r48 mem xi mod 2^48) >> 17 /\
    s V_MEM64 = mem [Ⓠ sp - 16 := x29] [Ⓠ sp - 8 := raddr] [Ⓓ xi := r48 mem xi] [Ⓦ 4 + xi := r48 mem xi >> 32].
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (x:addr) : T :=
    match x with
    | 0x147ea4 => Inv 0 (s R_X0 = xi /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29)
    | 0x147e20 => Inv 0 (∃ m1, s V_MEM64 = m1 /\ nr_frame m1 mem sp x29 raddr /\ s R_X0 = xi /\ s R_X1 = 0x1c00b6 /\
                         s R_X30 = 0x147eb8 /\ s R_SP = sp - 16)
    | 0x147ec0 => Post 0 (nr_post s)
    | _ => NoInv
    end.
  Definition nrand48_exits := make_exits 0 nr_prog invs.
  Definition nrand48_invs := make_invs 0 nr_prog invs.
End Invariants.

Definition nr_disj (sp xi: N) :=
  (xi + 6 <= sp - 16 \/ (sp <= xi /\ xi + 6 <= 2^64)) /\ (0x1c00be <= sp - 16 \/ sp <= 0x1c00b6).

Lemma nr_vc_entry: ∀ s t sp (mem: memory) raddr x29 xi
  (X0: s R_X0 = xi) (MEM: s V_MEM64 = mem) (SP: s R_SP = sp) (X30: s R_X30 = raddr) (X29: s R_X29 = x29)
  (SPL: 16 <= sp) (WSP: sp < 2^64),
  nextinv nr_prog (make_invs 0 nr_prog (invs sp mem raddr x29 xi)) (make_exits 0 nr_prog (invs sp mem raddr x29 xi)) false ((Addr 0x147ea4, s)::t).
Proof.
  intros.
  repeat grok_step.
  eexists. splits.
  Transparent nr_frame.
  all: first [ reflexivity | assumption | (apply msub_small; L64d)
             | (unfold nr_frame; rewrite !(msub_small 64 sp) by L64d; reflexivity) ].
Qed.

Lemma nr_vc_step: ∀ s t sp (mem m1: memory) raddr x29 xi
  (X0: s R_X0 = xi) (MEM: s V_MEM64 = m1) (FR: nr_frame m1 mem sp x29 raddr) (X1: s R_X1 = 0x1c00b6)
  (SP: s R_SP = sp - 16) (X30: s R_X30 = 0x147eb8)
  (SPL: 16 <= sp) (WSP: sp < 2^64) (B30: raddr < 2^64) (B29: x29 < 2^64) (DJ: nr_disj sp xi),
  nextinv nr_prog (make_invs 0 nr_prog (invs sp mem raddr x29 xi)) (make_exits 0 nr_prog (invs sp mem raddr x29 xi)) false ((Addr 0x147e20, s)::t).
Proof.
  intros. unfold nr_disj in DJ.
  pose proof FR as FRu. Transparent nr_frame. unfold nr_frame in FRu. Opaque nr_frame.
  assert (R1: m1 Ⓓ[xi] = mem Ⓓ[xi]) by (rewrite FRu; memsimp2; reflexivity).
  assert (R2: m1 Ⓦ[4 + xi] = mem Ⓦ[4 + xi]) by (rewrite FRu; memsimp2; reflexivity).
  assert (R3: m1 Ⓓ[0x1c00b6] = mem Ⓓ[0x1c00b6]) by (rewrite FRu; memsimp2; reflexivity).
  assert (R4: m1 Ⓦ[0x1c00ba] = mem Ⓦ[0x1c00ba]) by (rewrite FRu; memsimp2; reflexivity).
  assert (R5: m1 Ⓦ[0x1c00bc] = mem Ⓦ[0x1c00bc]) by (rewrite FRu; memsimp2; reflexivity).
  assert (F1: ∀ v1 v2, (m1 [Ⓓ xi := v1] [Ⓦ 4 + xi := v2]) Ⓠ[8 + (sp - 16)] = raddr).
  { clear - FRu DJ SPL WSP B30 B29. intros. replace (8 + (sp - 16)) with (sp - 8) by lia.
    rewrite getmem_setmem_disj; [|L64d..].
    rewrite getmem_setmem_disj; [|L64d..].
    rewrite FRu. rewrite getmem_setmem by L64d. apply N.mod_small. L64d. }
  assert (F2: ∀ v1 v2, (m1 [Ⓓ xi := v1] [Ⓦ 4 + xi := v2]) Ⓠ[sp - 16] = x29).
  { clear - FRu DJ SPL WSP B30 B29. intros. memsimp2. rewrite FRu. memsimp2. apply N.mod_small. L64d. }
  clear FRu.
  repeat grok_step.

  splits.
  - L64d.
  - apply F1.
  - apply F2.
  - rewrite R1, R2, R3, R4, R5. reflexivity.
  - Transparent nr_frame. unfold nr_frame in FR.
    rewrite <- FR, R1, R2, R3, R4, R5.
    match goal with |- setmem ?w ?e ?l2 (setmem ?w ?e 4 ?m ?a ?v1) ?b ?v2 = setmem _ _ _ (setmem _ _ 4 _ _ ?u1) _ ?u2 =>
      replace v2 with u2 by (unfold r48, r48_x, r48_a, r48_c; reflexivity);
      rewrite <- (setmem_mod_r w e 4 m a v1), <- (setmem_mod_r w e 4 m a u1);
      apply (f_equal (fun v => setmem w e l2 (setmem w e 4 m a v) b u2)) end.
    unfold r48, r48_x, r48_a, r48_c. change (2^(4*8)) with (2^32).
    symmetry. apply lcg_lo; apply dword_lt32.
Qed.



Theorem nrand48_partial_correctness:
  ∀ prog s sp (mem: memory) raddr x29 xi t xs'
    (P1: prog_subset nrand48_armv8 prog) (P0: prog_subset FUN_00147e20_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x147ea4, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr) (X29: s R_X29 = x29)
    (X0: s R_X0 = xi) (SPL: 16 <= sp) (DJ: nr_disj sp xi),
  satisfies_all prog (nrand48_invs sp mem raddr x29 xi) (nrand48_exits sp mem raddr x29 xi) (xs'::t).
Proof.
  intros.
  assert (PP: prog_subset nr_prog prog) by (apply nr_mono; assumption).
  pose proof (reg64_lt _ R_SP MDL eq_refl) as WSP. rewrite SP in WSP.
  pose proof (reg64_lt _ R_X30 MDL eq_refl) as B30. rewrite X30 in B30.
  pose proof (reg64_lt _ R_X29 MDL eq_refl) as B29. rewrite X29 in B29.
  eapply satisfies_all_pmono with (p1:=nr_prog). exact PP.
    intros x s1 t1 EXIT NOCODE. unfold nrand48_invs, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X29 X0 SPL DJ WSP B29 B30 START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply nr_welltyped. intro MDL1.
  clear - PRE MDL1 SPL DJ WSP B29 B30. rename t1 into t.
  unfold nrand48_invs, nrand48_exits.
  destruct_inv 64 PRE.
  all: first
    [ (destruct PRE as (m1 & MEM & FR & X0 & X1 & X30 & SP); eapply nr_vc_step; eassumption)
    | (destruct PRE as (X0 & MEM & SP & X30 & X29); eapply nr_vc_entry; eassumption) ].
Qed.
