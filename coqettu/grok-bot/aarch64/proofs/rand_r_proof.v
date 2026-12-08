(* rand_r -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C (leaf, straight-line)

   SEMANTICS
   ---------
   musl's C source (src/prng/rand_r.c) is

       static unsigned temper(unsigned x)
       {
               x ^= x>>11;
               x ^= x<<7 & 0x9D2C5680;
               x ^= x<<15 & 0xEFC60000;
               x ^= x>>18;
               return x;
       }
       int rand_r(unsigned *seed)
       {
               return temper( *seed = *seed * 1103515245 + 12345)/2;
       }

   compiled to straight-line code without calls or stack use (madd for the
   LCG step, a 32-bit store back to the seed, then the tempering shifts).

   SPECIFICATION
   -------------
   POSIX / Linux man-pages rand(3): rand_r is the reentrant variant of rand;
   the state is the unsigned int pointed to by seed, which is updated, and a
   pseudo-random integer in [0, RAND_MAX] is returned.  musl: the new seed is
   v = ( *seed * 1103515245 + 12345) mod 2^32, it is stored to *seed, and the
   result is temper(v) / 2 (so 0 <= result <= 2^31 - 1 = RAND_MAX).

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            rand_r at 0x47f38 (ELF vaddr); 0x147f38 in Ghidra (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck, project aarch64/ghidra2;
            see ../lifted/rand_r_armv8.v.
   Proof:   the tempering identity is discharged by reflection over GF(2)-linear
            bit expressions (../lib/GrokXorRefl.v).
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = p (seed pointer, 4 writable bytes); X30 = return address; m = memory.
   Output:  If execution reaches the RET (0x147f78), with
              v = (m Ⓓ[p] * 1103515245 + 12345) mod 2^32   (rr_v / rr_next),
            s R_X0 = rr_temper v >> 1  and  s V_MEM64 = m [Ⓓ p := v]
            (Ⓓ = little-endian 32-bit access; rr_temper is musl's temper over N).
            Memory changes exactly as stated (no other byte changes); SP, X30 and the
            AAPCS64 callee-saved registers are unchanged.
*)

From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import rand_r_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokLeaf GrokLeaf2 GrokXorRefl.
Import ARM8Notations.
Open Scope N.

Definition rr_temper (x:N) : N :=
  let x1 := N.lxor x (N.shiftr x 11) in
  let x2 := N.lxor x1 (N.land (N.shiftl x1 7) 0x9d2c5680) in
  let x3 := N.lxor x2 (N.land (N.shiftl x2 15) 0xefc60000) in
  N.lxor x3 (N.shiftr x3 18).

Definition rr_next (x:N) : N := (x * 1103515245 + 12345) mod 2^32.

(* ---------------------------------------------------------------------- *)
(* Frame theorems                                                          *)

Theorem rand_r_nwc: ∀ s2 s1, rand_r_armv8 s1 = rand_r_armv8 s2.
Proof. reflexivity. Qed.

Theorem rr_welltyped: welltyped_prog arm8typctx rand_r_armv8.
Proof. Picinae_typecheck. Qed.

Theorem rand_r_preserves_callee_saved:
  ∀ r, In r aapcs64_callee_saved ->
  forall_endstates rand_r_armv8 (fun _ s _ s' => s r = s' r).
Proof. prove_regs_noassign. Qed.

Theorem rand_r_preserves_x30:
  forall_endstates rand_r_armv8 (fun _ s _ s' => s R_X30 = s' R_X30).
Proof. apply noassign_prog_same. prove_noassign. Qed.

(* ---------------------------------------------------------------------- *)
(* Invariants and partial correctness                                      *)

Section Invariants.
  Variables (sp mem raddr p : N).
  Definition rr_v := rr_next (mem Ⓓ[p]).
  Definition rr_post (s:store) :=
    s R_X0 = N.shiftr (rr_temper rr_v) 1 /\ s V_MEM64 = mem [Ⓓ p := rr_v] /\ s R_SP = sp /\ s R_X30 = raddr.
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (x:addr) : T :=
    match x with
    | 0x147f38 => Inv 0 (s R_X0 = p /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr)
    | 0x147f50 => Inv 0 (s R_X1 = rr_v /\ s V_MEM64 = mem [Ⓓ p := rr_v] /\ s R_SP = sp /\ s R_X30 = raddr)
    | 0x147f78 => Post 0 (rr_post s)
    | _ => NoInv
    end.
  Definition rand_r_exits := make_exits 0 rand_r_armv8 invs.
  Definition rand_r_invs := make_invs 0 rand_r_armv8 invs.
End Invariants.

Theorem rand_r_partial_correctness:
  ∀ prog s sp mem raddr p t xs'
    (PROG: prog_subset rand_r_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x147f38, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr)
    (X0: s R_X0 = p),
  satisfies_all prog (rand_r_invs sp mem raddr p) (rand_r_exits sp mem raddr p) (xs'::t).
Proof.
  intros.
  eapply satisfies_all_pmono with (p1:=rand_r_armv8). exact PROG.
    intros x s1 t1 EXIT NOCODE. unfold rand_r_invs, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply rr_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  - destruct PRE as (X0 & MEM & SP & X30).
    repeat grok_step.
    assert (E: rr_v mem p = (12345 + mem Ⓓ[p] * 1103515245) mod 2^(4*8))
      by (unfold rr_v, rr_next; rewrite N.add_comm; reflexivity).
    rewrite E, setmem_mod_r. repeat split; assumption.
  - destruct PRE as (X1 & MEM & SP & X30).
    repeat grok_step.
    split; [| repeat split; assumption].
    set (y := rr_v mem p).
    assert (Y: y < 2^32) by (unfold y, rr_v, rr_next; apply N.mod_lt; discriminate).
    cbv beta zeta delta [rr_temper].
    xor_refl y Y.
Qed.
