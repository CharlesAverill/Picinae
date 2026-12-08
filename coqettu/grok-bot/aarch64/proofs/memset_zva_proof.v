(* memset, all paths including DC ZVA -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64,
   hand-written assembly (src/string/aarch64/memset.S)

   SEMANTICS
   ---------
   void *memset(void *dest, int c, size_t n): fills n bytes at dest with
   the byte c mod 256 and returns dest.  Paths as in memset_full_proof.v.
   For n >= 160 and c mod 256 = 0 the binary takes the DC ZVA path:
   0x18498 mrs x5, dczid_el0; if the DZP bit (bit 4) is clear and the block
   size field (bits 0..3) is 4 (64-byte blocks), it stores q0 up to the next
   64-byte boundary, then 0x184c4 dc zva, x3 zeroes the 64-byte block at
   x3 & ~63 each iteration, then the last 64 bytes are stored from the end.
   Any other dczid_el0 value falls back to the 64-byte stp loop at 0x184e8.

   SPECIFICATION (man 3 memset, Linux man-pages 6.9.1)
   ----------------------------------------------------
     The memset() function fills the first n bytes of the memory area
     pointed to by s with the constant byte c.  memset() returns a
     pointer to the memory area s.

   THE TWO SYSTEM INSTRUCTIONS (READ THIS)
   ---------------------------------------
   This proof is about the real lift ../lifted/memset_armv8.v, produced by
   the lifter from Ghidra's sleigh spec as patched in ../ghidra_patches
   (part 2, DC ZVA) and with R_DCZID_EL0 declared in the canonical
   Picinae_armv8.v and whitelisted in ../lifter (README_GROK.md fix 4):
     0x118498  mrs x5,dczid_el0 lifts as X5 := R_DCZID_EL0.  The register's
               value is arbitrary: the theorem has no hypothesis on it beyond
               the 64-bit bound that `models arm8typctx` gives, so it holds for
               every value the register can hold.
     0x1184c4  dc zva,x3 lifts as the sleigh semantics of the Arm ARM: zero
               the naturally aligned block of 4 << (DCZID_EL0 & 0xf) bytes
               containing X3, as a chain of stores (4,4,8,16,32,64,128,
               128,... bytes) guarded by the block size.  The loop invariant
               carries DCZID_EL0 & 0xf = 4 (from the test at 0x1184a0), so
               each iteration zeroes the 64 bytes at X3 & ~63.
   DCZID_EL0.DZP (dc zva prohibited/trapping) is not modelled; memset only
   executes dc zva when (DCZID_EL0 & 0x1f) = 4, i.e. DZP is clear.
   No instruction of memset is hand-modelled.

   RESTRICTION
   -----------
   4096 <= dest, dest + n < 2^64 (as in memset_proof.v).  No restriction on
   c or n (mf_side is no longer needed).

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            memset at 0x18400 (ELF vaddr); 0x118400 in Ghidra (image base 0x100000)
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (picinae-llm tools/ghidra-lifter at a4bae9c +
            local fixes, see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; Ghidra's AARCH64 sleigh spec
            patched as in ../ghidra_patches (README.md there); see
            ../lifted/memset_armv8.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = dest = d, X1 = c, X2 = n; X30 = raddr; SP = sp; mem = memory
            on entry; 4096 <= d, d + n < 2^64; DCZID_EL0 arbitrary.
   Output:  If execution reaches any RET (0x118428, 0x11843c, 0x118450,
            0x11846c, 0x11847c, 0x1184d8, 0x118500): memset_post, i.e.
            X0 = d, SP = sp, X30 = raddr, every byte d+i for i < n equals
            c mod 2^8, and every byte outside [d, d+n) is unchanged.
            Partial correctness only.
 *)

From Stdlib Require Import Utf8 NArith Lia List.
Require Import Picinae_armv8.
From Grok.lifted Require Import memset_armv8.
From Grok.lib Require Import GrokCommon GrokStep GrokStr GrokFrame GrokFill.
From Grok.proofs Require Import memset_proof memset_full_proof.
Import ARM8Notations.
Open Scope N.

Lemma dczid_bs: ∀ z, z mod 32 = 4 -> z mod 16 = 4.
Proof.
  intros z H. rewrite (N.div_mod z 32), H by discriminate.
  replace (32 * (z / 32) + 4) with (4 + (2 * (z / 32)) * 16) by lia.
  rewrite N.Div0.mod_add. reflexivity.
Qed.

Lemma land_m64: ∀ d, d < 2^64 -> N.land d 18446744073709551552 = d - d mod 64.
Proof.
  intros d D.
  replace (d - d mod 64) with (N.shiftl (N.shiftr d 6) 6).
  - rewrite <- N.ldiff_ones_r. apply N.bits_inj. intro k.
    rewrite N.land_spec, N.ldiff_spec.
    replace 18446744073709551552 with (N.ldiff (N.ones 64) (N.ones 6)) by reflexivity.
    rewrite N.ldiff_spec.
    destruct (N.lt_ge_cases k 64) as [K|K].
    + rewrite (N.ones_spec_low 64 k K). destruct (N.testbit d k), (N.testbit (N.ones 6) k); reflexivity.
    + rewrite (N.ones_spec_high 64 k) by lia.
      replace (N.testbit d k) with false; [reflexivity|].
      symmetry. apply (N.bits_above_log2 d k). destruct (N.eq_dec d 0) as [->|NZ]; [simpl; lia|].
      apply N.log2_lt_pow2; [lia | apply N.lt_le_trans with (2^64); [exact D | apply N.pow_le_mono_r; lia]].
  - rewrite N.shiftl_mul_pow2, N.shiftr_div_pow2. pose proof (N.div_mod d 64 ltac:(discriminate)).
    change (2^6) with 64. lia.
Qed.

Lemma m16_m64: ∀ x, (x - x mod 16) mod 64 <= 48.
Proof.
  intros x. pose proof (N.div_mod x 16 ltac:(discriminate)) as E.
  replace (x - x mod 16) with (16 * (x / 16)) by lia.
  replace 64 with (16 * 4) by reflexivity. rewrite N.mul_mod_distr_l by discriminate.
  pose proof (N.mod_lt (x/16) 4 ltac:(discriminate)). lia.
Qed.

Lemma sub_mod64: ∀ x, (x - x mod 64) mod 64 = 0.
Proof.
  intros x. pose proof (N.div_mod x 64 ltac:(discriminate)) as E.
  replace (x - x mod 64) with (x / 64 * 64) by lia. apply N.Div0.mod_mul.
Qed.

Lemma add64_mod: ∀ x, x mod 64 = 0 -> (64 + x) mod 64 = 0.
Proof. intros x H. rewrite N.Div0.add_mod, H. reflexivity. Qed.

Section Invariants.
  Variables (mem d c n sp raddr : N).
  Definition zbase (s:store) := s R_X0 = d /\ s R_SP = sp /\ s R_X30 = raddr /\
                         4096 <= d /\ d + n < 2^64 /\ splat_bytes (s R_Z0) c 16.
  Definition zb (s:store) := zbase s /\ s R_X2 = n /\ n <= 96.
  Definition z_loop (s:store) :=
    zbase s /\ s R_X4 = d + n /\ 96 < n /\ d <= s R_X3 + 32 /\ s R_X3 + 96 < d + n /\
    s R_X2 = d + n - s R_X3 - 96 /\
    (∀ i, d <= i -> i < s R_X3 + 32 -> s V_MEM64 Ⓑ[i] = c mod 2^8) /\
    (∀ a, a < 2^64 -> (a < d \/ d + n <= a) -> s V_MEM64 Ⓑ[a] = mem Ⓑ[a]).
  Definition zva_loop (s:store) :=
    zbase s /\ s R_X4 = d + n /\ 160 <= n /\ c mod 2^8 = 0 /\ s R_X3 mod 64 = 0 /\
    s R_DCZID_EL0 mod 16 = 4 /\
    d <= s R_X3 + 64 /\ s R_X3 + 128 <= d + n /\ s R_X2 = d + n - s R_X3 - 128 /\
    (∀ i, d <= i -> i < s R_X3 + 64 -> s V_MEM64 Ⓑ[i] = c mod 2^8) /\
    (∀ a, a < 2^64 -> (a < d \/ d + n <= a) -> s V_MEM64 Ⓑ[a] = mem Ⓑ[a]).
  Definition mz_invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x118400 => Inv 0 (s R_X0 = d /\ s R_X1 = c /\ s R_X2 = n /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\
                         4096 <= d /\ d + n < 2^64)
    | 0x118404 => Inv 0 (s R_X0 = d /\ s R_X1 = c /\ s R_X2 = n /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\
                         4096 <= d /\ d + n < 2^64 /\ splat_bytes (s R_Z0) c 16)
    | 0x118418 => Inv 0 (zb s /\ s R_X4 = d + n /\ s V_MEM64 = mem /\ n < 16)
    | 0x118430 => Inv 0 (zb s /\ s R_X4 = d + n /\ s V_MEM64 = mem /\ n < 8 /\ s R_X1 = s R_Z0 mod 2^64)
    | 0x118440 => Inv 0 (zb s /\ s R_X4 = d + n /\ s V_MEM64 = mem /\ n < 4 /\ s R_X1 = s R_Z0 mod 2^64)
    | 0x118454 => Inv 0 (zb s /\ s R_X4 = d + n /\ s V_MEM64 = mem /\ 16 <= n)
    | 0x118470 => Inv 0 (zb s /\ s R_X4 = d + n /\ s V_MEM64 = setmem 64 LittleE 16 mem d (s R_Z0) /\ 64 <= n)
    | 0x118480 => Inv 0 (zbase s /\ s R_X1 = c /\ s R_X2 = n /\ s R_X4 = d + n /\ s V_MEM64 = mem /\ 96 < n)
    | 0x1184c0 => Inv 0 (zva_loop s)
    | 0x1184e8 => Inv 0 (z_loop s)
    | 0x118428 | 0x11843c | 0x118450 | 0x11846c | 0x11847c | 0x1184d8 | 0x118500 => Post 0 (memset_post mem d c n sp raddr s)
    | _ => NoInv
    end.
  Definition mz_exits := make_exits 0 memset_armv8 mz_invs.
  Definition mz_invs0 := make_invs 0 memset_armv8 mz_invs.
End Invariants.

Lemma land15: ∀ z, N.land z 15 = z mod 16.
Proof. intro z. change 15 with (N.ones 4). apply N.land_ones. Qed.

(* Prune the infeasible block-size branches of the lifted dc zva (0x1184c4)
   as soon as they are split, using DCZID_EL0 mod 16 = 4. *)
Ltac zva_prune :=
  match goal with Z: ?z mod 16 = 4, BC: ?c = _ |- _ =>
    lazymatch c with context[z] =>
      exfalso; rewrite ?land15 in BC; rewrite ?Z in BC; vm_compute in BC; discriminate BC end end.

(* grok_symbolic_interp (lib/GrokStep.v) with zva_prune after each split. *)
Ltac zva_symbolic_interp :=
  let c := fresh "c" in let s := fresh "s" in let x := fresh "x" in let XS := fresh "XS" in
  intros c s x XS;
  ISA_step_and_simplify XS;
  repeat lazymatch type of XS with
         | reset_temps _ s = _ /\ x = _ =>
             try clear c; destruct XS as [XS ?]; subst x;
             try (let rt := fresh in set (rt := reset_temps _ _) at 1;
                  psimpl_hyp rt; subst rt;
                  rewrite XS; clear XS; try clear s)
         | exec_stmt _ _ (if ?c then _ else _) _ _ _ =>
             let BC := fresh "BC" in destruct c eqn:BC; try zva_prune;
             ISA_step_and_simplify XS
         | exec_stmt _ _ (Seq (if ?c then _ else _) _) _ _ _ =>
             let BC := fresh "BC" in destruct c eqn:BC; try zva_prune;
             ISA_step_and_simplify XS
         | exec_stmt _ _ (Seq (Seq (if ?c then _ else _) _) _) _ _ _ =>
             let BC := fresh "BC" in destruct c eqn:BC; try zva_prune;
             ISA_step_and_simplify XS
         | exec_stmt _ _ (N.iter _ _ _) _ _ _ => fail
         | _ => ISA_step_and_simplify XS
         end;
  try lazymatch goal with |- context [ exitof (N.add ?m ?n) ] => simpl (N.add m n) end;
  repeat match goal with [ x:N |- _ ] => clear x end;
  try first [ rewrite exitof_none | rewrite exitof_some ].

Ltac zva_step :=
  repeat match goal with [ H: MemAcc _ _ _ _ _ |- _ ] => clear H end;
  first [ eapply NIStep; [reflexivity|reflexivity|]; zva_symbolic_interp; try ISA_invhere | ISA_invhere ].

(* After the dc zva step: replace DCZID_EL0 mod 16 by 4 and evaluate the
   resulting closed alignment mask. *)
Ltac zva_norm :=
  match goal with Z: ?z mod 16 = 4 |- _ => rewrite ?Z in * end;
  repeat match goal with
    | |- context [N.lnot ?e 64] =>
        let v := eval vm_compute in (N.lnot e 64) in
        lazymatch v with Npos _ => change (N.lnot e 64) with v end
    | H: context [N.lnot ?e 64] |- _ =>
        let v := eval vm_compute in (N.lnot e 64) in
        lazymatch v with Npos _ => change (N.lnot e 64) with v in H end
    end.

Ltac zbyte := match goal with Z: ?c mod 2^8 = 0 |- _ => rewrite Z; unfold byte; rewrite ?N.shiftr_0_l; reflexivity end.

Theorem memset_zva_partial_correctness:
  ∀ prog s mem d c n sp raddr t xs'
    (PROG: prog_subset memset_armv8 prog)
    (ENTRY: startof t xs' = (Addr 0x118400, s))
    (MDL: models arm8typctx s)
    (X0: s R_X0 = d) (X1: s R_X1 = c) (X2: s R_X2 = n) (MEM: s V_MEM64 = mem) (SP: s R_SP = sp) (X30: s R_X30 = raddr)
    (LOW: 4096 <= d) (NW: d + n < 2^64),
  satisfies_all prog (mz_invs0 mem d c n sp raddr) (mz_exits mem d c n sp raddr) (xs'::t).
Proof.
  intros.
  eapply satisfies_all_pmono with (p1:=memset_armv8). exact PROG.
    intros a s1 t1 EXIT NOCODE. unfold mz_invs0, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL X0 X1 X2 MEM SP X30 LOW NW START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply memset_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  all: unfold zb, zbase, z_loop, zva_loop in *; repeat match goal with H: _ /\ _ |- _ => destruct H end.
  1: (arm8_step; splits; try reflexivity; try assumption; match goal with |- context[?s R_Z0] => solve_splat c (s R_Z0) end).
  2-6: (repeat grok_step; memset_prep;
    try (unfold memset_post); unfold zb, zbase; splits; try reflexivity; try assumption; try lia;
    try (intros i I; memset_addr; repeat rd1; first [match goal with ZS: splat_bytes _ _ _ |- _ => memset_byte ZS end | lia | reflexivity]);
    try (intros x A O; memset_addr; repeat rd1; first [reflexivity | lia]);
    try (intros; match goal with H: _ V_MEM64 = _ |- _ => rewrite H end; reflexivity)).
  1: (repeat grok_step; memset_prep; unfold zb, zbase; splits; try reflexivity; try assumption; memset_addr; try lia).
  (* 0x118480 *)
  1: { repeat grok_step. all: memset_prep.
       all: rewrite ?land_m16 by lia.
       all: rewrite ?land_m64 by (change (2^64) with 18446744073709551616 in *; lia).
       all: assert (DM: d mod 16 < 16) by (apply N.mod_lt; discriminate).
       all: assert (DL: d mod 16 <= d) by (apply N.Div0.mod_le).
       all: pose proof (m16_m64 d) as M1.
       all: pose proof (N.Div0.mod_le (d - d mod 16) 64) as M2.
       all: try rewrite sub_mod64.
       all: unfold zbase; splits; try reflexivity; try assumption; memset_addr; try lia.
       all: try (apply dczid_bs; assumption).
       all: first
         [ intros i I1 I2; repeat rd2; first [ mf_byte | exfalso; lia ]
         | intros x A O; repeat rd2; first [ exfalso; lia | reflexivity ] ]. }
  (* 0x1184c0 *)
  1: { grok_step. zva_step. all: zva_norm. all: repeat grok_step. all: memset_prep.
       all: repeat match goal with H: MemAcc _ _ _ _ _ |- _ => clear H end.
       all: change (2^7) with 128 in *.
       all: assert (X3W: s1 R_X3 + 64 < 2^64) by (change (2^64) with 18446744073709551616 in *; lia).
       all: rewrite ?(N.mod_small (64 + s1 R_X3)) by (change (2^64) with 18446744073709551616 in *; lia).
       all: rewrite ?(N.mod_small (d + n - s1 R_X3 - 128)) in * by (change (2^64) with 18446744073709551616 in *; lia).
       all: rewrite ?land_m64 by (change (2^64) with 18446744073709551616 in *; lia).
       all: rewrite ?add64_mod by assumption. all: rewrite ?N.sub_0_r.
       all: try (unfold memset_post); unfold zbase; splits; try reflexivity; try assumption; memset_addr; try lia.
       all: try (apply add64_mod; assumption).
       all: match goal with
         | |- ∀ i, i < _ -> _ => intros i I; repeat rd2; first [ mf_byte | zbyte | mf_ih | exfalso; lia ]
         | |- ∀ i, _ <= i -> _ => intros i I1 I2; repeat rd2; first [ mf_byte | zbyte | mf_ih | exfalso; lia ]
         | |- ∀ a, a < _ -> _ => intros x A O; repeat rd2; first [ exfalso; lia | mf_out ]
         end. }
  (* 0x1184e8 *)
  1: { repeat grok_step. all: memset_prep.
       all: repeat match goal with H: MemAcc _ _ _ _ _ |- _ => clear H end.
       all: unfold zbase; splits; try reflexivity; try assumption; memset_addr; try lia.
       all: match goal with
         | |- ∀ i, i < _ -> _ => intros i I; repeat rd2; first [ mf_byte | mf_ih ]
         | |- ∀ i, _ <= i -> _ => intros i I1 I2; repeat rd2; first [ mf_byte | mf_ih ]
         | |- ∀ a, a < _ -> _ => intros x A O; repeat rd2; first [ exfalso; lia | mf_out ]
         end. }
Qed.
