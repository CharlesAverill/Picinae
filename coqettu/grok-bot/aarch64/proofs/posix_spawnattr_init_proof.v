(* posix_spawnattr_init -- musl 1.2.6 (Alpine 1.2.6-r6), aarch64, compiled C
   (calls memset; composed with the full memset proof incl. DC ZVA)

   SEMANTICS
   ---------
   musl src/process/posix_spawnattr_init.c:
       int posix_spawnattr_init(posix_spawnattr_t *attr)
       { *attr = (posix_spawnattr_t){ 0 }; return 0; }
   sizeof(posix_spawnattr_t) = 336 on aarch64; compiled to
       stp x29,x30,[sp,#-16]!; mov x2,#0x150; mov w1,#0; mov x29,sp;
       bl memset; mov w0,#0; ldp x29,x30,[sp],#16; ret.
   memset(attr, 0, 336) is a zero fill of >= 160 bytes, so it takes memset's
   DC ZVA path.  The program verified is psi_prog = this lift +
   ../lifted/memset_armv8.v, the real memset lift (mrs dczid_el0 and dc zva
   lifted from the patched sleigh spec, no hand model; see the header of
   memset_zva_proof.v).  The memset proof memset_zva_proof.v is reused whole
   via lib/GrokCall.v satisfies_all_transfer (memset_zva_correct_in_psi).

   SPECIFICATION (POSIX.1-2008, posix_spawnattr_destroy/init; there is no
   local man page for posix_spawnattr_init on the build machine)
   ------------------------------------------------------------------
     The posix_spawnattr_init() function shall initialize a spawn
     attributes object attr with the default value for all of the
     individual attributes used by the implementation.
     Upon successful completion, posix_spawnattr_init() shall return zero.
   musl's default for every attribute is all-zero bytes.

   PROVENANCE
   ----------
   Binary:  alpine_musl/aarch64/lib/libc.musl-aarch64.so.1 (symlink to
            ld-musl-aarch64.so.1), from musl-1.2.6-r6.apk (Alpine aarch64,
            apk sha256 180b2e52dbd452919c3271ed9dddf06826cee9a387650c81c00c7ac393031c5b)
            sha256 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
            posix_spawnattr_init at 0x49518 (ELF vaddr); 0x149518 in Ghidra
            memset at 0x18400 (ELF vaddr); 0x118400 in Ghidra
   Lifter:  Ghidra 12.0 PUBLIC (headless, pyghidraRun) + pcode2coq_headless.py,
            our copy in ../lifter (see ../lifter/README_GROK.md), options
            --globalAddressing --typeCheck; see
            ../lifted/posix_spawnattr_init_armv8.v and ../lifted/memset_armv8.v
            (Ghidra AARCH64 sleigh patched as in ../ghidra_patches).
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (AAPCS64)
   ------------------------------------
   Input:   X0 = attr = d; SP = sp; X30 = raddr; X29 = x29; memory m;
            4096 <= d, d + 336 < 2^64; DCZID_EL0 arbitrary.
   Output:  If the RET (0x149534) is reached (psi_post): X0 = 0, SP = sp,
            the 336 bytes at d..d+335 are 0, every other byte equals m with
            x29/raddr stored at sp-16..sp-1 (the saved frame), and X29 / X30
            are the 8-byte values read back from sp-16 / sp-8 of the final
            memory (equal to x29 / raddr unless attr overlaps the frame).
            Partial correctness only.
 *)

From Stdlib Require Import Utf8 NArith ZArith Lia List.
From Stdlib Require Import FunctionalExtensionality.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require Import memset_armv8.
From Grok.lifted Require Import posix_spawnattr_init_armv8.
From Grok.proofs Require Import memset_zva_proof.
From Grok.lib Require Import GrokCommon GrokStep GrokStr GrokFrame GrokFill GrokCall.
From Grok.proofs Require Import memset_proof memset_full_proof.
Import ARM8Notations.
Open Scope N.

Definition psi_prog : program := updateall2 posix_spawnattr_init_armv8 memset_armv8.

Lemma psi_contains: prog_subset posix_spawnattr_init_armv8 psi_prog.
Proof.
  intros s a insn SC.
  destruct a as [|q0]; [discriminate SC|]. repeat (destruct q0 as [q0|q0|]; try discriminate SC).
  all: exact SC.
Qed.

Theorem psi_welltyped: welltyped_prog arm8typctx psi_prog.
Proof.
  intros s a. unfold psi_prog, updateall2, updateall.
  destruct (memset_armv8 s a) as [[sz q]|] eqn:TL.
    pose proof (memset_welltyped s a) as WT. rewrite TL in WT. exact WT.
    apply posix_spawnattr_init_armv8.welltyped.
Qed.

Section Invariants.
  Variables (sp mem raddr x29 d c n : N).
  Definition psi_frame := mem [Ⓠ sp ⊖ 16 := x29] [Ⓠ sp ⊖ 8 := raddr].
  Definition psi_post (s:store) :=
    s R_X0 = 0 /\ s R_SP = sp /\
    (∀ i, i < 336 -> s V_MEM64 Ⓑ[d + i] = 0) /\
    (∀ a, a < 2^64 -> (a < d \/ d + 336 <= a) -> s V_MEM64 Ⓑ[a] = psi_frame Ⓑ[a]) /\
    s R_X29 = s V_MEM64 Ⓠ[sp ⊖ 16] /\ s R_X30 = s V_MEM64 Ⓠ[sp ⊖ 8].
  Definition psi_invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x149518 => Inv 1 (s R_X0 = d /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ s R_X29 = x29 /\
                         4096 <= d /\ d + 336 < 2^64)
    | 0x149534 => Post 1 (psi_post s)
    | _ => mz_invs psi_frame d c n (sp ⊖ 16) 0x14952c T Inv Post NoInv s a
    end.
  Definition psi_exits0 := make_exits 0 psi_prog psi_invs.
  Definition psi_invs0 := make_invs 0 psi_prog psi_invs.
  Definition psi_exits1 := make_exits 1 psi_prog psi_invs.
  Definition psi_invs1 := make_invs 1 psi_prog psi_invs.
End Invariants.

Lemma mz_range: ∀ s a insn, memset_armv8 s a = Some insn ->
  (a =? 0x149518) = false /\ (a =? 0x149534) = false.
Proof.
  intros s a insn IL. unfold memset_armv8 in IL.
  destruct a as [|q]; [discriminate IL|].
  repeat (destruct q as [q|q|]; try discriminate IL); split; reflexivity.
Qed.

Lemma psi_invs_mz: ∀ sp mem raddr x29 d c n T Inv Post NoInv s a insn,
  memset_armv8 s a = Some insn ->
  psi_invs sp mem raddr x29 d c n T Inv Post NoInv s a =
  mz_invs (psi_frame sp mem raddr x29) d c n (sp ⊖ 16) 0x14952c T Inv Post NoInv s a.
Proof.
  intros. destruct (mz_range _ _ _ H) as [A1 A2].
  unfold psi_invs.
  destruct a as [|q]; [reflexivity|].
  do 21 (destruct q as [q|q|]; try reflexivity).
  all: try (vm_compute in A1; discriminate A1).
  all: try (vm_compute in A2; discriminate A2).
Qed.

Lemma psi_code_split: ∀ s a insn, psi_prog s a = Some insn ->
  memset_armv8 s a = None -> posix_spawnattr_init_armv8 s a = Some insn.
Proof.
  intros s a insn H N0. unfold psi_prog, updateall2, updateall in H. rewrite N0 in H. exact H.
Qed.

Theorem memset_zva_correct_in_psi:
  ∀ s sp mem raddr x29 d c n t xs'
    (ENTRY: startof t xs' = (Addr 0x118400, s))
    (MDL: models arm8typctx s)
    (X0: s R_X0 = d) (X1: s R_X1 = c) (X2: s R_X2 = n) (MEM: s V_MEM64 = psi_frame sp mem raddr x29)
    (SP: s R_SP = sp ⊖ 16) (X30: s R_X30 = 0x14952c)
    (LOW: 4096 <= d) (NW: d + n < 2^64),
  satisfies_all psi_prog (psi_invs0 sp mem raddr x29 d c n) (psi_exits0 sp mem raddr x29 d c n) (xs'::t).
Proof.
  intros.
  assert (PS: prog_subset memset_armv8 psi_prog) by apply prog_subset_updateall2.
  assert (XE: psi_exits0 sp mem raddr x29 d c n =
              mz_exits (psi_frame sp mem raddr x29) d c n (sp ⊖ 16) 0x14952c).
  { extensionality tt. destruct tt as [|[[a|i] s0] t0]; try reflexivity.
    unfold psi_exits0, mz_exits, make_exits.
    destruct (memset_armv8 s0 a) as [insn|] eqn:IL.
    - rewrite (PS _ _ _ IL). rewrite (psi_invs_mz _ _ _ _ _ _ _ _ _ _ _ _ _ _ IL). reflexivity.
    - destruct (psi_prog s0 a) as [insn|] eqn:IL2; [|reflexivity].
      apply (psi_code_split _ _ _ IL2) in IL. clear IL2.
      unfold posix_spawnattr_init_armv8 in IL.
      destruct a as [|q]; [discriminate IL|].
      repeat (destruct q as [q|q|]; try discriminate IL); reflexivity. }
  rewrite XE. unfold psi_invs0.
  apply satisfies_all_transfer with (p1 := memset_armv8)
    (I1 := mz_invs0 (psi_frame sp mem raddr x29) d c n (sp ⊖ 16) 0x14952c).
  - exact PS.
  - intros a s0 t0 _ N0. unfold mz_invs0, make_invs. rewrite N0. reflexivity.
  - intros a s0 t0 H N0. unfold mz_exits, make_exits in H. rewrite N0 in H. discriminate H.
  - intros a s0 t0 insn IL. unfold mz_invs0, make_invs. rewrite (PS _ _ _ IL), IL.
    rewrite !(psi_invs_mz _ _ _ _ _ _ _ _ _ _ _ _ _ _ IL). reflexivity.
  - reflexivity.
  - reflexivity.
  - intros xs1 t1 START. assert (START2: startof t1 xs1 = (Addr 0x118400, s)) by (rewrite START; exact ENTRY). clear START.
    eapply memset_zva_partial_correctness; try eassumption. apply prog_subset_refl.
Qed.

Theorem posix_spawnattr_init_partial_correctness:
  ∀ prog s sp mem raddr d x29 t xs'
    (PROG: prog_subset psi_prog prog)
    (ENTRY: startof t xs' = (Addr 0x149518, s))
    (MDL: models arm8typctx s)
    (SP: s R_SP = sp) (MEM: s V_MEM64 = mem) (X30: s R_X30 = raddr)
    (X0: s R_X0 = d) (X29: s R_X29 = x29)
    (LOW: 4096 <= d) (NW: d + 336 < 2^64),
  satisfies_all prog (psi_invs1 sp mem raddr x29 d 0 336) (psi_exits1 sp mem raddr x29 d 0 336) (xs'::t).
Proof.
  intros.
  eapply satisfies_all_pmono with (p1:=psi_prog). exact PROG.
    intros a s1 t1 EXIT NOCODE. unfold psi_invs1, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X29 LOW NW START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; try assumption; try (change (2^64) with 18446744073709551616 in *; lia).
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply psi_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as (X0 & MEM & SP & X30 & X29 & LOW & NW).
  pose proof (MDL1 R_SP 64 eq_refl) as SP64. rewrite SP in SP64. simpl in SP64.
  pose proof (MDL1 R_X30 64 eq_refl) as R64. rewrite X30 in R64. simpl in R64.
  pose proof (MDL1 R_X29 64 eq_refl) as X2964. rewrite X29 in X2964. simpl in X2964.
  do 5 arm8_step.
  match goal with |- nextinv _ _ _ _ ((_, ?st) :: _) => set (s2 := st) end.
  eapply models_after_steps. eassumption. apply psi_welltyped. intro MDL2.
  eapply (perform_call 0). reflexivity.
  intros. eapply memset_zva_correct_in_psi;
    first [ eassumption | reflexivity ].
  all: assert (A1: s2 R_X1 = 0) by reflexivity; assert (A2: s2 R_X2 = 336) by reflexivity; rewrite A1, A2.
  reflexivity.
  intros.
  assert (MDL': models arm8typctx s').
    eapply preservation_exec_prog; try eassumption. apply psi_welltyped.
  set (t' := t2++t0++_::t) in *. clearbody s2 t'.
  clear - PRE MDL' SP64 R64 X2964 LOW NW.
  rename MDL' into MDL. rename t' into t. rename s' into s.
  destruct_inv 64 PRE.
  all: unfold memset_post in PRE; destruct PRE as (RX0 & RSP & RX30 & BYTES & OTHER).
  all: repeat arm8_step.
  all: unfold psi_post; splits; try assumption; try reflexivity.
  all: first [ apply N.mod_small; assumption
             | intros a A O; apply OTHER; [exact A | lia] ].
Qed.

