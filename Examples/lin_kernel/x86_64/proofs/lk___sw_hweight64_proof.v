(* __sw_hweight64 -- software population count of a 64-bit word
   (Linux 6.18.67, arch/x86/lib/hweight.S, x86_64)

   SEMANTICS
   ---------
   __sw_hweight64(w) returns the number of set bits of the 64-bit w with the SWAR
   method: 2-bit counts (w - ((w >> 1) & 0x5555555555555555)), 4-bit counts (masks 0x3333...33),
   8-bit counts (masks 0x0f0f...0f), then a multiply by 0x0101010101010101 sums the bytes into the
   top byte.  It is assembly, not lib/hweight.c, and saves RDI and RDX so that call sites patched
   by the popcount ALTERNATIVE see every register except RAX preserved.

   SPECIFICATION (see ../POSTCONDITIONS.md, "__sw_hweight64")
   -----------------------------------------------------------
   At the RET: RAX = popcount (RDI), and RDI, RDX and RSP are
   restored; memory differs from the entry memory only in the two 8-byte save slots
   at rsp - 8 (RDI) and rsp - 16 (RDX).  sw_hweight64_preserves_regs: no other general register is assigned.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol __sw_hweight64 at 0xffffffff81677190 (94 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk___sw_hweight64_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = w = x, RSP = rsp, RDX = rdx, memory m.  No precondition.
   Output:  At the RET (0xffffffff816771ed), sw_hweight64_invs.
   Proof:   one invariant after each SWAR stage (gc1, gc2, gc3).  lk_swar.v splits the
            word into bytes (bytes_of) and shows each stage acts on each byte alone
            (swar_popcount); the per-byte facts are checked on all 256 bytes (bf), and the
            final multiply-and-shift is the sum of the eight byte counts (mul_top64, mul8).
   sw_hweight64_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk___sw_hweight64_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_swar lk_stack.
Open Scope N.

Theorem sw_hweight64_nwc: forall s2 s1, lk___sw_hweight64_amd64 s1 = lk___sw_hweight64_amd64 s2.
Proof. reflexivity. Qed.

Theorem sw_hweight64_welltyped: welltyped_prog x64typctx lk___sw_hweight64_amd64.
Proof. exact welltyped. Qed.

Theorem sw_hweight64_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk___sw_hweight64_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition sw_hweight64_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816771ed => true
  | _ => false
  end | _ => false end.

(* Every register but RAX, RDX, RDI and RSP is never assigned; RDX, RDI and RSP are
   restored (sw_hweight64_invs at the RET).  The popcount ALTERNATIVE call sites rely on this. *)
Theorem sw_hweight64_preserves_regs:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15; R_RSI; R_RCX; R_R8; R_R9; R_R10; R_R11] ->
  forall_endstates lk___sw_hweight64_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition gc1 (x:N) := x - N.land (N.shiftr x 1) 0x5555555555555555.
Definition gc2 (c:N) := N.land c 0x3333333333333333 + N.land (N.shiftr c 2) 0x3333333333333333.
Definition gc3 (c:N) := N.land (c + N.shiftr c 4) 0x0f0f0f0f0f0f0f0f.

Definition sw_hweight64_invs (x rsp rdx:N) (m:memory) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81677190 => Some (s R_RDI = x /\ s R_RSP = rsp /\ s R_RDX = rdx /\ s V_MEM64 = m)
  | 0xffffffff816771b2 => Some (s R_RDI = gc1 x /\ s R_RDX = 0x3333333333333333 /\ s R_RSP = rsp ⊖ 16 /\ s V_MEM64 = pushed2 m rsp x rdx)
  | 0xffffffff816771c2 => Some (s R_RAX = gc2 (gc1 x) /\ s R_RSP = rsp ⊖ 16 /\ s V_MEM64 = pushed2 m rsp x rdx)
  | 0xffffffff816771d9 => Some (s R_RAX = gc3 (gc2 (gc1 x)) /\ s R_RSP = rsp ⊖ 16 /\ s V_MEM64 = pushed2 m rsp x rdx)
  | 0xffffffff816771ed => Some (s R_RAX = popcount x /\ s R_RSP = rsp /\ s R_RDI = x /\ s R_RDX = rdx /\ s V_MEM64 = pushed2 m rsp x rdx)
  | _ => None
  end | _ => None end.

Lemma gc1_ok: forall x, x < 2^64 -> msub 64 x (N.land (N.shiftr x 1) 6148914691236517205) = gc1 x.
Proof.
  intros x XL. unfold gc1.
  assert (LE: N.land (N.shiftr x 1) 6148914691236517205 <= x).
    etransitivity. apply N.land_le_l. rewrite N.shiftr_div_pow2. change (2^1) with 2. lia.
  rewrite msub_sub by exact LE. apply N.mod_small. lia.
Qed.

Lemma gc_pop: forall x, x < 2^64 -> gc3 (gc2 (gc1 x)) = W (map popcount (bytes_of 8 x)).
Proof.
  intros x XL. pose proof (swar_popcount 8 x) as H. cbv zeta in H.
  change (256 ^ N.of_nat 8) with (2^64) in H. rewrite (N.mod_small x) in H by exact XL.
  change (W (repeat 85 8)) with 6148914691236517205 in H. change (W (repeat 51 8)) with 3689348814741910323 in H.
  change (W (repeat 15 8)) with 1085102592571150095 in H. exact H.
Qed.

Lemma mul8: forall d0 d1 d2 d3 d4 d5 d6 d7,
  d0 <= 8 -> d1 <= 8 -> d2 <= 8 -> d3 <= 8 -> d4 <= 8 -> d5 <= 8 -> d6 <= 8 -> d7 <= 8 ->
  ((d0 + 256 * (d1 + 256 * (d2 + 256 * (d3 + 256 * (d4 + 256 * (d5 + 256 * (d6 + 256 * (d7 + 256 * 0)))))))) * 72340172838076673) mod 18446744073709551616 / 72057594037927936 = d0 + (d1 + (d2 + (d3 + (d4 + (d5 + (d6 + (d7 + 0))))))).
Proof.
  intros.
  assert (EQ: (d0 + 256 * (d1 + 256 * (d2 + 256 * (d3 + 256 * (d4 + 256 * (d5 + 256 * (d6 + 256 * (d7 + 256 * 0)))))))) * 72340172838076673 =
    (1*(d0) + 256*(d0 + d1) + 65536*(d0 + d1 + d2) + 16777216*(d0 + d1 + d2 + d3) + 4294967296*(d0 + d1 + d2 + d3 + d4) + 1099511627776*(d0 + d1 + d2 + d3 + d4 + d5) + 281474976710656*(d0 + d1 + d2 + d3 + d4 + d5 + d6) + 72057594037927936*(d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7)) + (1*(d1 + d2 + d3 + d4 + d5 + d6 + d7) + 256*(d2 + d3 + d4 + d5 + d6 + d7) + 65536*(d3 + d4 + d5 + d6 + d7) + 16777216*(d4 + d5 + d6 + d7) + 4294967296*(d5 + d6 + d7) + 1099511627776*(d6 + d7) + 281474976710656*(d7)) * 18446744073709551616) by ring.
  rewrite EQ, N.Div0.mod_add, N.mod_small by lia.
  symmetry. apply (N.div_unique _ _ _ (1*(d0) + 256*(d0 + d1) + 65536*(d0 + d1 + d2) + 16777216*(d0 + d1 + d2 + d3) + 4294967296*(d0 + d1 + d2 + d3 + d4) + 1099511627776*(d0 + d1 + d2 + d3 + d4 + d5) + 281474976710656*(d0 + d1 + d2 + d3 + d4 + d5 + d6))). lia. lia.
Qed.

Lemma mul_top64: forall x, x < 2^64 ->
  (W (map popcount (bytes_of 8 x)) * 72340172838076673) mod 2^64 >> 56 = popcount x.
Proof.
  intros x XL. rewrite (popcount_bytes_of 8 x) by exact XL.
  pose proof (bytes_of_bytes 8 x) as B. revert B.
  cbn [bytes_of map W fold_right].
  generalize (x mod 256) (x/256 mod 256) (x/256/256 mod 256) (x/256/256/256 mod 256)
    (x/256/256/256/256 mod 256) (x/256/256/256/256/256 mod 256) (x/256/256/256/256/256/256 mod 256)
    (x/256/256/256/256/256/256/256 mod 256).
  intros b0 b1 b2 b3 b4 b5 b6 b7 B.
  unfold bytes in B. repeat match goal with H: Forall _ (_ :: _) |- _ => inversion H; subst; clear H end.
  repeat match goal with H: ?b < 256 |- _ =>
    let P := fresh "P" in destruct (bf b H) as [_ [_ [_ [_ P]]]]; revert P; generalize (popcount b); intros ? ?; clear H end.
  rewrite N.shiftr_div_pow2. change (2^56) with 72057594037927936. change (2^64) with 18446744073709551616.
  apply mul8; assumption.
Qed.

Theorem sw_hweight64_correct_lift:
  forall s t s' x' x rsp rdx m
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81677190,s))
         (MDL: models x64typctx s)
         (X: s R_RDI = x) (RSP: s R_RSP = rsp) (RDX: s R_RDX = rdx) (MEM: s V_MEM64 = m),
  satisfies_all lk___sw_hweight64_amd64 (sw_hweight64_invs x rsp rdx m) sw_hweight64_exit ((x',s')::t).
Proof.
  intros.
  assert (RL: rsp < 2^64) by (rewrite <- RSP; apply (MDL R_RSP 64), eq_refl).
  assert (DL: rdx < 2^64) by (rewrite <- RDX; apply (MDL R_RDX 64), eq_refl).
  assert (XL: x < 2^64) by (rewrite <- X; apply (MDL R_RDI 64), eq_refl).
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 RL DL XL. rename t1 into t.
  destruct_inv 64 PRE.
  all: try destruct PRE as [X [RSP [RDX MEM]]].
  all: try destruct PRE as [DI [DX [RSP MEM]]].
  all: try destruct PRE as [AX [RSP MEM]].
  all: repeat x64_step; unfold pushed2 in *.
    split. apply gc1_ok, XL. repeat split; reflexivity.
    split. reflexivity. split; assumption.
    split. reflexivity. split; assumption.
    split. rewrite gc_pop by exact XL. apply mul_top64, XL.
    split. reflexivity.
    split. apply pop2_a, XL. split. apply pop2_b, DL. reflexivity.
Qed.

(* Sanity checks. *)
Example sw_hweight64_ex1: gc3 (gc2 (gc1 (2^64-1))) * 72340172838076673 mod 2^64 / 2^56 = 64. Proof. vm_compute. reflexivity. Qed.
Example sw_hweight64_ex2: popcount 0x8000000000000001 = 2. Proof. reflexivity. Qed.

Theorem sw_hweight64_correct:
  forall prog (SUB: lk___sw_hweight64_amd64 ⊆2 prog)
         s t s' x' x rsp rdx m
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81677190,s))
         (MDL: models x64typctx s)
         (X: s R_RDI = x) (RSP: s R_RSP = rsp) (RDX: s R_RDX = rdx) (MEM: s V_MEM64 = m),
  satisfies_all prog (sw_hweight64_invs x rsp rdx m) sw_hweight64_exit ((x',s')::t).
Proof. intros. lift_to_prog lk___sw_hweight64_amd64 sw_hweight64_invs sw_hweight64_correct_lift. Qed.
