(* __sw_hweight32 -- software population count of a 32-bit word
   (Linux 6.18.67, arch/x86/lib/hweight.S, x86_64)

   SEMANTICS
   ---------
   __sw_hweight32(w) returns the number of set bits of the 32-bit w with the SWAR
   method: 2-bit counts (w - ((w >> 1) & 0x55555555)), 4-bit counts (masks 0x33333333),
   8-bit counts (masks 0x0f0f0f0f), then a multiply by 0x01010101 sums the bytes into the
   top byte.  It is assembly, not lib/hweight.c, and saves RDX so that call sites patched
   by the popcount ALTERNATIVE see every register except RAX preserved.

   SPECIFICATION (see ../POSTCONDITIONS.md, "__sw_hweight32")
   -----------------------------------------------------------
   At the RET: RAX = popcount (EDI) (so RAX's upper half is 0), RDX and RSP are
   restored, and memory differs from the entry memory only in the 8-byte RDX save slot
   at rsp - 8.  sw_hweight32_preserves_regs: no other general register is assigned.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol __sw_hweight32 at 0xffffffff81677150 (56 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk___sw_hweight32_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   EDI = w (x = RDI mod 2^32), RSP = rsp, RDX = rdx, memory m.  No precondition.
   Output:  At the RET (0xffffffff81677187), sw_hweight32_invs.
   Proof:   one invariant after each SWAR stage (hc1, hc2, hc3).  lk_swar.v splits the
            word into bytes (bytes_of) and shows each stage acts on each byte alone
            (swar_popcount); the per-byte facts are checked on all 256 bytes (bf), and the
            final multiply-and-shift is the sum of the four byte counts (mul_top).
   sw_hweight32_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk___sw_hweight32_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_swar.
Open Scope N.

Theorem sw_hweight32_nwc: forall s2 s1, lk___sw_hweight32_amd64 s1 = lk___sw_hweight32_amd64 s2.
Proof. reflexivity. Qed.

Theorem sw_hweight32_welltyped: welltyped_prog x64typctx lk___sw_hweight32_amd64.
Proof. exact welltyped. Qed.

Theorem sw_hweight32_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk___sw_hweight32_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition sw_hweight32_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81677187 => true
  | _ => false
  end | _ => false end.

(* Every register but RAX, RDX and RSP is never assigned; RDX and RSP are restored
   (sw_hweight32_invs at the RET).  The popcount ALTERNATIVE call sites rely on this. *)
Theorem sw_hweight32_preserves_regs:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15; R_RDI; R_RSI; R_RCX; R_R8; R_R9; R_R10; R_R11] ->
  forall_endstates lk___sw_hweight32_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition hc1 (x:N) := x - N.land (N.shiftr x 1) 0x55555555.
Definition hc2 (c:N) := N.land c 0x33333333 + N.land (N.shiftr c 2) 0x33333333.
Definition hc3 (c:N) := N.land (c + N.shiftr c 4) 0x0f0f0f0f.

Definition sw_hweight32_invs (x rsp rdx:N) (m:memory) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81677150 => Some (s R_RDI mod 2^32 = x /\ s R_RSP = rsp /\ s R_RDX = rdx /\ s V_MEM64 = m)
  | 0xffffffff8167715f => Some (s R_RAX = hc1 x /\ s R_RSP = rsp ⊖ 8 /\ s V_MEM64 = m [Ⓠ rsp ⊖ 8 := rdx])
  | 0xffffffff81677171 => Some (s R_RAX = hc2 (hc1 x) /\ s R_RSP = rsp ⊖ 8 /\ s V_MEM64 = m [Ⓠ rsp ⊖ 8 := rdx])
  | 0xffffffff8167717d => Some (s R_RAX = hc3 (hc2 (hc1 x)) /\ s R_RSP = rsp ⊖ 8 /\ s V_MEM64 = m [Ⓠ rsp ⊖ 8 := rdx])
  | 0xffffffff81677187 => Some (s R_RAX = popcount x /\ s R_RSP = rsp /\ s R_RDX = rdx /\ s V_MEM64 = m [Ⓠ rsp ⊖ 8 := rdx])
  | _ => None
  end | _ => None end.

Lemma land_shiftr_low: forall r w M, M < 2^w ->
  N.land (N.shiftr r 1) M = N.land (N.shiftr (r mod 2^(w+1)) 1) M.
Proof.
  intros r w M HM. apply N.bits_inj; intro i. rewrite !N.land_spec, !N.shiftr_spec'.
  destruct (N.lt_ge_cases i w).
    rewrite N.mod_pow2_bits_low by lia. reflexivity.
    rewrite (bound_hibits_zero w M i) by assumption. rewrite !Bool.andb_false_r. reflexivity.
Qed.

Lemma hc1_ok: forall r, msub 32 r (N.land (N.shiftr r 1) 1431655765) = hc1 (r mod 2^32).
Proof.
  intro r. rewrite (land_shiftr_low r 31) by reflexivity. change (31+1) with 32.
  rewrite <- (msub_mod_l 32 32 r) by reflexivity.
  assert (XL: r mod 2^32 < 2^32) by (apply N.mod_lt; discriminate).
  revert XL. generalize (r mod 2^32). intros x XL. unfold hc1.
  assert (LE: N.land (N.shiftr x 1) 1431655765 <= x).
    etransitivity. apply N.land_le_l. rewrite N.shiftr_div_pow2. change (2^1) with 2. lia.
  rewrite msub_sub by exact LE. apply N.mod_small. lia.
Qed.

Lemma scast_small: forall v, v < 2^31 -> scast 32 64 v = v.
Proof.
  intros v V. unfold scast.
  assert (V32: v < 2^32) by (change (2^32) with (2*2^31); lia).
  rewrite (proj1 (toZ_nonneg 32 v)) by (rewrite N.mod_small by exact V32; exact V).
  rewrite N.mod_small by exact V32.
  rewrite ofZ_N2Z. apply N.mod_small. change (2^64) with (2^33*2^31). lia.
Qed.

Lemma hc3_low: forall c, hc3 c < 2^31.
Proof.
  intro c. unfold hc3. apply (N.le_lt_trans _ 252645135). apply N.land_le_r. reflexivity.
Qed.

Lemma hc_pop: forall x, x < 2^32 -> hc3 (hc2 (hc1 x)) = W (map popcount (bytes_of 4 x)).
Proof.
  intros x XL. pose proof (swar_popcount 4 x) as H. cbv zeta in H.
  change (256 ^ N.of_nat 4) with (2^32) in H. rewrite (N.mod_small x) in H by exact XL.
  change (W (repeat 85 4)) with 1431655765 in H. change (W (repeat 51 4)) with 858993459 in H.
  change (W (repeat 15 4)) with 252645135 in H. exact H.
Qed.

Lemma mul_top: forall x, x < 2^32 ->
  (W (map popcount (bytes_of 4 x)) * 16843009) mod 2^32 >> 24 = popcount x.
Proof.
  intros x XL. rewrite (popcount_bytes_of 4 x) by exact XL.
  pose proof (bytes_of_bytes 4 x) as B. revert B.
  cbn [bytes_of map W fold_right]. generalize (x mod 256) (x/256 mod 256) (x/256/256 mod 256) (x/256/256/256 mod 256).
  intros b0 b1 b2 b3 B. inversion B as [|? ? B0 Ba]; inversion Ba as [|? ? B1 Bb]; inversion Bb as [|? ? B2 Bc];
    inversion Bc as [|? ? B3 _]; subst.
  destruct (bf b0 B0) as [_ [_ [_ [_ P0]]]]. destruct (bf b1 B1) as [_ [_ [_ [_ P1]]]].
  destruct (bf b2 B2) as [_ [_ [_ [_ P2]]]]. destruct (bf b3 B3) as [_ [_ [_ [_ P3]]]].
  revert P0 P1 P2 P3. generalize (popcount b0) (popcount b1) (popcount b2) (popcount b3).
  intros d0 d1 d2 d3 P0 P1 P2 P3. rewrite N.shiftr_div_pow2. change (2^24) with 16777216. change (2^32) with 4294967296.
  lia.
Qed.

Theorem sw_hweight32_correct_lift:
  forall s t s' x' x rsp rdx m
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81677150,s))
         (MDL: models x64typctx s)
         (X: s R_RDI mod 2^32 = x) (RSP: s R_RSP = rsp) (RDX: s R_RDX = rdx) (MEM: s V_MEM64 = m),
  satisfies_all lk___sw_hweight32_amd64 (sw_hweight32_invs x rsp rdx m) sw_hweight32_exit ((x',s')::t).
Proof.
  intros.
  assert (RL: rsp < 2^64) by (rewrite <- RSP; apply (MDL R_RSP 64), eq_refl).
  assert (DL: rdx < 2^64) by (rewrite <- RDX; apply (MDL R_RDX 64), eq_refl).
  assert (XL: x < 2^32) by (rewrite <- X; apply N.mod_lt; discriminate).
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 RL DL XL. rename t1 into t.
  destruct_inv 64 PRE.
  all: try destruct PRE as [X [RSP [RDX MEM]]].
  all: try destruct PRE as [AX [RSP MEM]].
  all: repeat x64_step.
    split. rewrite hc1_ok. subst x. reflexivity. split; reflexivity.
    split. apply N.add_comm. split; assumption.
    split. reflexivity. split; assumption.
    split. rewrite N.shiftr_0_r, (N.mod_small (hc3 _) (2^32)) by (apply (N.lt_trans _ (2^31)); [apply hc3_low | reflexivity]).
      rewrite scast_small by apply hc3_low. change (scast 32 64 16843009) with 16843009.
      rewrite hc_pop by exact XL. apply mul_top, XL.
    repeat split; first [reflexivity | apply N.mod_small; assumption].
Qed.

(* Sanity checks. *)
Example sw_hweight32_ex1: hc3 (hc2 (hc1 0xffffffff)) * 16843009 mod 2^32 / 2^24 = 32. Proof. vm_compute. reflexivity. Qed.
Example sw_hweight32_ex2: popcount 0x80000001 = 2. Proof. reflexivity. Qed.

Theorem sw_hweight32_correct:
  forall prog (SUB: lk___sw_hweight32_amd64 ⊆2 prog)
         s t s' x' x rsp rdx m
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81677150,s))
         (MDL: models x64typctx s)
         (X: s R_RDI mod 2^32 = x) (RSP: s R_RSP = rsp) (RDX: s R_RDX = rdx) (MEM: s V_MEM64 = m),
  satisfies_all prog (sw_hweight32_invs x rsp rdx m) sw_hweight32_exit ((x',s')::t).
Proof. intros. lift_to_prog lk___sw_hweight32_amd64 sw_hweight32_invs sw_hweight32_correct_lift. Qed.
