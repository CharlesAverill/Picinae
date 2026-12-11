(* gcd -- Returns the greatest common divisor of a and b; gcd(a, 0) = a and gcd(0, b) = b (the function returns a | b when either is zero)
   (Linux 6.18.67, lib/math/gcd.c, x86_64)

   SEMANTICS
   ---------
   Returns the greatest common divisor of a and b; gcd(a, 0) = a and gcd(0, b) = b (the
   function returns a | b when either is zero).

   SPECIFICATION (see ../POSTCONDITIONS.md, "gcd")
   -----------------------------------------
   rax = N.gcd A B on every return, for all 64-bit A and B (no precondition). The proof
   covers the code as linked: the static-branch site at 0xffffffff816274a0 is a NOP, which
   falls into binary_gcd (the __ffs path); the even/odd fallback after 0xffffffff816274f0 is
   reached only if the jump label is patched at boot, and is not covered.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol gcd at 0xffffffff81627490 (180 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_gcd_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = A, rsi = B. Output: rax.
   Proof:
     t = gtz A B = ctz(A | B), computed as the lifted TZCNT computes it. At
     0xffffffff816274d0: b is odd, a is nonzero and 2^t * gcd a b = gcd A B (gcd_entry
     establishes this after b >>= ctz b; gcd_step and N.gcd_sub_diag_r keep it). Exits: r &
     -r = 2^t (isolate) when the odd part reaches 1, and b << t when a = b.
   gcd_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_gcd_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_tzcnt.
Open Scope N.


Theorem gcd_nwc: forall s2 s1, lk_gcd_amd64 s1 = lk_gcd_amd64 s2.
Proof. reflexivity. Qed.

Theorem gcd_welltyped: welltyped_prog x64typctx lk_gcd_amd64.
Proof. exact welltyped. Qed.

Theorem gcd_preserves_memory:
  forall_endstates lk_gcd_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem gcd_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_gcd_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(** Bit and gcd arithmetic *)

Lemma low_zero_mod: forall x t, (forall j, j < t -> N.testbit x j = false) -> x mod 2^t = 0.
Proof.
  intros x t L. apply N.bits_inj_0. intro j. destruct (N.lt_ge_cases j t).
  rewrite N.mod_pow2_bits_low by assumption. apply L; assumption.
  rewrite N.mod_pow2_bits_high by assumption. reflexivity.
Qed.

Lemma tz_split: forall x t, (forall j, j < t -> N.testbit x j = false) -> x = (x >> t) * 2^t.
Proof.
  intros x t L. rewrite N.shiftr_div_pow2.
  rewrite (N.div_mod x (2^t)) at 1 by (apply N.pow_nonzero; discriminate).
  rewrite low_zero_mod by assumption. rewrite N.add_0_r. apply N.mul_comm.
Qed.

Lemma tz_odd: forall x t, N.testbit x t = true -> N.odd (x >> t) = true.
Proof. intros. rewrite <- N.bit0_odd, N.shiftr_spec', N.add_0_l. assumption. Qed.

Lemma odd_ndiv2: forall b, N.odd b = true -> ~ (2 | b).
Proof.
  intros b O [c E]. subst b. rewrite N.odd_mul in O. change (N.odd 2) with false in O.
  rewrite Bool.andb_false_r in O. discriminate.
Qed.

Lemma gcd_double: forall a b, N.odd b = true -> N.gcd (2*a) b = N.gcd a b.
Proof.
  intros a b O. apply N.divide_antisym.
  - apply N.gcd_greatest. 2: apply N.gcd_divide_r.
    apply N.gauss with 2. apply N.gcd_divide_l.
    set (g := N.gcd (2*a) b). set (h := N.gcd g 2).
    assert (H2: (h | 2)) by apply N.gcd_divide_r.
    assert (Hg: (h | b)) by (eapply N.divide_trans; [apply N.gcd_divide_l|apply N.gcd_divide_r]).
    assert (HL: h <= 2) by (apply N.divide_pos_le; [lia|exact H2]).
    assert (HZ: h <> 0) by (intro Z; apply N.gcd_eq_0 in Z; lia).
    destruct (N.eq_dec h 2) as [E|E]. rewrite E in Hg. exfalso; exact (odd_ndiv2 b O Hg). lia.
  - apply N.gcd_greatest. apply N.divide_mul_r. apply N.gcd_divide_l. apply N.gcd_divide_r.
Qed.

Lemma gcd_pow2: forall a b k, N.odd b = true -> N.gcd (a * 2^k) b = N.gcd a b.
Proof.
  intros a b k O. induction k as [|k IH] using N.peano_ind. rewrite N.mul_1_r. reflexivity.
  rewrite N.pow_succ_r'. replace (a * (2 * 2^k)) with (2 * (a * 2^k)) by lia.
  rewrite gcd_double by assumption. exact IH.
Qed.

Lemma gcd_entry: forall A B t tb,
  (forall j, j < t -> N.testbit A j = false) -> (forall j, j < t -> N.testbit B j = false) ->
  (N.testbit A t = true \/ N.testbit B t = true) ->
  N.testbit B tb = true -> (forall j, j < tb -> N.testbit B j = false) ->
  2^t * N.gcd A (B >> tb) = N.gcd A B.
Proof.
  intros A B t tb LA LB TT TB LB2.
  assert (TL: t <= tb) by (destruct (N.lt_ge_cases tb t); [rewrite LB in TB by assumption; discriminate|assumption]).
  assert (EA := tz_split A t LA). assert (EB := tz_split B t LB).
  set (A1 := A >> t) in *. set (B1 := B >> t) in *.
  set (s := tb - t).
  assert (BS: B >> tb = B1 >> s) by (unfold B1, s; rewrite N.shiftr_shiftr; f_equal; lia).
  assert (LB1: forall j, j < s -> N.testbit B1 j = false)
    by (intros j J; unfold B1; rewrite N.shiftr_spec'; apply LB2; lia).
  assert (OB: N.odd (B1 >> s) = true)
    by (apply tz_odd; unfold B1; rewrite N.shiftr_spec'; replace (s + t) with tb by lia; exact TB).
  assert (EB1 := tz_split B1 s LB1).
  rewrite BS. rewrite EA at 1. rewrite gcd_pow2 by exact OB.
  rewrite EA, EB, N.gcd_mul_mono_r, N.mul_comm. f_equal.
  destruct (N.eq_dec s 0) as [S0|S0].
  - assert (G: N.gcd A1 B1 = N.gcd A1 (B1 >> s))
      by (rewrite EB1 at 1; rewrite S0, N.pow_0_r, N.mul_1_r, N.shiftr_0_r; reflexivity).
    first [rewrite G; reflexivity | rewrite <- G; reflexivity].
  - assert (OA: N.odd A1 = true).
      destruct TT as [T|T]. apply tz_odd. exact T.
      exfalso. assert (B0: N.testbit B1 0 = false) by (apply LB1; lia).
      unfold B1 in B0. rewrite N.shiftr_spec', N.add_0_l, T in B0. discriminate.
    assert (G: N.gcd A1 B1 = N.gcd A1 (B1 >> s))
      by (rewrite EB1 at 1; rewrite N.gcd_comm, gcd_pow2 by exact OA; apply N.gcd_comm).
    first [rewrite G; reflexivity | rewrite <- G; reflexivity].
Qed.

Lemma gcd_step: forall a b ta, N.odd b = true ->
  (forall j, j < ta -> N.testbit a j = false) -> N.gcd (a >> ta) b = N.gcd a b.
Proof.
  intros a b ta O L. rewrite (tz_split a ta L) at 2. symmetry. apply gcd_pow2. exact O.
Qed.

Lemma tb_split: forall c y n j, y < 2^n ->
  N.testbit (c * 2^n + y) j = if j <? n then N.testbit y j else N.testbit c (j - n).
Proof.
  intros c y n j Y. destruct (N.ltb_spec j n).
  - rewrite <- (N.mod_pow2_bits_low (c * 2^n + y) n j) by assumption.
    rewrite N.add_comm, N.mod_add by (apply N.pow_nonzero; discriminate).
    rewrite N.mod_small by assumption. reflexivity.
  - replace j with ((j - n) + n) at 1 by lia. rewrite <- N.shiftr_spec', N.shiftr_div_pow2. f_equal.
    symmetry. apply N.div_unique with y. assumption. lia.
Qed.

Lemma isolate: forall r t, r < 2^64 -> t < 64 -> N.testbit r t = true ->
  (forall j, j < t -> N.testbit r j = false) -> r .& msub 64 0 r = 2^t.
Proof.
  intros r t RB T64 RT RL.
  set (c := r >> (t+1)).
  assert (ER: r = c * 2^(t+1) + 2^t).
    rewrite (tz_split r t RL) at 1. assert (O := tz_odd r t RT).
    assert (D: r >> t = 2 * c + 1).
      unfold c. rewrite <- N.shiftr_shiftr, (N.shiftr_div_pow2 (r >> t) 1). change (2^1) with 2.
      rewrite (N.div_mod (r >> t) 2) at 1 by discriminate. rewrite <- N.bit0_mod, N.bit0_odd, O. reflexivity.
    rewrite D, N.pow_add_r. lia.
  assert (P1: 2^t < 2^(t+1)) by (apply N.pow_lt_mono_r; lia).
  assert (CK: c < 2^(63 - t)).
    assert (E64: 2^64 = 2^(63-t) * 2^(t+1)) by (rewrite <- N.pow_add_r; f_equal; lia).
    destruct (N.lt_ge_cases c (2^(63-t))). assumption. exfalso.
    assert (2^(63-t) * 2^(t+1) <= c * 2^(t+1)) by (apply N.mul_le_mono_r; assumption). lia.
  assert (NEG: msub 64 0 r = (2^(63-t) - 1 - c) * 2^(t+1) + 2^t).
    assert (E64: 2^64 = 2^(63-t) * 2^(t+1)) by (rewrite <- N.pow_add_r; f_equal; lia).
    unfold msub. rewrite (N.mod_small r) by assumption. rewrite N.add_0_l.
    assert (RP: 0 < r) by lia.
    rewrite N.mod_small by lia.
    rewrite E64, ER. rewrite !N.mul_sub_distr_r. rewrite N.mul_1_l.
    assert (c * 2^(t+1) <= 2^(63-t) * 2^(t+1) - 2^(t+1)).
      assert (c + 1 <= 2^(63-t)) by lia.
      assert ((c+1) * 2^(t+1) <= 2^(63-t) * 2^(t+1)) by (apply N.mul_le_mono_r; assumption). lia.
    assert (2^(t+1) = 2 * 2^t) by (rewrite N.pow_add_r, N.pow_1_r; lia). assert (0 < 2^(63-t)) by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate). assert (2^(t+1) <= 2^(63-t) * 2^(t+1)) by nia. lia.
  assert (LN: N.lnot c (63 - t) = 2^(63-t) - 1 - c).
    destruct (N.eq_dec (63 - t) 0) as [K0|K0].
      rewrite K0 in *. change (2^0) with 1 in CK. assert (C0: c = 0) by lia. rewrite C0. reflexivity.
    rewrite N.lnot_sub_low. rewrite N.ones_equiv. rewrite N.pred_sub. lia.
    destruct (N.eq_dec c 0) as [C0|CZ]. rewrite C0. change (N.log2 0) with 0. lia. apply N.log2_lt_pow2; lia.
  apply N.bits_inj. intro j. rewrite N.land_spec, NEG, ER at 1.
  rewrite !tb_split by assumption. rewrite N.pow2_bits_eqb.
  destruct (N.ltb_spec j (t+1)).
  - destruct (t =? j); reflexivity.
  - rewrite <- LN. destruct (N.lt_ge_cases (j - (t+1)) (63 - t)).
    + rewrite N.lnot_spec_low by assumption. destruct (N.testbit c (j - (t+1))); simpl;
      symmetry; apply N.eqb_neq; lia.
    + rewrite N.lnot_spec_high by assumption.
      replace (N.testbit c (j - (t+1))) with false. simpl. symmetry; apply N.eqb_neq; lia.
      symmetry. rewrite <- (N.mod_small c (2^(63-t))) by assumption. apply N.mod_pow2_bits_high. assumption.
Qed.

(* t = ctz(a | b), as the lifted TZCNT computes it *)
Definition gtz (A B:N) := fst (N.iter 65 (tz_step 64) (0, A .| B)).

Lemma gtz_facts: forall A B, A < 2^64 -> B < 2^64 -> A <> 0 ->
  gtz A B < 64 /\ N.testbit (A .| B) (gtz A B) = true /\ (forall j, j < gtz A B -> N.testbit (A .| B) j = false) /\
  (forall j, j < gtz A B -> N.testbit A j = false) /\ (forall j, j < gtz A B -> N.testbit B j = false) /\
  (N.testbit A (gtz A B) = true \/ N.testbit B (gtz A B) = true).
Proof.
  intros A B AB BB AZ.
  assert (RB: A .| B < 2^64) by (apply lor_bound; assumption).
  assert (RZ: A .| B <> 0) by (intro Z; apply N.lor_eq_0_l in Z; contradiction).
  destruct (tz_result 64 (A .| B) ltac:(lia) RB) as [_ TR]. destruct (TR RZ) as [R64 [RT RL]].
  change (N.succ 64) with 65 in R64, RT, RL. fold (gtz A B) in R64, RT, RL.
  split. exact R64. split. exact RT. split. exact RL.
  split. intros j J. assert (X := RL j J). rewrite N.lor_spec in X. apply Bool.orb_false_elim in X. apply X.
  split. intros j J. assert (X := RL j J). rewrite N.lor_spec in X. apply Bool.orb_false_elim in X. apply X.
  rewrite N.lor_spec in RT. apply Bool.orb_prop in RT. exact RT.
Qed.

Lemma gcd1: forall x, N.gcd x 1 = 1.
Proof. intro x. apply N.divide_1_r. apply N.gcd_divide_r. Qed.

Lemma gcd_le: forall A B, A <> 0 -> N.gcd A B <= A.
Proof. intros. apply N.divide_pos_le. lia. apply N.gcd_divide_l. Qed.

Definition gcd_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff816274b9 | 0xffffffff816274e3 | 0xffffffff816274ef => true
  | _ => false
  end | _ => false end.

Definition gcd_invs (A B rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81627490 => Some (s R_RDI = A /\ s R_RSI = B /\ s R_RSP = rsp)
  | 0xffffffff816274a2 => Some (s R_RDI = A /\ s R_RSI = B /\ s R_RAX = A .| B /\ s R_RSP = rsp /\
                            A <> 0 /\ B <> 0)
  | 0xffffffff816274d0 => Some (s R_RAX = A .| B /\ s R_RSP = rsp /\ A <> 0 /\ B <> 0 /\ A < 2^64 /\ B < 2^64 /\
                            exists a b, s R_RDI = a /\ s R_RSI = b /\ a <> 0 /\ N.odd b = true /\
                            2^(gtz A B) * N.gcd a b = N.gcd A B)
  | 0xffffffff816274e4 => Some (s R_RAX = A .| B /\ s R_RSP = rsp /\ A <> 0 /\ B <> 0 /\ A < 2^64 /\ B < 2^64 /\
                            2^(gtz A B) * s R_RSI = N.gcd A B)
  | 0xffffffff816274b9 | 0xffffffff816274e3 | 0xffffffff816274ef =>
      Some (s R_RAX = N.gcd A B /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem gcd_correct_lift:
  forall s t s' x' A B rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627490,s))
         (MDL: models x64typctx s)
         (RDI: s R_RDI = A) (RSI: s R_RSI = B) (RSP: s R_RSP = rsp),
  satisfies_all lk_gcd_amd64 (gcd_invs A B rsp) gcd_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [RDI [RSI RSP]].
    repeat x64_step; scan_subst; scan_bc.
    split; [|reflexivity]. subst A. rewrite N.lor_0_l, N.gcd_0_l. reflexivity.
    split; [|reflexivity]. subst B. rewrite N.lor_0_r, N.gcd_0_r. reflexivity.
    repeat split; assumption. }
  (* tzcnt rcx, rsi; b >>= ctz b *)
  { destruct PRE as [RDI [RSI [RAX [RSP [AZ BZ]]]]].
    assert (BB: s1 R_RSI < 2^64) by (apply (MDL1 R_RSI 64); reflexivity).
    destruct (tz_result 64 (s1 R_RSI) ltac:(lia) BB) as [_ TR]. destruct (TR ltac:(rewrite RSI; exact BZ)) as [R64 [RT RL]].
    set (tb := fst (N.iter (N.succ 64) (tz_step 64) (0, s1 R_RSI))) in *.
    change (N.succ 64) with 65 in tb.
    eapply NIStep; [reflexivity|reflexivity|].
    intros c1 s2 x1 XS.
    apply tzcnt64_rsi_rcx_exec in XS. cbv zeta in XS. destruct XS as [-> RST].
    rewrite RST, exitof_none. simpl (0xffffffff816274a2 + 5). fold tb.
    assert (AB: A < 2^64) by (rewrite <- RDI; apply (MDL1 R_RDI 64); reflexivity).
    rewrite RSI in BB, RT, RL.
    destruct (gtz_facts A B AB BB AZ) as [T64 [TT [TL [LA [LB TAB]]]]].
    assert (EN := gcd_entry A B (gtz A B) tb LA LB TAB RT RL).
    repeat x64_step.
    (* b >> tb = 1 *)
    apply N.eqb_eq in BC. rewrite BC, gcd1, N.mul_1_r in EN.
      split; [|assumption]. rewrite <- EN. apply isolate; [apply lor_bound; assumption|assumption..].
    (* loop *)
    repeat (split; [reflexivity || assumption|]).
      exists A, (B >> tb). split. assumption. split. reflexivity. split. assumption.
      split. apply tz_odd. exact RT. rewrite N.shiftl_1_l. exact EN. }
  (* loop head: tzcnt rcx, rdi; a >>= ctz a *)
  { destruct PRE as [RAX [RSP [AZ [BZ [AB [BB [a [b [RDI [RSI [aZ [OB EQ]]]]]]]]]]]].
    assert (aB: a < 2^64) by (rewrite <- RDI; apply (MDL1 R_RDI 64); reflexivity).
    assert (bB: b < 2^64) by (rewrite <- RSI; apply (MDL1 R_RSI 64); reflexivity).
    destruct (tz_result 64 (s1 R_RDI) ltac:(lia) ltac:(rewrite RDI; exact aB)) as [_ TR].
    destruct (TR ltac:(rewrite RDI; exact aZ)) as [R64 [RT RL]].
    set (ta := fst (N.iter (N.succ 64) (tz_step 64) (0, s1 R_RDI))) in *.
    change (N.succ 64) with 65 in ta.
    eapply NIStep; [reflexivity|reflexivity|].
    intros c1 s2 x1 XS.
    apply tzcnt64_rdi_rcx_exec in XS. cbv zeta in XS. destruct XS as [-> RST].
    rewrite RST, exitof_none. simpl (0xffffffff816274d0 + 5). fold ta.
    rewrite RDI in RT, RL.
    assert (GS := gcd_step a b ta OB RL). rewrite <- GS in EQ.
    assert (OA := tz_odd a ta RT).
    destruct (gtz_facts A B AB BB AZ) as [T64 [TT [TL _]]].
    assert (aL: a >> ta <= a).
      assert (E := tz_split a ta RL). assert (0 < 2^ta) by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate). nia.
    rewrite <- N.shiftl_1_l in EQ.
    repeat x64_step.
    (* a' = 1 *)
    apply N.eqb_eq in BC. rewrite BC, N.gcd_comm, gcd1, N.mul_1_r, N.shiftl_1_l in EQ.
      split; [|assumption]. rewrite <- EQ. apply isolate; [apply lor_bound; assumption|assumption..].
    (* a' = b *)
    apply N.eqb_eq in BC0. rewrite BC0, N.gcd_diag in EQ.
      repeat (split; [reflexivity || assumption|]). exact EQ.
    (* a' < b: swap *)
    apply N.ltb_lt in BC1. apply N.eqb_neq in BC0.
      repeat (split; [reflexivity || assumption|]).
      exists (b - (a >> ta)), (a >> ta). split. mlia. split. reflexivity. split. lia. split. exact OA.
      rewrite N.gcd_comm, N.gcd_sub_diag_r by lia. exact EQ.
    (* a' > b *)
    apply N.ltb_ge in BC1. apply N.eqb_neq in BC0.
      repeat (split; [reflexivity || assumption|]).
      exists ((a >> ta) - b), b. split. mlia. split. reflexivity. split. lia. split. exact OB.
      rewrite N.gcd_comm, N.gcd_sub_diag_r by lia. rewrite N.gcd_comm. exact EQ. }
  (* a = b: tzcnt rcx, rax; return b << ctz(r) *)
  { destruct PRE as [RAX [RSP [AZ [BZ [AB [BB EQ]]]]]].
    destruct (gtz_facts A B AB BB AZ) as [T64 _].
    eapply NIStep; [reflexivity|reflexivity|].
    intros c1 s2 x1 XS.
    apply tzcnt64_rax_rcx_exec in XS. cbv zeta in XS. destruct XS as [-> RST].
    rewrite RST, exitof_none. simpl (0xffffffff816274e4 + 5). rewrite RAX. fold (gtz A B).
    assert (GL := gcd_le A B AZ).
    repeat x64_step.
    split; [|assumption]. rewrite N.shiftl_mul_pow2, N.mul_comm, EQ. apply N.mod_small. lia. }
Qed.

Theorem gcd_correct:
  forall prog (SUB: lk_gcd_amd64 ⊆2 prog)
         s t s' x' A B rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627490,s))
         (MDL: models x64typctx s)
         (RDI: s R_RDI = A) (RSI: s R_RSI = B) (RSP: s R_RSP = rsp),
  satisfies_all prog (gcd_invs A B rsp) gcd_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_gcd_amd64 gcd_invs gcd_correct_lift. Qed.
