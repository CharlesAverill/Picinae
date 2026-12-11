(* int_sqrt -- integer square root  (Linux 6.18.67, lib/math/int_sqrt.c, x86_64)

   SEMANTICS
   ---------
   int_sqrt(x) computes floor(sqrt(x)) digit by digit: m starts at the largest power
   of 4 <= x (1 << (__fls(x) & ~1), where __fls compiles to BSR), and each round tries
   to set the next bit of the root, subtracting when it fits.  x <= 1 returns x.

   SPECIFICATION (see ../POSTCONDITIONS.md, "int_sqrt")
   ------------------------------------------------
     lib/math/int_sqrt.c:
         /**
          * int_sqrt - computes the integer square root
          * @x: integer of which to calculate the sqrt
          *
          * Computes: floor(sqrt(x))
          */
   Postcondition: RAX = N.sqrt X (Rocq's floor square root), for every 64-bit X.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol int_sqrt at 0xffffffff81627660 (55 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_int_sqrt_amd64.v.  The
            lifter models BSR as a bounded Rep loop (65 steps down from 63);
            bsr_iter proves it yields N.log2 x.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = X.  No precondition.
   Output:  At the RET, RAX = N.sqrt X.
   Frame:   RSP is unchanged at the RET.  Memory and callee-saved registers are
            not modified.
   Loop invariant (0xffffffff8162767b): with P = 4^k (k <= 31), RAX = P,
     R8 = r*4P, RDI = X - r*r*4P and r*r*4P <= X < (r+1)*(r+1)*4P, i.e. r is the
     root of X with the low k+1 bit pairs dropped.
   int_sqrt_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_int_sqrt_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset.
Open Scope N.

Theorem int_sqrt_nwc: forall s2 s1, lk_int_sqrt_amd64 s1 = lk_int_sqrt_amd64 s2.
Proof. reflexivity. Qed.

Theorem int_sqrt_welltyped: welltyped_prog x64typctx lk_int_sqrt_amd64.
Proof. exact welltyped. Qed.

Theorem int_sqrt_preserves_memory:
  forall_endstates lk_int_sqrt_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem int_sqrt_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_int_sqrt_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* The lifted BSR: t starts at 63 and, 65 times, stays if x >> t <> 0 and else steps
   down by one.  For 0 < x < 2^64 it ends at log2 x. *)
Definition bsr_step (x t:N) := if x >> t =? 0 then msub 64 t 1 else t.

Lemma bsr_iter: forall x, 0 < x < 2^64 -> N.iter 65 (bsr_step x) 63 = N.log2 x.
Proof.
  intros x X.
  assert (L: N.log2 x <= 63) by (apply N.lt_succ_r, N.log2_lt_pow2; lia).
  assert (IT: forall j, j <= 64 -> N.iter j (bsr_step x) 63 = N.max (63 - j) (N.log2 x)).
    induction j as [|j IH] using N.peano_ind; intro J.
      simpl. symmetry. apply N.max_l. assumption.
    rewrite N.iter_succ, IH by lia. unfold bsr_step.
    destruct (N.lt_ge_cases (N.log2 x) (63 - j)) as [LT|GE].
      rewrite N.max_l by lia.
      replace (x >> (63 - j) =? 0) with true.
        rewrite msub_nowrap by (rewrite !N.mod_small; lia).
        rewrite !N.mod_small by lia. lia.
      symmetry. apply N.eqb_eq, N.shiftr_eq_0. lia.
      rewrite N.max_r by lia.
      replace (x >> N.log2 x =? 0) with false. lia.
      symmetry. apply N.eqb_neq. rewrite N.shiftr_div_pow2.
      intro H. apply N.div_small_iff in H. pose proof (N.log2_spec x). lia.
      apply N.pow_nonzero. discriminate.
  replace 65 with (N.succ 64) by reflexivity. rewrite N.iter_succ, IT by lia.
  rewrite N.max_r by lia. unfold bsr_step.
  replace (x >> N.log2 x =? 0) with false. reflexivity.
  symmetry. apply N.eqb_neq. rewrite N.shiftr_div_pow2.
  intro H. apply N.div_small_iff in H. pose proof (N.log2_spec x). lia.
  apply N.pow_nonzero. discriminate.
Qed.

Lemma sqrt_small: forall v, v <= 1 -> v = N.sqrt v.
Proof. intros v V. destruct (N.eqb_spec v 0) as [->|]. reflexivity. replace v with 1 by lia. reflexivity. Qed.

Lemma land62: forall n, n < 64 -> N.land n 62 = 2 * (n / 2).
Proof.
  intros n N64.
  assert (IN: In n (map N.of_nat (seq 0 64))).
    apply in_map_iff. exists (N.to_nat n). split. apply N2Nat.id. apply in_seq. lia.
  repeat destruct IN as [<-|IN]; [vm_compute; reflexivity..|destruct IN].
Qed.

Lemma isqrt_nowrap: forall r p q X, p * q = 2^31 -> X < 2^64 ->
  r*r*(4*(p*p)) <= X -> r*(4*(p*p)) + p*p < 2^64.
Proof.
  intros r p q X E1 XL LO.
  assert (P1: 1 <= p) by (destruct p; [discriminate E1|lia]).
  assert (Q1: 1 <= q) by (destruct q; [rewrite N.mul_0_r in E1; discriminate E1|lia]).
  assert (RQ: r < q).
    destruct (N.lt_ge_cases r q) as [|G]; [assumption|exfalso].
    assert (H1: p*q <= p*r) by (apply N.mul_le_mono_l; assumption).
    assert (H2: (p*q)*(p*q) <= (p*r)*(p*r)) by (apply N.mul_le_mono; assumption).
    rewrite E1 in H2. replace (r*r*(4*(p*p))) with (4*((p*r)*(p*r))) in LO by ring.
    change (2^64) with (4*(2^31*2^31)) in XL. lia.
  assert (PL: p <= 2^31) by (rewrite <- E1; rewrite <- (N.mul_1_r p) at 1; apply N.mul_le_mono_l; assumption).
  assert (H3: (r+1)*(4*(p*p)) <= q*(4*(p*p))) by (apply N.mul_le_mono_r; lia).
  replace (q*(4*(p*p))) with (4*p*(p*q)) in H3 by ring. rewrite E1 in H3.
  assert (H4: 4*p*2^31 <= 4*2^31*2^31) by (apply N.mul_le_mono_r; lia).
  assert (H5: 1 <= p*p) by nia.
  change (2^64) with (4*2^31*2^31). lia.
Qed.

(* One step of the digit-by-digit root: the subtract branch and the skip branch. *)
Lemma isqrt_take: forall r P X, r*r*(4*P) <= X < (r+1)*(r+1)*(4*P) ->
  P + r*(4*P) <= X - r*r*(4*P) ->
  (2*r+1)*(2*r+1)*P <= X < (2*r+1+1)*(2*r+1+1)*P /\
  X - r*r*(4*P) - P - r*(4*P) = X - (2*r+1)*(2*r+1)*P.
Proof. intros. nia. Qed.

Lemma isqrt_skip: forall r P X, r*r*(4*P) <= X < (r+1)*(r+1)*(4*P) ->
  X - r*r*(4*P) < P + r*(4*P) ->
  (2*r)*(2*r)*P <= X < (2*r+1)*(2*r+1)*P.
Proof. intros. nia. Qed.


Lemma msub2: forall d a b, a + b <= d -> d < 2^64 -> msub 64 (msub 64 d a) b = d - a - b.
Proof.
  intros.
  rewrite (msub_nowrap 64 a d) by (rewrite !N.mod_small; lia).
  rewrite (N.mod_small a), (N.mod_small d) by lia.
  rewrite msub_nowrap by (rewrite !N.mod_small; lia).
  rewrite !N.mod_small by lia. lia.
Qed.

Lemma ite_same: forall (b:bool) (x:N), (if b then x else x) = x.
Proof. destruct b; reflexivity. Qed.

Definition int_sqrt_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81627696 => true
  | _ => false
  end | _ => false end.

Definition int_sqrt_invs (X rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81627660 => Some (s R_RDI = X /\ s R_RSP = rsp)
  | 0xffffffff81627671 => Some (s R_RDI = X /\ 1 < X /\ s R_RAX = 1 /\ s R_R8 = 0 /\ s R_RSP = rsp)
  | 0xffffffff8162767b => Some (s R_RSP = rsp /\ X < 2^64 /\ exists r k,
                            k <= 31 /\ s R_RAX = 2^(2*k) /\ s R_R8 = r * 2^(2*k+2) /\
                            r * r * 2^(2*k+2) <= X < (r+1) * (r+1) * 2^(2*k+2) /\
                            s R_RDI = X - r * r * 2^(2*k+2))
  | 0xffffffff81627696 => Some (s R_RAX = N.sqrt X /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem int_sqrt_correct_lift:
  forall s t s' x' X rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627660,s))
         (MDL: models x64typctx s)
         (XX: s R_RDI = X) (RSP: s R_RSP = rsp),
  satisfies_all lk_int_sqrt_amd64 (int_sqrt_invs X rsp) int_sqrt_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.

  (* entry *)
  destruct PRE as [XX RSP].
  repeat x64_step.
    split. reflexivity. split.
    destruct (N.ltb_spec X 1), (N.eqb_spec X 1); simpl in BC; try discriminate; lia.
    repeat split; assumption.
    split; [|assumption].
    apply sqrt_small.
    destruct (N.ltb_spec X 1), (N.eqb_spec X 1); simpl in BC; try discriminate; lia.

  (* BSR *)
  destruct PRE as [XX [X1 [RAX [R8 RSP]]]].
  assert (XL: X < 2^64) by (rewrite <- XX; apply (MDL1 R_RDI 64), eq_refl).
  eapply NIStep; [reflexivity|reflexivity|].
  intros c s x0 XS.
  step_stmt XS. destruct XS as [XS _].
  rewrite (proj2 (N.eqb_neq X 0)) in XS by lia. simpl in XS.
  set (F := bsr_step X).
  apply exec_seq_none in XS.
  2: { intros c1 s0 x1 XR. eapply (rep_move_iter _ _ _ _ _ _ _ F) in XR.
       exact (proj1 XR). reflexivity. simpl; tauto.
       intro t0. eapply eval_exp_eq; [eval_exp_build|].
       rewrite !update_updated, !update_frame by discriminate. simpl.
       rewrite ?update_updated. unfold F, bsr_step. destruct (X >> t0 =? 0); reflexivity. }
  destruct XS as [c2 [s2 [XR XS]]].
  eapply (rep_move_iter _ _ _ _ _ _ _ F) in XR; [| reflexivity | simpl; tauto |].
  2: { intro t0. eapply eval_exp_eq; [eval_exp_build|].
       rewrite !update_updated, !update_frame by discriminate. simpl.
       rewrite ?update_updated. unfold F, bsr_step. destruct (X >> t0 =? 0); reflexivity. }
  destruct XR as [_ [-> ->]].
  rewrite !update_frame, update_updated in XS by discriminate.
  subst F. rewrite bsr_iter in XS by lia.
  step_stmt XS. destruct XS as [[RT ->] _].
  rewrite RT. simpl (0xffffffff81627671 + 4). rewrite exitof_none.
  repeat x64_step.
  assert (L2: N.log2 X < 64) by (apply N.log2_lt_pow2; lia).
  assert (LS: 2^(N.log2 X) <= X < 2^(N.succ (N.log2 X))) by (apply N.log2_spec; lia).
  split. assumption. split. assumption.
  exists 0, (N.log2 X / 2). rewrite land62 by assumption. rewrite N.shiftl_1_l.
  pose proof (N.div_mod (N.log2 X) 2 ltac:(discriminate)) as DM.
  split. lia.
  split. reflexivity.
  split. assumption.
  split. split. lia.
    replace ((0+1)*(0+1)*2^(2*(N.log2 X/2)+2)) with (2^(2*(N.log2 X/2)+2)) by lia.
    eapply N.lt_le_trans. apply LS. apply N.pow_le_mono_r. discriminate.
    pose proof (N.div_mod (N.log2 X) 2 ltac:(discriminate)).
    pose proof (N.mod_lt (N.log2 X) 2 ltac:(discriminate)). lia.
  lia.

  (* main loop *)
  destruct PRE as [RSP [XL [r [k [K [RAX [R8 [[LO HI] RDI]]]]]]]].
  assert (PK: 2^(2*k) = 2^k*2^k) by (rewrite <- N.pow_add_r; f_equal; lia).
  assert (PK2: 2^(2*k+2) = 4*(2^k*2^k)) by (rewrite N.pow_add_r, PK; apply N.mul_comm).
  assert (E1: 2^k * 2^(31-k) = 2^31) by (rewrite <- N.pow_add_r; f_equal; lia).
  rewrite PK in RAX. rewrite PK2 in R8, LO, HI, RDI.
  pose proof (isqrt_nowrap r (2^k) (2^(31-k)) X E1 XL LO) as NW.
  destruct (ex_intro (fun P => P = 2^k*2^k) _ eq_refl) as [P EP]. rewrite <- EP in *.
  destruct (ex_intro (fun M => M = P) _ eq_refl) as [M EM]. rewrite <- EM in RAX.
  destruct (ex_intro (fun Y => Y = r * (4*P)) _ eq_refl) as [Y EY]. rewrite <- EY in R8.
  destruct (ex_intro (fun D => D = X - r*r*(4*P)) _ eq_refl) as [D ED]. rewrite <- ED in RDI.
  assert (YH: Y >> 1 = 2*r*P).
    rewrite N.shiftr_div_pow2, EY. replace (r*(4*P)) with (2*r*P*2^1) by (change (2^1) with 2; lia).
    apply N.div_mul. discriminate.
  assert (MY: (M + Y) mod 2^64 = M + Y) by (apply N.mod_small; subst; lia).
  assert (YM: (2*r*P + M) mod 2^64 = 2*r*P + P) by (subst; rewrite N.mod_small; lia).
  assert (MS: M >> 2 = M / 4) by (rewrite N.shiftr_div_pow2; reflexivity).
  assert (DL: D < 2^64) by lia.
  repeat x64_step; rewrite ?YH, ?MY, ?YM, ?MS in *; change (2 .& 63 =? 0) with false in *;
    simpl negb in *; rewrite ?ite_same in *;
    destruct (N.ltb_spec (M+Y) D), (N.eqb_spec (M+Y) D), (N.eqb_spec (M/4) 0);
    simpl in BC, BC0; try discriminate; try (exfalso; lia).
  all: subst M Y D; rewrite ?EM, ?EY, ?ED in *.
  all: match goal with
  | |- _ = N.sqrt _ /\ _ =>
      (* m reached 1: k = 0 and the loop exits *)
      assert (KZ: k = 0) by (destruct (N.eq_dec k 0) as [|KN]; [assumption|exfalso;
         assert (2 <= 2^k) by (change 2 with (2^1) at 1; apply N.pow_le_mono_r; [discriminate|lia]);
         nia]);
      subst k; assert (P1: P = 1) by (rewrite EP; reflexivity); clear EP; subst P;
      split; [|assumption]; symmetry; apply N.sqrt_unique; rewrite <- N.add_1_r;
      first [ destruct (isqrt_take r 1 X (conj LO HI) ltac:(lia)) as [T _]; lia
            | pose proof (isqrt_skip r 1 X (conj LO HI) ltac:(lia)); lia ]
  | |- _ =>
      assert (KN: k <> 0) by (intro; subst k;
        match goal with NZ: _ / 4 <> 0 |- _ => apply NZ; rewrite EP; reflexivity end);
      assert (H2k: 2^k = 2*2^(k-1)) by (rewrite <- N.pow_succ_r'; f_equal; lia);
      assert (Q1: 2^(2*(k-1)) = 2^(k-1)*2^(k-1)) by (rewrite <- N.pow_add_r; f_equal; lia);
      assert (Q2: 2^(2*(k-1)+2) = P) by
        (rewrite N.pow_add_r, Q1, EP, H2k; change (2^2) with 4; lia);
      assert (Q3: P/4 = 2^(k-1)*2^(k-1)) by
        (symmetry; apply N.div_unique_exact; [discriminate| rewrite EP, H2k; lia]);
      split; [assumption|]; split; [assumption|];
      first
       [ exists (2*r+1), (k-1); rewrite Q1, Q2, Q3;
         destruct (isqrt_take r P X (conj LO HI) ltac:(lia)) as [T TE];
         split; [lia|]; split; [reflexivity|]; split; [lia|]; split; [exact T|];
         rewrite msub2 by lia; exact TE
       | exists (2*r), (k-1); rewrite Q1, Q2, Q3;
         pose proof (isqrt_skip r P X (conj LO HI) ltac:(lia)) as T;
         split; [lia|]; split; [reflexivity|]; split; [lia|]; split; [exact T|]; lia ]
  end.
Qed.

Theorem int_sqrt_correct:
  forall prog (SUB: lk_int_sqrt_amd64 ⊆2 prog)
         s t s' x' X rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627660,s))
         (MDL: models x64typctx s)
         (XX: s R_RDI = X) (RSP: s R_RSP = rsp),
  satisfies_all prog (int_sqrt_invs X rsp) int_sqrt_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_int_sqrt_amd64 int_sqrt_invs int_sqrt_correct_lift. Qed.
