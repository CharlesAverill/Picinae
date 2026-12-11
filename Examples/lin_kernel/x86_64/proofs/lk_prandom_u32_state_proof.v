(* prandom_u32_state -- Combined Tausworthe step: each of the four u32 state words s1
   (Linux 6.18.67, lib/random32.c:53, x86_64)

   SEMANTICS
   ---------
   Combined Tausworthe step: each of the four u32 state words s1..s4 is replaced by
   TAUSWORTHE(s,a,b,c,d) with the constants from lib/random32.c

   SPECIFICATION (see ../POSTCONDITIONS.md, "prandom_u32_state")
   -------------------------------------------------------
   Returns s1^s2^s3^s4 of the new state and stores the four updated words at state, state+4,
   state+8, state+12

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol prandom_u32_state at 0xffffffff81618010 (121 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_prandom_u32_state_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = state pointer; result in eax
   Proof:
     entry: memory/rdi/rsp; exit: memory = pru_mem, rax = pru_ret
   pru_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_prandom_u32_state_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common.
Open Scope N.

Theorem pru_nwc: forall s2 s1, lk_prandom_u32_state_amd64 s1 = lk_prandom_u32_state_amd64 s2.
Proof. reflexivity. Qed.

Theorem pru_welltyped: welltyped_prog x64typctx lk_prandom_u32_state_amd64.
Proof. exact welltyped. Qed.

Theorem pru_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_prandom_u32_state_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* TAUSWORTHE(s, a, b, c, d) = ((s & c) << d) ^ (((s << a) ^ s) >> b), in u32 arithmetic *)
Definition taus (s a b c d:N) :=
  N.lxor (((s .& c) << d) mod 2^32) ((N.lxor ((s << a) mod 2^32) s) >> b).

Definition pru_s1 (m:memory) st := taus (m Ⓓ[st]) 6 13 4294967294 18.
Definition pru_s2 (m:memory) st := taus (m Ⓓ[4 + st]) 2 27 4294967288 2.
Definition pru_s3 (m:memory) st := taus (m Ⓓ[8 + st]) 13 21 4294967280 7.
Definition pru_s4 (m:memory) st := taus (m Ⓓ[12 + st]) 3 12 4294967168 13.

Definition pru_mem (m:memory) st :=
  m [Ⓓst := pru_s1 m st] [Ⓓ4 + st := pru_s2 m st] [Ⓓ8 + st := pru_s3 m st] [Ⓓ12 + st := pru_s4 m st].

Definition pru_ret (m:memory) st :=
  N.lxor (N.lxor (N.lxor (pru_s1 m st) (pru_s2 m st)) (pru_s3 m st)) (pru_s4 m st).

Lemma narrow: forall (m:memory) a k, k <= 4 -> getmem 64 LittleE k m a = (m Ⓓ[a]) mod 2^(k*8).
Proof. intros. rewrite getmem_mod. f_equal. lia. Qed.

Lemma mul4: forall x, x * 4 = x << 2. Proof. intro. rewrite N.shiftl_mul_pow2. reflexivity. Qed.
Lemma mul8: forall x, x * 8 = x << 3. Proof. intro. rewrite N.shiftl_mul_pow2. reflexivity. Qed.

Lemma enum32: forall j, j < 32 -> j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/
  j = 8 \/ j = 9 \/ j = 10 \/ j = 11 \/ j = 12 \/ j = 13 \/ j = 14 \/ j = 15 \/ j = 16 \/ j = 17 \/
  j = 18 \/ j = 19 \/ j = 20 \/ j = 21 \/ j = 22 \/ j = 23 \/ j = 24 \/ j = 25 \/ j = 26 \/ j = 27 \/
  j = 28 \/ j = 29 \/ j = 30 \/ j = 31.
Proof. intros. lia. Qed.

Lemma hb: forall x j, x < 2^32 -> 32 <= j -> N.testbit x j = false.
Proof. intros x j X J. rewrite <- (N.mod_small x (2^32)) by exact X. apply N.mod_pow2_bits_high. exact J. Qed.

Lemma b_xor: forall a b, a < 2^32 -> b < 2^32 -> N.lxor a b < 2^32.
Proof. intros. apply lxor_bound; assumption. Qed.
Lemma b_andr: forall a b, b < 2^32 -> a .& b < 2^32.
Proof. intros. eapply N.le_lt_trans. apply N.land_le_r. assumption. Qed.
Lemma b_shr: forall a k, a < 2^32 -> a >> k < 2^32.
Proof. intros. rewrite N.shiftr_div_pow2. eapply N.le_lt_trans. apply N.div_le_upper_bound.
  apply N.pow_nonzero; discriminate. assert (0 < 2^k) by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate).
  rewrite <- (N.mul_1_l a) at 1. apply N.mul_le_mono_r. lia. assumption. Qed.
Lemma b_mod: forall a, a mod 2^32 < 2^32. Proof. intros. apply N.mod_lt. discriminate. Qed.

Ltac bnd := repeat first [ apply b_xor | apply b_andr; reflexivity | apply b_shr | apply b_mod
                          | apply getmem_bound | assumption | reflexivity ].

Ltac tb_step := first
  [ rewrite N.lxor_spec | rewrite N.land_spec | rewrite N.shiftr_spec'
  | rewrite N.mod_pow2_bits_low by lia | rewrite N.mod_pow2_bits_high by lia
  | rewrite N.shiftl_spec_low by lia | rewrite N.shiftl_spec_high' by lia ].

Ltac bits_case :=
  repeat tb_step; cbn -[N.testbit];
  repeat match goal with |- context [N.testbit ?c ?k] =>
    let v := eval vm_compute in (N.testbit c k) in
    match v with true => change (N.testbit c k) with true | false => change (N.testbit c k) with false end end;
  cbn -[N.testbit];
  repeat match goal with H: ?x < 2^32 |- context [N.testbit ?x ?k] => rewrite (hb x k H) by lia end;
  cbn -[N.testbit];
  repeat match goal with |- context [N.testbit ?x ?k] =>
    let b := fresh in destruct (N.testbit x k) eqn:b; clear b end;
  reflexivity.

Ltac bits_solve :=
  apply N.bits_inj; let j := fresh "j" in intro j;
  let J := fresh "J" in destruct (N.lt_ge_cases j 32) as [J|J];
  [ let E := fresh "E" in pose proof (enum32 j J) as E; clear J;
    repeat (destruct E as [E|E]; [subst j; bits_case|]); subst j; bits_case
  | rewrite !hb by (bnd || lia); reflexivity ].

Lemma setmem_congr: forall w e l (m1 m2:memory) a v1 v2, m1 = m2 -> v1 = v2 ->
  setmem w e l m1 a v1 = setmem w e l m2 a v2.
Proof. intros. subst. reflexivity. Qed.

Definition pru_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81618088 => true
  | _ => false
  end | _ => false end.

Definition pru_invs (m st rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81618010 => Some (s V_MEM64 = m /\ s R_RDI = st /\ s R_RSP = rsp)
  | 0xffffffff81618088 => Some (s V_MEM64 = pru_mem m st /\ s R_RAX = pru_ret m st /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem pru_correct_lift:
  forall s t s' x' m st rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81618010,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI = st) (RSP: s R_RSP = rsp),
  satisfies_all lk_prandom_u32_state_amd64 (pru_invs m st rsp) pru_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [RDI RSP]].
    assert (SB: st < 2^64) by (rewrite <- RDI; apply (MDL1 R_RDI 64); reflexivity).
    repeat x64_step.
    assert (X1 := getmem_bound 64 LittleE 4 m st). assert (X2 := getmem_bound 64 LittleE 4 m (4 + st)).
    assert (X3 := getmem_bound 64 LittleE 4 m (8 + st)). assert (X4 := getmem_bound 64 LittleE 4 m (12 + st)).
    change (2^(4*8)) with (2^32) in X1, X2, X3, X4.
    rewrite (narrow m st 2), (narrow m (8 + st) 3), (narrow m (12 + st) 3) by lia.
    change (2*8) with 16. change (3*8) with 24. rewrite ?mul4, ?mul8.
    unfold pru_mem, pru_ret, pru_s1, pru_s2, pru_s3, pru_s4, taus.
    split. 2: split. 3: assumption.
    all: remember (m Ⓓ[st]) as A1 eqn:E1; remember (m Ⓓ[4+st]) as A2 eqn:E2;
      remember (m Ⓓ[8+st]) as A3 eqn:E3; remember (m Ⓓ[12+st]) as A4 eqn:E4;
      rewrite <- ?E1 in X1; rewrite <- ?E2 in X2; rewrite <- ?E3 in X3; rewrite <- ?E4 in X4.
    do 3 (f_equal; [|bits_solve]). f_equal. bits_solve.
    bits_solve. }
Qed.

Theorem pru_correct:
  forall prog (SUB: lk_prandom_u32_state_amd64 ⊆2 prog)
         s t s' x' m st rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81618010,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI = st) (RSP: s R_RSP = rsp),
  satisfies_all prog (pru_invs m st rsp) pru_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_prandom_u32_state_amd64 pru_invs pru_correct_lift. Qed.
