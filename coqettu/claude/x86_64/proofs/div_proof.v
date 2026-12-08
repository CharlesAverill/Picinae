(* div -- int division with remainder (musl x86_64, C)

   SEMANTICS
   ---------
   musl's div (src/stdlib/div.c):  div_t div(int num, int den)
   { return (div_t){ num/den, num%den }; }
   compiled to MOV EAX,EDI; CDQ; IDIV ESI; SHL RDX,32; OR RAX,RDX; RET: the
   8-byte div_t is returned in RAX with the quotient in the low half.

   The proof cuts the program right after the IDIV (0x164efd): stepping the
   SHL/OR over the symbolic SDIVIDE/SMOD terms made the kernel check at Qed
   run for over 40 minutes (ROADMAP); with the cut, the second segment starts
   from an invariant that states RAX and RDX as plain values.

   SPECIFICATION (man 3 div, Linux man-pages 6.9.1, paraphrased)
   ------------------------------------------------------------
     div_t div(int numerator, int denominator);
     computes numerator/denominator and returns the quotient and remainder;
     the quotient is rounded toward zero and quot*denominator + rem =
     numerator.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            div at 0x64ef8 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/div_amd64.v.  IDIV is lifted as
            64-bit SDIVIDE/SMOD (Z.quot/Z.rem); the #DE fault (den = 0 or
            INT_MIN/-1) is not modeled, so the result is meaningful under C's
            precondition.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = num, RSI = den (their low 32 bits).  No precondition.
   Output:  At the RET (0x164f04): RAX = q + 2^32 r where q, r are the 32-bit
            two's complement encodings of Z.quot and Z.rem of toZ 32 num and
            toZ 32 den (div_spec); RSP and RBX, RBP, R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.div_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.proofs.divs_proof.
Open Scope N.

Lemma scast_32_64: forall n, n < 2^32 -> scast 32 64 n = if n <? 2^31 then n else n + (2^64 - 2^32).
Proof.
  intros n NB. unfold scast, toZ, ofZ, canonicalZ. change (Z.pred (Z.of_N 32)) with 31%Z.
  change (2 ^ Z.of_N 32)%Z with 4294967296%Z. change (2 ^ 31)%Z with 2147483648%Z.
  change (2 ^ Z.of_N 64)%Z with 18446744073709551616%Z.
  change (2^32) with 4294967296 in *. change (2^31) with 2147483648.
  change (2^64) with 18446744073709551616.
  destruct (N.ltb_spec n 2147483648) as [H|H].
  - rewrite (Z.mod_small (Z.of_N n + 2147483648)) by lia.
    replace (Z.of_N n + 2147483648 - 2147483648)%Z with (Z.of_N n) by lia.
    rewrite Z.mod_small by lia. apply N2Z.id.
  - rewrite <- (Z.mod_unique (Z.of_N n + 2147483648) 4294967296 1
              (Z.of_N n + 2147483648 - 4294967296)) by lia.
    rewrite <- (Z.mod_unique (Z.of_N n + 2147483648 - 4294967296 - 2147483648)
              18446744073709551616 (-1) (Z.of_N n + 18446744073709551616 - 4294967296)) by lia.
    lia.
Qed.

Lemma cdq_join: forall n, n < 2^32 ->
  N.lor (((N.shiftr (scast 32 64 n) 32) mod 2^32 << 32) mod 2^64) n = scast 32 64 n.
Proof.
  intros n NB. rewrite (scast_32_64 n NB). destruct (n <? 2^31).
  - rewrite N.shiftr_div_pow2, N.div_small by exact NB. reflexivity.
  - rewrite N.shiftr_div_pow2.
    replace (n + (2^64 - 2^32)) with (n + (2^32 - 1) * 2^32) by reflexivity.
    rewrite N.div_add by discriminate. rewrite N.div_small by exact NB.
    change ((0 + (2^32 - 1)) mod 2^32) with (2^32 - 1).
    rewrite (N.mod_small (N.shiftl _ 32)) by (rewrite N.shiftl_mul_pow2; reflexivity).
    rewrite lor_shl by exact NB. lia.
Qed.

Lemma shl32_mod: forall x, (x << 32) mod 2^64 = (x mod 2^32) * 2^32.
Proof.
  intros. rewrite N.shiftl_mul_pow2. change (2^64) with (2^32 * 2^32). apply N.mul_mod_distr_r; discriminate.
Qed.

Lemma ofZ_lt: forall w z, ofZ w z < 2^w.
Proof.
  intros. unfold ofZ. apply N2Z.inj_lt. rewrite Z2N.id by (apply Z.mod_pos_bound; lia).
  rewrite N2Z.inj_pow. apply Z.mod_pos_bound. lia.
Qed.

Lemma ofZ_64_32: forall z, ofZ 64 z mod 2^32 = ofZ 32 z.
Proof. intro z. exact (ofZ_hi_lo 32 z). Qed.

Lemma pack32: forall q r, q < 2^32 -> N.lor q (r * 2^32) = q + 2^32 * r.
Proof. intros q r Q. rewrite N.lor_comm, <- N.shiftl_mul_pow2, lor_shl by exact Q. rewrite N.add_comm, N.mul_comm. reflexivity. Qed.

Definition dquot (n d:N) := Z.quot (toZ 32 (n mod 2^32)) (toZ 32 (d mod 2^32)).
Definition drem (n d:N) := Z.rem (toZ 32 (n mod 2^32)) (toZ 32 (d mod 2^32)).
Definition div_spec (n d:N) := ofZ 32 (dquot n d) + 2^32 * ofZ 32 (drem n d).

Definition div1_exit (t:trace) :=
  match t with (Addr a,_)::_ => a =? 0x164f04 | _ => false end.

Definition div1_invs (s0:store) (n d:N) (t:trace) :=
  match t with (Addr a,s)::_ =>
    if a =? 0x164ef8 then Some (s R_RDI = n /\ s R_RSI = d /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else if a =? 0x164efd then
      Some (s R_RAX = ofZ 32 (dquot n d) /\ s R_RDX = ofZ 32 (drem n d) /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else if a =? 0x164f04 then Some (s R_RAX = div_spec n d /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
    else None
  | _ => None end.

Theorem div_correct:
  forall prog s t s' x' n d (P: prog_subset div_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x164ef8, s)) (MDL: models x64typctx s)
         (Nn: s R_RDI = n) (D: s R_RSI = d),
  satisfies_all prog (div1_invs s n d) div1_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' n d P ENTRY MDL Nn D.
  eapply satisfies_all_pmono; [exact P| |].
  { intros a s1 t1 EXIT NOCODE; unfold div1_invs, div1_exit in *.
    repeat match goal with |- context [a =? ?e] => destruct (N.eqb_spec a e) as [->|_] end;
    first [discriminate NOCODE | discriminate EXIT | reflexivity]. }
  intros [x1 s1] t1 START; rewrite ENTRY in START.
  apply prove_invs.
  simpl; rewrite START; x64_step; conj_tac; apply callee_saved_eq_refl.
  intros tt1 aa1 ss1 tt2 UT SPL PRE.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption; [exact div_amd64.welltyped|]; intro MDL1.
  destruct_inv 64 PRE.
  - destruct PRE as [Nn' [D' [RSP CS]]].
    x64_step. x64_step. x64_step.
    rewrite !N.shiftr_0_r, !N.mod_mod by discriminate.
    rewrite cdq_join by (apply N.mod_lt; discriminate).
    unfold sbop2. rewrite !toZ_scast_up by discriminate.
    split. apply ofZ_64_32. split. apply ofZ_64_32. conj_tac.
  - destruct PRE as [RAX [RDX [RSP CS]]].
    repeat x64_step.
    split; [|conj_tac].
    rewrite shl32_mod, (N.mod_small (ofZ 32 (drem n d))) by apply ofZ_lt.
    unfold div_spec. apply pack32, ofZ_lt.
Qed.
