(* atoi -- convert a string to an int (musl x86_64, C)

   SEMANTICS
   ---------
   musl src/stdlib/atoi.c:

       int atoi(const char *s)
       {
           int n=0, neg=0;
           while (isspace( *s)) s++;
           switch ( *s) {
           case '-': neg=1;
           case '+': s++;
           }
           /* Compute n as a negative number to avoid overflow on INT_MIN */
           while (isdigit( *s))
               n = 10*n - ( *s++ - '0');
           return neg ? n : -n;
       }

   isspace/isdigit are inlined (the C locale: \t\n\v\f\r and ' ', '0'..'9');
   int arithmetic wraps modulo 2^32 in the binary (the C overflow is
   undefined; the model states the wrapped value).

   SPECIFICATION (man 3 atoi, Linux man-pages 6.9.1)
   ------------------------------------------------
     The atoi() function converts the initial portion of the string pointed
     to by nptr to int.  The behavior is the same as strtol(nptr, NULL, 10);
     except that atoi() does not detect errors.
     RETURN VALUE: The converted value or 0 on error.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            atoi at 0x33e40 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; Ghidra split the function at its leading JMP,
            so programs/atoi_amd64.v merges FUN_00133e64 (tools/merge_lift.py;
            tools/check_lift.py reports it complete).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = p; m = memory.  No precondition (partial correctness: the
            scan stops at the first non-digit).
   Output:  At the RET (0x133ebf): there are i0 (leading white space), a sign
            and k digits such that RAX = (neg ? n : -n) mod 2^32, where n =
            acc32 m q k is 10*n - digit accumulated over the k digits at q;
            memory, RSP and RBX, RBP, R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.atoi_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia Bool List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi.
Open Scope N.

Definition isspace_b (b:N) := ((9 <=? b) && (b <=? 13)) || (b =? 32).
Definition isdigit_b (b:N) := (48 <=? b) && (b <=? 57).

(* n after k digits at q: n' = 10*n - (c - '0') in 32-bit arithmetic *)
Fixpoint acc32_nat (m:memory) (q:N) (k:nat) : N :=
  match k with O => 0 | S k' => msub 32 (10 * acc32_nat m q k') (m Ⓑ[q ⊕ N.of_nat k'] - 48) end.
Definition acc32 m q k := acc32_nat m q (N.to_nat k).

Lemma acc32_0: forall m q, acc32 m q 0 = 0.
Proof. reflexivity. Qed.

Lemma acc32_succ: forall m q k, acc32 m q (k + 1) = msub 32 (10 * acc32 m q k) (m Ⓑ[q ⊕ k] - 48).
Proof.
  intros. unfold acc32. rewrite N2Nat.inj_add. simpl. rewrite Nat.add_1_r. simpl.
  rewrite N2Nat.id. reflexivity.
Qed.

(* leading white space i0, then an optional sign: neg and the digit start q *)
Definition prefix (m p i0 neg q:N) :=
  (forall j, j < i0 -> isspace_b (m Ⓑ[p ⊕ j]) = true) /\ isspace_b (m Ⓑ[p ⊕ i0]) = false /\
  ((m Ⓑ[p ⊕ i0] = 45 /\ neg = 1 /\ q = i0 + 1) \/ (m Ⓑ[p ⊕ i0] = 43 /\ neg = 0 /\ q = i0 + 1) \/
   (m Ⓑ[p ⊕ i0] <> 45 /\ m Ⓑ[p ⊕ i0] <> 43 /\ neg = 0 /\ q = i0)).

Definition digits (m q k:N) := forall j, j < k -> isdigit_b (m Ⓑ[q ⊕ j]) = true.

Lemma acc32_bound: forall m q k, acc32 m q k < 2^32.
Proof.
  intros m q k. unfold acc32. destruct (N.to_nat k) as [|k']. simpl. reflexivity.
  simpl. apply msub_lt.
Qed.

(* ---- byte facts, by evaluation over all 256 bytes ---- *)
Lemma byte_check: forall f : N -> bool, forallb f (map N.of_nat (seq 0 256)) = true ->
  forall b, b < 256 -> f b = true.
Proof.
  intros f H b B. rewrite forallb_forall in H. apply H. apply in_map_iff.
  exists (N.to_nat b). split. apply N2Nat.id. apply in_seq. lia.
Qed.

Ltac bytecheck :=
  intros b B; apply Bool.eqb_prop;
  match goal with |- Bool.eqb ?l ?r = true =>
    let f := eval pattern b in (Bool.eqb l r) in
    match f with ?g b => exact (byte_check g ltac:(vm_compute; reflexivity) b B) end end.

Lemma sx9: forall b, b < 256 -> (msub 32 (scast 8 64 b) 9 <? 4) = (9 <=? b) && (b <? 13).
Proof. bytecheck. Qed.
Lemma sx48: forall b, b < 256 -> (msub 32 (scast 8 64 b) 48 <? 9) = (48 <=? b) && (b <? 57).
Proof. bytecheck. Qed.
Lemma sx13: forall b, b < 256 -> (scast 8 64 b mod 2^32 =? 13) = (b =? 13).
Proof. bytecheck. Qed.
Lemma sx57: forall b, b < 256 -> (scast 8 64 b mod 2^32 =? 57) = (b =? 57).
Proof. bytecheck. Qed.
Lemma sx8: forall b, b < 256 -> (scast 8 64 b mod 2^8 =? b) = true.
Proof. intros b B. exact (byte_check (fun b => scast 8 64 b mod 2^8 =? b) ltac:(vm_compute; reflexivity) b B). Qed.
Lemma sxlo: forall b, b < 256 -> (implb (b <? 128) (scast 8 64 b =? b)) = true.
Proof. intros b B. exact (byte_check (fun b => implb (b <? 128) (scast 8 64 b =? b)) ltac:(vm_compute; reflexivity) b B). Qed.

Lemma isspace_iff: forall b, isspace_b b = true <-> (9 <= b <= 13 \/ b = 32).
Proof.
  intro b. unfold isspace_b. rewrite Bool.orb_true_iff, Bool.andb_true_iff, N.leb_le, N.leb_le, N.eqb_eq.
  tauto.
Qed.
Lemma isdigit_iff: forall b, isdigit_b b = true <-> 48 <= b <= 57.
Proof. intro b. unfold isdigit_b. rewrite Bool.andb_true_iff, N.leb_le, N.leb_le. tauto. Qed.

Lemma high32: forall x, x mod 2^32 .& 18446744069414584320 = 0.
Proof.
  intro x. apply N.bits_inj. intro i. rewrite N.land_spec, N.bits_0.
  destruct (N.lt_ge_cases i 32).
  - change 18446744069414584320 with (N.shiftl (N.ones 32) 32). rewrite N.shiftl_spec_low by lia.
    apply Bool.andb_false_r.
  - rewrite N.mod_pow2_bits_high by lia. reflexivity.
Qed.

Ltac sexact := match goal with H: ?T |- ?G => constr_eq T G; exact H end.
Ltac gb := apply (getmem_bound 64 LittleE 1).
Ltac sxnorm :=
  repeat match goal with
  | H: context [msub 32 (scast 8 64 ?b) 9 <? 4] |- _ => rewrite (sx9 b ltac:(gb)) in H
  | H: context [msub 32 (scast 8 64 ?b) 48 <? 9] |- _ => rewrite (sx48 b ltac:(gb)) in H
  | H: context [scast 8 64 ?b mod ?M =? 13] |- _ =>
      replace (scast 8 64 b mod M =? 13) with (b =? 13) in H by (symmetry; exact (sx13 b ltac:(gb)))
  | H: context [scast 8 64 ?b mod ?M =? 57] |- _ =>
      replace (scast 8 64 b mod M =? 57) with (b =? 57) in H by (symmetry; exact (sx57 b ltac:(gb)))
  | H: context [scast 8 64 ?b mod ?M =? ?c] |- _ =>
      replace (scast 8 64 b mod M) with b in H by (symmetry; apply N.eqb_eq; exact (sx8 b ltac:(gb)))
  end.

Lemma high32': forall x, x < 2^32 -> x .& 18446744069414584320 = 0.
Proof. intros x X. rewrite <- (N.mod_small x (2^32)) by exact X. apply high32. Qed.

(* normalize the byte tests of a branch condition on byte b *)
Ltac bnorm :=
  repeat match goal with
  | H: (_ && _) = true |- _ => apply andb_prop in H; destruct H
  | H: (_ && _) = false |- _ => apply Bool.andb_false_iff in H; destruct H
  | H: (_ <? _) = true |- _ => apply N.ltb_lt in H
  | H: (_ <? _) = false |- _ => apply N.ltb_ge in H
  | H: (_ <=? _) = true |- _ => apply N.leb_le in H
  | H: (_ <=? _) = false |- _ => apply N.leb_gt in H
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H
  | H: (_ =? _) = false |- _ => apply N.eqb_neq in H
  end.

Definition atoi_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x133ebf => true
  | _ => false end | _ => false end.

Definition atoi_post (s0:store) (m p:N) (s:store) :=
  (exists i0 neg q k, prefix m p i0 neg q /\ digits m (p ⊕ q) k /\ isdigit_b (m Ⓑ[p ⊕ q ⊕ k]) = false /\
     s R_RAX = if neg =? 0 then msub 32 0 (acc32 m (p ⊕ q) k) else acc32 m (p ⊕ q) k) /\
  s V_MEM64 = m /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s.

Definition atoi_invs (s0:store) (m p:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x133e40 => Some (s V_MEM64 = m /\ s R_RDI = p /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
  | 0x133e64 => Some (exists i, (forall j, j < i -> isspace_b (m Ⓑ[p ⊕ j]) = true) /\ s R_RDI = p ⊕ i /\
                      s V_MEM64 = m /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
  | 0x133eab => Some (exists i0 neg q k, prefix m p i0 neg q /\ digits m (p ⊕ q) k /\
                      s R_RDI = p ⊕ q ⊕ k /\ s R_RCX = neg /\ s R_RAX = acc32 m (p ⊕ q) k /\
                      s V_MEM64 = m /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
  | 0x133ebf => Some (atoi_post s0 m p s)
  | _ => None
  end | _ => None end.

Theorem atoi_correct:
  forall prog s t s' x' m p
         (ATOI: prog_subset atoi_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x133e40, s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (P: s R_RDI = p),
  satisfies_all prog (atoi_invs s m p) atoi_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m p ATOI ENTRY MDL MEM P.
  assert (PB: p < 2^64) by (rewrite <- P; apply (MDL R_RDI 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=atoi_amd64); [exact ATOI| |].
    intros a s1 t1 EXIT NOCODE. unfold atoi_invs.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  apply prove_invs.
  simpl. rewrite START. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption. apply atoi_amd64.welltyped. intro MDL1.
  clear - PRE MDL1 PB.
  destruct_inv 64 PRE.
  - destruct PRE as [MEM [RDI [RSP CS]]].
    repeat x64_step.
    exists 0. split. intros j J. lia.
    split. rewrite RDI, N.add_0_r, N.mod_small by exact PB. reflexivity.
    split. exact MEM. split. exact RSP. exact CS.
  - destruct PRE as [i [SP [RDI [MEM [RSP CS]]]]].
    assert (Bb: m Ⓑ[p ⊕ i] < 256) by apply (getmem_bound 64 LittleE 1).
    repeat x64_step.
    all: sxnorm; bc_norm; bnorm.
    all: lazymatch goal with
    | |- exists _, _ /\ _ = _ /\ _ =>
        exists (i + 1); split;
        [ intros j J; destruct (N.eq_dec j i) as [->|NE];
          [ apply isspace_iff; lia | apply SP; clear - J NE; lia ] |];
        split; [f_equal; clear; lia|]; conj_tac
    | _ =>
        assert (NS: isspace_b (m Ⓑ[p ⊕ i]) = false)
          by (destruct (isspace_b _) eqn:E; [exfalso; apply isspace_iff in E; lia | reflexivity]);
        first
        [ exists i, 0, (i + 1), 0; split;
          [ split; [exact SP|]; split; [exact NS|]; right; left; split; [assumption|]; split; reflexivity |]
        | exists i, 1, (i + 1), 0; split;
          [ split; [exact SP|]; split; [exact NS|]; left; split; [assumption|]; split; reflexivity |]
        | exists i, 0, i, 0; split;
          [ split; [exact SP|]; split; [exact NS|]; right; right; split; [assumption|]; split; [assumption|];
            split; reflexivity |] ];
        split; [intros j J; clear - J; lia|];
        split; [rewrite N.add_0_r, N.mod_mod by discriminate; f_equal; clear; lia|];
        conj_tac
    end.
    all: reflexivity.
  - destruct PRE as [i0 [neg [q [k [PF [DG [RDI [RCX [RAX [MEM [RSP CS]]]]]]]]]]].
    assert (NEG: neg = 0 \/ neg = 1)
      by (destruct PF as [_ [_ [[_ [-> _]]|[[_ [-> _]]|[_ [_ [-> _]]]]]]]; auto).
    assert (Bb: m Ⓑ[p ⊕ q ⊕ k] < 256) by gb.
    assert (AB: acc32 m (p ⊕ q) k < 2^32) by apply acc32_bound.
    destruct NEG as [-> | ->].
    all: repeat x64_step.
    all: try change (Npos (2^64)%positive) with (2^64) in *.
    all: sxnorm; bc_norm; bnorm.
    all: try match goal with H: ?a <> ?a |- _ => exfalso; exact (H eq_refl) end.
    all: lazymatch goal with
    | |- exists _ _ _ _, _ /\ _ /\ _ = _ /\ _ =>
        (* one more digit *)
        assert (DB: 48 <= m Ⓑ[p ⊕ q ⊕ k] <= 57) by lia;
        assert (SL: scast 8 64 (m Ⓑ[p ⊕ q ⊕ k]) = m Ⓑ[p ⊕ q ⊕ k])
          by (pose proof (sxlo _ Bb) as SL; rewrite (proj2 (N.ltb_lt (m Ⓑ[p ⊕ q ⊕ k]) 128) ltac:(lia)) in SL;
              apply N.eqb_eq, SL);
        eexists; eexists; exists q, (k + 1); split; [exact PF|];
        split; [ intros j J; destruct (N.eq_dec j k) as [->|NE];
                 [ apply isdigit_iff; exact DB | apply DG; clear - J NE; lia ] |];
        split; [rewrite N.add_mod_idemp_l by discriminate; f_equal; clear; lia|];
        split; [sexact|];
        split; [ rewrite SL, acc32_succ; unfold msub;
                 rewrite (N.mod_small (m Ⓑ[_])), (N.mod_small (m Ⓑ[_] - 48)) by (change (2^32) with 4294967296; lia);
                 f_equal; change (2^32) with 4294967296; lia |];
        conj_tac
    | _ =>
        assert (ND: isdigit_b (m Ⓑ[p ⊕ q ⊕ k]) = false)
          by (destruct (isdigit_b _) eqn:E; [exfalso; apply isdigit_iff in E; lia | reflexivity]);
        split; [ exists i0; eexists; exists q, k; split; [exact PF|]; split; [exact DG|]; split; [exact ND|];
                 rewrite ?(N.mod_small (acc32 _ _ _)) by exact AB; rewrite ?high32' by exact AB; rewrite ?N.lor_0_r; reflexivity |];
        conj_tac
    end.
Qed.
