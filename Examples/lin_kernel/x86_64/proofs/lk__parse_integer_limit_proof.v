(* _parse_integer_limit -- parse at most max_chars digits in a given base
   (Linux 6.18.67, lib/kstrtox.c, x86_64)

   SEMANTICS
   ---------
   _parse_integer_limit(s, base, p, max_chars) reads digits ('0'-'9', or a letter
   whose _tolower is 'a'-'f') with value < base, for at most max_chars characters.
   It accumulates res = res * base + digit modulo 2^64, sets KSTRTOX_OVERFLOW
   (bit 31) when the true value no longer fits in 64 bits, stores res to *p and
   returns the number of digits read OR the overflow bit.  It saves RBP and RBX on
   the stack.

   SPECIFICATION (see ../POSTCONDITIONS.md, "_parse_integer_limit")
   -----------------------------------------------------------------
   There is no kernel-doc; the specification is read from the C source.
   Postcondition pil_post: for some D <= max_chars, s[0, D) are digits in base b and
   either D = max_chars or s[D] is not one; *p (8 bytes) = V mod 2^64 where
   V = PV m s b D is the exact value of those digits; EAX = D + 2^31 * [V >= 2^64].
   Memory is otherwise only changed in the two save slots; RSP, RBX, RBP restored.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol _parse_integer_limit at 0xffffffff81626d70 (143 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk__parse_integer_limit_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s, ESI = base (b = RSI mod 2^32), RDX = p, RCX = max_chars,
            RSP = rsp, RBP = rbp, RBX = rbx.  Preconditions: b <= 16 (the overflow
            check is exact only up to base 16, as the source comment says);
            max_chars < 2^31 (the count must not reach the overflow bit);
            s[0, max_chars) and p[0, 8) are disjoint from the 16 bytes below rsp.
   Output:  At the RET, pil_post.
   Frame:   RBX and RBP are restored (in pil_post); the other callee-saved registers
            are not modified.
   Invariant: loop head 0xffffffff81626dac.  The digit classification is checked on
     all 256 bytes (chk_ok); the overflow test res > (2^64-1-val)/base is shown to
     be exact (ovf, flag_check).
   _parse_integer_limit_correct holds in any program that contains this function at
   its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk__parse_integer_limit_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset.
Open Scope N.

Theorem _parse_integer_limit_nwc: forall s2 s1, lk__parse_integer_limit_amd64 s1 = lk__parse_integer_limit_amd64 s2.
Proof. reflexivity. Qed.

Theorem _parse_integer_limit_welltyped: welltyped_prog x64typctx lk__parse_integer_limit_amd64.
Proof. exact welltyped. Qed.

Theorem _parse_integer_limit_preserves_callee_saved:
  forall v, In v [R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk__parse_integer_limit_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

(* Digit value as the C code computes it: '0'..'9', or _tolower(c) in 'a'..'f'. *)
Definition dval (c:N) : option N :=
  if (48 <=? c) && (c <=? 57) then Some (c - 48)
  else if (97 <=? N.lor c 32) && (N.lor c 32 <=? 102) then Some (N.lor c 32 - 87) else None.
Definition isdig (b c:N) := match dval c with Some v => v <? b | None => false end.
Definition dv (c:N) := match dval c with Some v => v | None => 0 end.

(* exact (unbounded) value of the first k digits *)
Fixpoint pval (m:memory) (s b:N) (k:nat) : N :=
  match k with O => 0 | S k' => pval m s b k' * b + dv (m Ⓑ[s ⊕ N.of_nat k']) end.
Definition PV m s b (k:N) := pval m s b (N.to_nat k).

Lemma PV_succ: forall m s b k, PV m s b (k+1) = PV m s b k * b + dv (m Ⓑ[s ⊕ k]).
Proof.
  intros. unfold PV. rewrite N2Nat.inj_add, Nat.add_1_r. simpl. rewrite N2Nat.id. reflexivity.
Qed.

Definition flag (V:N) := if 2^64 <=? V then 2^31 else 0.

(* memory after "push rbp; push rbx" *)
Definition pushed (m:memory) (rsp rbp rbx:N) :=
  setmem 64 LittleE 8 (setmem 64 LittleE 8 m (msub 64 rsp 8) rbp) (msub 64 rsp 16) rbx.

Lemma addM_inj: forall a x y, x < 2^64 -> y < 2^64 -> (a + x) mod 2^64 = (a + y) mod 2^64 -> x = y.
Proof.
  intros a x y X Y E.
  rewrite <- (N.Div0.add_mod_idemp_l a x), <- (N.Div0.add_mod_idemp_l a y) in E.
  pose proof (N.mod_lt a (2^64) ltac:(discriminate)) as AL.
  revert E AL. generalize (a mod 2^64). intros a' E AL.
  pose proof (N.div_mod (a'+x) (2^64) ltac:(discriminate)) as D1.
  pose proof (N.div_mod (a'+y) (2^64) ltac:(discriminate)) as D2.
  assert (Q1: (a'+x)/2^64 < 2) by (apply N.Div0.div_lt_upper_bound; lia).
  assert (Q2: (a'+y)/2^64 < 2) by (apply N.Div0.div_lt_upper_bound; lia).
  rewrite E in D1. revert D1 D2 Q1 Q2. generalize ((a'+x)/2^64), ((a'+y)/2^64), ((a'+y) mod 2^64).
  intros q1 q2 r D1 D2 Q1 Q2. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma sub8_16: forall rsp j, (msub 64 rsp 8 + j) mod 2^64 = (msub 64 rsp 16 + (j+8)) mod 2^64.
Proof.
  intros. unfold msub. rewrite !N.Div0.add_mod_idemp_l. f_equal.
  replace (8 mod 2^64) with 8 by reflexivity. replace (16 mod 2^64) with 16 by reflexivity.
  change (2^64) with 18446744073709551616. lia.
Qed.

Lemma pushed_read: forall m rsp rbp rbx s n k, k < n -> ~ overlap 64 s n (msub 64 rsp 16) 16 ->
  (pushed m rsp rbp rbx) Ⓑ[s ⊕ k] = m Ⓑ[s ⊕ k].
Proof.
  intros m rsp rbp rbx s n k K NO. unfold pushed.
  rewrite getmem_noverlap. apply getmem_noverlap.
  all: intros [i [j [I [J E]]]]; apply NO; replace i with 0 in E by lia;
       rewrite N.add_0_r, N.Div0.mod_mod in E.
    exists k, (j+8). split. assumption. split. lia. rewrite <- sub8_16. exact E.
    exists k, j. split. assumption. split. lia. exact E.
Qed.

Lemma slots_disjoint: forall rsp, ~ overlap 64 (msub 64 rsp 8) 8 (msub 64 rsp 16) 8.
Proof.
  intros rsp [i [j [I [J E]]]]. rewrite sub8_16 in E.
  apply addM_inj in E; change (2^64) with 18446744073709551616; lia.
Qed.

Lemma pop_rbx: forall m rsp rbp rbx p v, rbx < 2^64 ->
  ~ overlap 64 (msub 64 rsp 16) 16 p 8 ->
  (setmem 64 LittleE 8 (pushed m rsp rbp rbx) p v) Ⓠ[msub 64 rsp 16] = rbx.
Proof.
  intros m rsp rbp rbx p v BL NO. rewrite getmem_noverlap.
    unfold pushed. rewrite getmem_setmem by discriminate. apply N.mod_small, BL.
    intros [i [j [I [J E]]]]. apply NO. exists i, j. split. lia. split. assumption. exact E.
Qed.

Lemma pop_rbp: forall m rsp rbp rbx p v, rbp < 2^64 ->
  ~ overlap 64 (msub 64 rsp 16) 16 p 8 ->
  (setmem 64 LittleE 8 (pushed m rsp rbp rbx) p v) Ⓠ[msub 64 rsp 8] = rbp.
Proof.
  intros m rsp rbp rbx p v BL NO. rewrite getmem_noverlap.
    unfold pushed. rewrite getmem_noverlap by apply slots_disjoint.
    rewrite getmem_setmem by discriminate. apply N.mod_small, BL.
    intros [i [j [I [J E]]]]. apply NO. exists (i+8), j. split. lia. split. assumption.
    rewrite <- E. symmetry. apply sub8_16.
Qed.

Ltac ex256 c :=
  let IN := fresh "IN" in
  assert (IN: In c (map N.of_nat (seq 0 256))) by
    (apply in_map_iff; exists (N.to_nat c); split; [apply N2Nat.id | apply in_seq; lia]);
  repeat destruct IN as [<-|IN]; [vm_compute; reflexivity..|destruct IN].

(* the branch conditions of the digit classification, as the lift computes them *)
Definition tdig (c:N) := N.lor (if msub 32 c 48 <? 9 then 1 else 0) (if c =? 57 then 1 else 0).
Definition tlet (c:N) :=
  N.lxor (N.lor (if msub 32 (N.lor c 32) 97 <? 5 then 1 else 0) (if N.lor c 32 =? 102 then 1 else 0)) 1.
Definition oeq (a b:option N) :=
  match a, b with Some x, Some y => x =? y | None, None => true | _, _ => false end.
Lemma oeq_eq: forall a b, oeq a b = true -> a = b.
Proof. intros [x|] [y|]; simpl; try discriminate; [intro H; f_equal; apply N.eqb_eq, H | reflexivity]. Qed.
Definition chk (c:N) :=
  if tdig c =? 0 then
    if tlet c =? 0 then oeq (dval c) (Some (msub 32 (N.lor c 32) 87)) else oeq (dval c) None
  else oeq (dval c) (Some (msub 32 c 48)).
Lemma chk_ok: forall c, c < 256 -> chk c = true.
Proof. intros c C. ex256 c. Qed.

Lemma cls_dig: forall c p, c < 256 -> tdig c = N.pos p -> dval c = Some (msub 32 c 48).
Proof.
  intros c p C T. pose proof (chk_ok c C) as H. unfold chk in H. rewrite T in H.
  change (N.pos p =? 0) with false in H. apply oeq_eq, H.
Qed.
Lemma cls_let: forall c, c < 256 -> tdig c = 0 -> tlet c = 0 -> dval c = Some (msub 32 (N.lor c 32) 87).
Proof.
  intros c C T L. pose proof (chk_ok c C) as H. unfold chk in H. rewrite T, L in H. apply oeq_eq, H.
Qed.
Lemma cls_none: forall c p, c < 256 -> tdig c = 0 -> tlet c = N.pos p -> dval c = None.
Proof.
  intros c p C T L. pose proof (chk_ok c C) as H. unfold chk in H. rewrite T, L in H.
  change (N.pos p =? 0) with false in H. apply oeq_eq, H.
Qed.
Lemma dig_facts: forall b c v, dval c = Some v -> dv c = v /\ isdig b c = (v <? b).
Proof. intros b c v H. unfold dv, isdig. rewrite H. split; reflexivity. Qed.
Lemma none_facts: forall b c, dval c = None -> isdig b c = false.
Proof. intros b c H. unfold isdig. rewrite H. reflexivity. Qed.

Lemma land_hi: forall x, x < 2^64 -> N.land x 17293822569102704640 = x - x mod 2^60.
Proof.
  intros x X.
  replace (x - x mod 2^60) with (N.shiftl (N.shiftr x 60) 60) by
    (rewrite N.shiftl_mul_pow2, N.shiftr_div_pow2; pose proof (N.div_mod x (2^60) ltac:(discriminate)); lia).
  replace 17293822569102704640 with (N.shiftl (N.ones 4) 60) by reflexivity.
  apply N.bits_inj; intro i. rewrite N.land_spec.
  destruct (N.lt_ge_cases i 60).
    rewrite !N.shiftl_spec_low by lia. apply Bool.andb_false_r.
    rewrite !N.shiftl_spec_high by lia. rewrite N.shiftr_spec'. replace (i-60+60) with i by lia.
    destruct (N.lt_ge_cases (i-60) 4).
      rewrite N.ones_spec_low by lia. apply Bool.andb_true_r.
      rewrite N.ones_spec_high by lia. rewrite Bool.andb_false_r. symmetry.
      apply (bound_hibits_zero 64); [assumption|lia].
Qed.

Lemma flag_cases: forall x, (flag x = 0 /\ x < 2^64) \/ (flag x = 2^31 /\ 2^64 <= x).
Proof. intro x. unfold flag. destruct (N.leb_spec (2^64) x); [right|left]; split; (reflexivity || lia). Qed.
Lemma flag01: forall x, flag x = 0 \/ flag x = 2^31.
Proof. intro x. destruct (flag_cases x) as [[F _]|[F _]]; [left|right]; exact F. Qed.

Lemma flag_nocheck: forall V b v, b <= 16 -> v < b ->
  (N.land V 17293822569102704640 =? 0) = true -> flag (V*b+v) = flag V.
Proof.
  intros V b v B16 VB H. apply N.eqb_eq in H.
  destruct (flag_cases V) as [[F L]|[F L]]; rewrite F; unfold flag.
  - rewrite land_hi in H by assumption.
    assert (V < 2^60) by (pose proof (N.mod_lt V (2^60) ltac:(discriminate)); lia).
    destruct (N.leb_spec (2^64) (V*b+v)); [|reflexivity]. exfalso.
    change (2^64) with 18446744073709551616 in *. change (2^60) with 1152921504606846976 in *. nia.
  - destruct (N.leb_spec (2^64) (V*b+v)); [reflexivity|]. exfalso. nia.
Qed.

Lemma qexp: forall v b, v < b -> b <= 16 ->
  ((N.lor ((N.shiftl 0 64) mod 2^128) (N.lnot v 64)) / b) mod 2^64 = (2^64 - 1 - v) / b.
Proof.
  intros v b VB B. rewrite N.shiftl_0_l, N.Div0.mod_0_l, N.lor_0_l.
  rewrite lnot_sub_low2 by (change (2^64) with 18446744073709551616; lia).
  rewrite N.ones_equiv. replace (N.pred (2^64) - v) with (2^64 - 1 - v) by lia.
  apply N.mod_small. apply (N.le_lt_trans _ (2^64 - 1 - v)).
  apply N.div_le_upper_bound. lia. nia. lia.
Qed.

Lemma ovf: forall V b v, 0 < b -> v < b -> b <= 16 -> ((2^64 - 1 - v)/b < V <-> 2^64 <= V*b + v).
Proof.
  intros V b v B VB B16. change (2^64) with 18446744073709551616. split; intro H.
    destruct (N.lt_ge_cases (2^64 - 1 - v) (b*V)) as [LT|LE]. nia.
    apply N.div_le_lower_bound in LE; nia.
    apply N.div_lt_upper_bound; nia.
Qed.

Lemma flag_check: forall V b v, 0 < b -> v < b -> b <= 16 -> V < 2^64 ->
  flag (V*b+v) = if (2^64-1-v)/b <? V then 2^31 else 0.
Proof.
  intros V b v B VB B16 VL. unfold flag.
  destruct (N.leb_spec (2^64) (V*b+v)) as [H|H];
    destruct (N.ltb_spec ((2^64-1-v)/b) V) as [H'|H']; try reflexivity.
    apply (ovf V b v B VB B16) in H. lia.
    apply (ovf V b v B VB B16) in H'. lia.
Qed.

Lemma grow_flag: forall V b v, 0 < b -> 2^64 <= V -> flag (V*b+v) = 2^31.
Proof. intros. unfold flag. destruct (N.leb_spec (2^64) (V*b+v)). reflexivity. nia. Qed.

Lemma lor_flag: forall k f, k < 2^31 -> (f = 0 \/ f = 2^31) -> N.lor (k + f) (2^31) = k + 2^31.
Proof.
  intros k f K F. assert (L: N.lor k (2^31) = k + 2^31).
    apply lor_plus. apply N.bits_inj_0. intro i. rewrite N.land_spec, N.pow2_bits_eqb.
    destruct (N.eqb_spec 31 i) as [<-|]. rewrite (bound_hibits_zero 31 k 31) by (assumption || lia).
    reflexivity. apply Bool.andb_false_r.
  destruct F as [ -> | -> ]. rewrite N.add_0_r. exact L.
  rewrite <- L, <- N.lor_assoc, N.lor_diag. reflexivity.
Qed.

Lemma r8_step: forall k f, k + 1 < 2^31 -> (f = 0 \/ f = 2^31) -> (1 + k + f) mod 2^32 = k + 1 + f.
Proof.
  intros k f K F. replace (k + 1 + f) with (1 + k + f) by lia. apply N.mod_small.
  destruct F as [ -> | -> ]; change (2^32) with 4294967296; change (2^31) with 2147483648 in *; lia.
Qed.

Lemma r8_cmov: forall k f, k + 1 < 2^31 -> (f = 0 \/ f = 2^31) ->
  (1 + N.lor (k + f) (2^31)) mod 2^32 = k + 1 + 2^31.
Proof.
  intros k f K F. rewrite lor_flag by (lia || assumption).
  replace (k + 1 + 2^31) with (1 + (k + 2^31)) by lia. apply N.mod_small.
  change (2^32) with 4294967296; change (2^31) with 2147483648 in *; lia.
Qed.

Lemma end_iff: forall k maxc, k < maxc -> maxc < 2^64 ->
  (msub 64 maxc 1 =? k mod 2^64) = (k + 1 =? maxc).
Proof.
  intros k maxc K M. rewrite (N.mod_small k) by lia.
  replace (msub 64 maxc 1) with (maxc - 1).
    destruct (N.eqb_spec (maxc-1) k), (N.eqb_spec (k+1) maxc); try reflexivity; lia.
  unfold msub. replace (maxc + (2^64 - 1 mod 2^64)) with ((maxc - 1) + 1 * 2^64)
    by (replace (1 mod 2^64) with 1 by reflexivity; lia).
  rewrite N.Div0.mod_add. symmetry. apply N.mod_small. lia.
Qed.

(* lia without the register equations and the memory model hypotheses *)
Ltac lia3 :=
  repeat match goal with
  | H: ?s _ = _ |- _ => match type of s with store => clear H end
  | H: models _ _ |- _ => clear H
  | H: MemAcc _ _ _ _ _ |- _ => clear H
  end; lia.

Definition pil_post (m:memory) (s b p maxc rsp rbp rbx:N) (st:store) :=
  exists D, D <= maxc /\ (forall j, j < D -> isdig b (m Ⓑ[s ⊕ j]) = true) /\
    (D = maxc \/ isdig b (m Ⓑ[s ⊕ D]) = false) /\
    st V_MEM64 = setmem 64 LittleE 8 (pushed m rsp rbp rbx) p (PV m s b D mod 2^64) /\
    st R_RAX = D + flag (PV m s b D) /\
    st R_RSP = rsp /\ st R_RBX = rbx /\ st R_RBP = rbp.

Definition pil_exit (t:trace) :=
  match t with (Addr x,_)::_ => match x with
  | 0xffffffff81626dfe => true
  | _ => false
  end | _ => false end.

Definition pil_invs (m s bs p maxc rsp rbp rbx:N) (t:trace) :=
  let b := bs mod 2^32 in
  match t with (Addr x,st)::_ => match x with
  | 0xffffffff81626d70 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = bs /\ st R_RDX = p /\
                            st R_RCX = maxc /\ st R_RSP = rsp /\ st R_RBP = rbp /\ st R_RBX = rbx)
  | 0xffffffff81626dac => Some (st V_MEM64 = pushed m rsp rbp rbx /\ st R_RBX = p /\
                            st R_RSP = msub 64 rsp 16 /\ st R_R9 = b /\ st R_R10 = b /\
                            st R_R11 = 0xf000000000000000 /\ st R_RBP = s ⊕ maxc /\
                            exists k, st R_RDI = s ⊕ k /\ k < maxc /\
                            (forall j, j < k -> isdig b (m Ⓑ[s ⊕ j]) = true) /\
                            st R_RSI = PV m s b k mod 2^64 /\ st R_R8 = k + flag (PV m s b k))
  | 0xffffffff81626dfe => Some (pil_post m s b p maxc rsp rbp rbx st)
  | _ => None
  end | _ => None end.

Theorem _parse_integer_limit_correct_lift:
  forall st t st' x' m s bs p maxc rsp rbp rbx
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81626d70,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (BS: st R_RSI = bs) (P: st R_RDX = p)
         (MC: st R_RCX = maxc) (RSP: st R_RSP = rsp) (RBP: st R_RBP = rbp) (RBX: st R_RBX = rbx)
         (B16: bs mod 2^32 <= 16) (MCL: maxc < 2^31)
         (NOS: ~ overlap 64 s maxc (msub 64 rsp 16) 16)
         (NOP: ~ overlap 64 (msub 64 rsp 16) 16 p 8),
  satisfies_all lk__parse_integer_limit_amd64 (pil_invs m s bs p maxc rsp rbp rbx) pil_exit ((x',st')::t).
Proof.
  intros.
  assert (RL: rsp < 2^64) by (rewrite <- RSP; apply (MDL R_RSP 64), eq_refl).
  assert (BXL: rbx < 2^64) by (rewrite <- RBX; apply (MDL R_RBX 64), eq_refl).
  assert (BPL: rbp < 2^64) by (rewrite <- RBP; apply (MDL R_RBP 64), eq_refl).
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 B16 MCL NOS NOP RL BXL BPL. rename t1 into t.
  destruct_inv 64 PRE.

  destruct PRE as [MEM [S [BS [P [MC [RSP [RBP RBX]]]]]]].
  assert (SL: s < 2^64) by (rewrite <- S; apply (MDL1 R_RDI 64), eq_refl).
  repeat x64_step.
    (* max_chars = 0 *)
    apply N.eqb_eq in BC. rewrite BC in *. exists 0. split. reflexivity. split. intros j J. destruct j; discriminate.
    split. left. reflexivity.
    split. change (PV m s (bs mod 2^32) 0) with 0. rewrite N.Div0.mod_0_l. reflexivity.
    split. reflexivity.
    split. first [reflexivity | apply N.mod_small, RL].
    split. apply pop_rbx; assumption. apply pop_rbp; assumption.
    (* enter the loop *)
    apply N.eqb_neq in BC.
    split. reflexivity. repeat (split; [reflexivity || assumption|]).
    exists 0. split. rewrite N.add_0_r. symmetry. apply N.mod_small, SL.
    split. destruct maxc. contradiction BC; reflexivity. reflexivity.
    split. intros j J. destruct j; discriminate.
    split; reflexivity.

  (* loop *)
  destruct PRE as [MEM [RBX [RSP [R9 [R10 [R11 [RBP [k [RDI [KL [DIG [RSI R8]]]]]]]]]]]].
  assert (CL: m Ⓑ[s ⊕ k] < 256) by apply getmem_bound.
  repeat x64_step; rewrite ?byte_plus in *; rewrite ?(pushed_read m rsp rbp rbx s maxc k KL NOS) in *.
  all: remember (bs mod 2^32) as b eqn:EB; clear EB.
    (* 1: letter, no check, end *)
    pose proof (cls_let _ CL BC BC0) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD].
    apply N.ltb_lt in BC1. rename BC1 into VB.
    assert (ISDT: isdig b (m Ⓑ[s ⊕ k]) = true) by (rewrite ISD; apply N.ltb_lt; exact VB).
    assert (KE: k + 1 = maxc) by (rewrite end_iff in BC3 by lia3; apply N.eqb_eq, BC3).
    exists (k+1). split. lia3. split. intros j J; destruct (N.lt_ge_cases j k); [apply DIG; lia3 | replace j with k by lia3; exact ISDT]. split. left; assumption.
    split. rewrite PV_succ, DV. symmetry. apply setmem_mod_r.
    split. rewrite PV_succ, DV. rewrite (flag_nocheck _ _ _ B16 VB BC2). apply r8_step. lia3. apply flag01.
    split. first [reflexivity | apply N.mod_small, RL]. split. apply pop_rbx; assumption. apply pop_rbp; assumption.
    (* 2: letter, no check, loop *)
    pose proof (cls_let _ CL BC BC0) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD].
    apply N.ltb_lt in BC1. rename BC1 into VB.
    assert (ISDT: isdig b (m Ⓑ[s ⊕ k]) = true) by (rewrite ISD; apply N.ltb_lt; exact VB).
    assert (KN: k + 1 < maxc) by (rewrite end_iff in BC3 by lia3; apply N.eqb_neq in BC3; lia3).
    repeat (split; [reflexivity || assumption|]). exists (k+1). split. f_equal. lia3. split. assumption.
    split. intros j J; destruct (N.lt_ge_cases j k); [apply DIG; lia3 | replace j with k by lia3; exact ISDT]. split. rewrite PV_succ, DV. reflexivity.
    rewrite PV_succ, DV. rewrite (flag_nocheck _ _ _ B16 VB BC2). apply r8_step. lia3. apply flag01.
    (* 3: letter, check, flag set, end *)
    pose proof (cls_let _ CL BC BC0) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD].
    apply N.ltb_lt in BC1. rename BC1 into VB.
    assert (ISDT: isdig b (m Ⓑ[s ⊕ k]) = true) by (rewrite ISD; apply N.ltb_lt; exact VB).
    assert (KE: k + 1 = maxc) by (rewrite end_iff in BC4 by lia3; apply N.eqb_eq, BC4).
    exists (k+1). split. lia3. split. intros j J; destruct (N.lt_ge_cases j k); [apply DIG; lia3 | replace j with k by lia3; exact ISDT]. split. left; assumption.
    split. rewrite PV_succ, DV. symmetry. apply setmem_mod_r.
    split. rewrite PV_succ, DV. rewrite r8_cmov by (lia3 || apply flag01). destruct (flag_cases (PV m s b k)) as [[F VL]|[F VL]].
      rewrite (N.mod_small _ _ VL), qexp in BC3 by lia3. rewrite flag_check by lia3. rewrite BC3. reflexivity.
      rewrite grow_flag by lia3. reflexivity.
    split. first [reflexivity | apply N.mod_small, RL]. split. apply pop_rbx; assumption. apply pop_rbp; assumption.
    (* 4: letter, check, flag set, loop *)
    pose proof (cls_let _ CL BC BC0) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD].
    apply N.ltb_lt in BC1. rename BC1 into VB.
    assert (ISDT: isdig b (m Ⓑ[s ⊕ k]) = true) by (rewrite ISD; apply N.ltb_lt; exact VB).
    assert (KN: k + 1 < maxc) by (rewrite end_iff in BC4 by lia3; apply N.eqb_neq in BC4; lia3).
    repeat (split; [reflexivity || assumption|]). exists (k+1). split. f_equal. lia3. split. assumption.
    split. intros j J; destruct (N.lt_ge_cases j k); [apply DIG; lia3 | replace j with k by lia3; exact ISDT]. split. rewrite PV_succ, DV. reflexivity.
    rewrite PV_succ, DV. rewrite r8_cmov by (lia3 || apply flag01). destruct (flag_cases (PV m s b k)) as [[F VL]|[F VL]].
      rewrite (N.mod_small _ _ VL), qexp in BC3 by lia3. rewrite flag_check by lia3. rewrite BC3. reflexivity.
      rewrite grow_flag by lia3. reflexivity.
    (* 5: letter, check, no flag, end *)
    pose proof (cls_let _ CL BC BC0) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD].
    apply N.ltb_lt in BC1. rename BC1 into VB.
    assert (ISDT: isdig b (m Ⓑ[s ⊕ k]) = true) by (rewrite ISD; apply N.ltb_lt; exact VB).
    assert (KE: k + 1 = maxc) by (rewrite end_iff in BC4 by lia3; apply N.eqb_eq, BC4).
    exists (k+1). split. lia3. split. intros j J; destruct (N.lt_ge_cases j k); [apply DIG; lia3 | replace j with k by lia3; exact ISDT]. split. left; assumption.
    split. rewrite PV_succ, DV. symmetry. apply setmem_mod_r.
    split. rewrite PV_succ, DV. destruct (flag_cases (PV m s b k)) as [[F VL]|[F VL]].
      rewrite (N.mod_small _ _ VL), qexp in BC3 by lia3. rewrite flag_check by lia3. rewrite BC3, F.
      apply r8_step. lia3. left; reflexivity.
      rewrite grow_flag by lia3. rewrite F. apply r8_step. lia3. right; reflexivity.
    split. first [reflexivity | apply N.mod_small, RL]. split. apply pop_rbx; assumption. apply pop_rbp; assumption.
    (* 6: letter, check, no flag, loop *)
    pose proof (cls_let _ CL BC BC0) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD].
    apply N.ltb_lt in BC1. rename BC1 into VB.
    assert (ISDT: isdig b (m Ⓑ[s ⊕ k]) = true) by (rewrite ISD; apply N.ltb_lt; exact VB).
    assert (KN: k + 1 < maxc) by (rewrite end_iff in BC4 by lia3; apply N.eqb_neq in BC4; lia3).
    repeat (split; [reflexivity || assumption|]). exists (k+1). split. f_equal. lia3. split. assumption.
    split. intros j J; destruct (N.lt_ge_cases j k); [apply DIG; lia3 | replace j with k by lia3; exact ISDT]. split. rewrite PV_succ, DV. reflexivity.
    rewrite PV_succ, DV. destruct (flag_cases (PV m s b k)) as [[F VL]|[F VL]].
      rewrite (N.mod_small _ _ VL), qexp in BC3 by lia3. rewrite flag_check by lia3. rewrite BC3, F.
      apply r8_step. lia3. left; reflexivity.
      rewrite grow_flag by lia3. rewrite F. apply r8_step. lia3. right; reflexivity.
    (* 7: letter >= base: stop *)
    pose proof (cls_let _ CL BC BC0) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD]. rewrite BC1 in ISD.
    exists k. split. lia3. split. assumption. split. right. exact ISD.
    split. symmetry. apply setmem_mod_r.
    split. first [apply N.mod_small; destruct (flag01 (PV m s b k)) as [F|F]; rewrite F;
      change (2^32) with 4294967296; change (2^31) with 2147483648 in *; lia3].
    split. first [reflexivity | apply N.mod_small, RL]. split. apply pop_rbx; assumption. apply pop_rbp; assumption.
    (* 8: not a digit: stop *)
    pose proof (none_facts b _ (cls_none _ _ CL BC BC0)) as ISD.
    exists k. split. lia3. split. assumption. split. right. exact ISD.
    split. symmetry. apply setmem_mod_r.
    split. first [apply N.mod_small; destruct (flag01 (PV m s b k)) as [F|F]; rewrite F;
      change (2^32) with 4294967296; change (2^31) with 2147483648 in *; lia3].
    split. first [reflexivity | apply N.mod_small, RL]. split. apply pop_rbx; assumption. apply pop_rbp; assumption.
    (* 9: digit, no check, end *)
    pose proof (cls_dig _ _ CL BC) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD].
    apply N.ltb_lt in BC0. rename BC0 into VB.
    assert (ISDT: isdig b (m Ⓑ[s ⊕ k]) = true) by (rewrite ISD; apply N.ltb_lt; exact VB).
    assert (KE: k + 1 = maxc) by (rewrite end_iff in BC2 by lia3; apply N.eqb_eq, BC2).
    exists (k+1). split. lia3. split. intros j J; destruct (N.lt_ge_cases j k); [apply DIG; lia3 | replace j with k by lia3; exact ISDT]. split. left; assumption.
    split. rewrite PV_succ, DV. symmetry. apply setmem_mod_r.
    split. rewrite PV_succ, DV. rewrite (flag_nocheck _ _ _ B16 VB BC1). apply r8_step. lia3. apply flag01.
    split. first [reflexivity | apply N.mod_small, RL]. split. apply pop_rbx; assumption. apply pop_rbp; assumption.
    (* 10: digit, no check, loop *)
    pose proof (cls_dig _ _ CL BC) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD].
    apply N.ltb_lt in BC0. rename BC0 into VB.
    assert (ISDT: isdig b (m Ⓑ[s ⊕ k]) = true) by (rewrite ISD; apply N.ltb_lt; exact VB).
    assert (KN: k + 1 < maxc) by (rewrite end_iff in BC2 by lia3; apply N.eqb_neq in BC2; lia3).
    repeat (split; [reflexivity || assumption|]). exists (k+1). split. f_equal. lia3. split. assumption.
    split. intros j J; destruct (N.lt_ge_cases j k); [apply DIG; lia3 | replace j with k by lia3; exact ISDT]. split. rewrite PV_succ, DV. reflexivity.
    rewrite PV_succ, DV. rewrite (flag_nocheck _ _ _ B16 VB BC1). apply r8_step. lia3. apply flag01.
    (* 11: digit, check, flag set, end *)
    pose proof (cls_dig _ _ CL BC) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD].
    apply N.ltb_lt in BC0. rename BC0 into VB.
    assert (ISDT: isdig b (m Ⓑ[s ⊕ k]) = true) by (rewrite ISD; apply N.ltb_lt; exact VB).
    assert (KE: k + 1 = maxc) by (rewrite end_iff in BC3 by lia3; apply N.eqb_eq, BC3).
    exists (k+1). split. lia3. split. intros j J; destruct (N.lt_ge_cases j k); [apply DIG; lia3 | replace j with k by lia3; exact ISDT]. split. left; assumption.
    split. rewrite PV_succ, DV. symmetry. apply setmem_mod_r.
    split. rewrite PV_succ, DV. rewrite r8_cmov by (lia3 || apply flag01). destruct (flag_cases (PV m s b k)) as [[F VL]|[F VL]].
      rewrite (N.mod_small _ _ VL), qexp in BC2 by lia3. rewrite flag_check by lia3. rewrite BC2. reflexivity.
      rewrite grow_flag by lia3. reflexivity.
    split. first [reflexivity | apply N.mod_small, RL]. split. apply pop_rbx; assumption. apply pop_rbp; assumption.
    (* 12: digit, check, flag set, loop *)
    pose proof (cls_dig _ _ CL BC) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD].
    apply N.ltb_lt in BC0. rename BC0 into VB.
    assert (ISDT: isdig b (m Ⓑ[s ⊕ k]) = true) by (rewrite ISD; apply N.ltb_lt; exact VB).
    assert (KN: k + 1 < maxc) by (rewrite end_iff in BC3 by lia3; apply N.eqb_neq in BC3; lia3).
    repeat (split; [reflexivity || assumption|]). exists (k+1). split. f_equal. lia3. split. assumption.
    split. intros j J; destruct (N.lt_ge_cases j k); [apply DIG; lia3 | replace j with k by lia3; exact ISDT]. split. rewrite PV_succ, DV. reflexivity.
    rewrite PV_succ, DV. rewrite r8_cmov by (lia3 || apply flag01). destruct (flag_cases (PV m s b k)) as [[F VL]|[F VL]].
      rewrite (N.mod_small _ _ VL), qexp in BC2 by lia3. rewrite flag_check by lia3. rewrite BC2. reflexivity.
      rewrite grow_flag by lia3. reflexivity.
    (* 13: digit, check, no flag, end *)
    pose proof (cls_dig _ _ CL BC) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD].
    apply N.ltb_lt in BC0. rename BC0 into VB.
    assert (ISDT: isdig b (m Ⓑ[s ⊕ k]) = true) by (rewrite ISD; apply N.ltb_lt; exact VB).
    assert (KE: k + 1 = maxc) by (rewrite end_iff in BC3 by lia3; apply N.eqb_eq, BC3).
    exists (k+1). split. lia3. split. intros j J; destruct (N.lt_ge_cases j k); [apply DIG; lia3 | replace j with k by lia3; exact ISDT]. split. left; assumption.
    split. rewrite PV_succ, DV. symmetry. apply setmem_mod_r.
    split. rewrite PV_succ, DV. destruct (flag_cases (PV m s b k)) as [[F VL]|[F VL]].
      rewrite (N.mod_small _ _ VL), qexp in BC2 by lia3. rewrite flag_check by lia3. rewrite BC2, F.
      apply r8_step. lia3. left; reflexivity.
      rewrite grow_flag by lia3. rewrite F. apply r8_step. lia3. right; reflexivity.
    split. first [reflexivity | apply N.mod_small, RL]. split. apply pop_rbx; assumption. apply pop_rbp; assumption.
    (* 14: digit, check, no flag, loop *)
    pose proof (cls_dig _ _ CL BC) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD].
    apply N.ltb_lt in BC0. rename BC0 into VB.
    assert (ISDT: isdig b (m Ⓑ[s ⊕ k]) = true) by (rewrite ISD; apply N.ltb_lt; exact VB).
    assert (KN: k + 1 < maxc) by (rewrite end_iff in BC3 by lia3; apply N.eqb_neq in BC3; lia3).
    repeat (split; [reflexivity || assumption|]). exists (k+1). split. f_equal. lia3. split. assumption.
    split. intros j J; destruct (N.lt_ge_cases j k); [apply DIG; lia3 | replace j with k by lia3; exact ISDT]. split. rewrite PV_succ, DV. reflexivity.
    rewrite PV_succ, DV. destruct (flag_cases (PV m s b k)) as [[F VL]|[F VL]].
      rewrite (N.mod_small _ _ VL), qexp in BC2 by lia3. rewrite flag_check by lia3. rewrite BC2, F.
      apply r8_step. lia3. left; reflexivity.
      rewrite grow_flag by lia3. rewrite F. apply r8_step. lia3. right; reflexivity.
    (* 15: digit >= base: stop *)
    pose proof (cls_dig _ _ CL BC) as DVL. destruct (dig_facts b _ _ DVL) as [DV ISD]. rewrite BC0 in ISD.
    exists k. split. lia3. split. assumption. split. right. exact ISD.
    split. symmetry. apply setmem_mod_r.
    split. first [apply N.mod_small; destruct (flag01 (PV m s b k)) as [F|F]; rewrite F;
      change (2^32) with 4294967296; change (2^31) with 2147483648 in *; lia3].
    split. first [reflexivity | apply N.mod_small, RL]. split. apply pop_rbx; assumption. apply pop_rbp; assumption.
Qed.

Theorem _parse_integer_limit_correct:
  forall prog (SUB: lk__parse_integer_limit_amd64 ⊆2 prog)
         st t st' x' m s bs p maxc rsp rbp rbx
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81626d70,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (BS: st R_RSI = bs) (P: st R_RDX = p)
         (MC: st R_RCX = maxc) (RSP: st R_RSP = rsp) (RBP: st R_RBP = rbp) (RBX: st R_RBX = rbx)
         (B16: bs mod 2^32 <= 16) (MCL: maxc < 2^31)
         (NOS: ~ overlap 64 s maxc (msub 64 rsp 16) 16)
         (NOP: ~ overlap 64 (msub 64 rsp 16) 16 p 8),
  satisfies_all prog (pil_invs m s bs p maxc rsp rbp rbx) pil_exit ((x',st')::t).
Proof. intros. lift_to_prog lk__parse_integer_limit_amd64 pil_invs _parse_integer_limit_correct_lift. Qed.
