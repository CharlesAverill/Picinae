(* GrokXorRefl: reflective equality of GF(2)-linear bit expressions (xor, and-with-constant,
   shifts, mod 2^n) over one 32-bit variable.  Used for rand_r's tempering.
   Written by Grok Bot (agent coqettu) and machine-checked by Rocq. *)

From Stdlib Require Import Utf8 NArith Lia List Bool Arith FinFun.
Import ListNotations.
Open Scope N.

Inductive xe := XLeaf | XAnd (e:xe) (c:N) | XXor (a b:xe) | XShr (e:xe) (n:N) | XShl (e:xe) (n:N) | XMod (e:xe) (n:N).

Fixpoint xden (y:N) (e:xe) : N :=
  match e with
  | XLeaf => y
  | XAnd e c => N.land (xden y e) c
  | XXor a b => N.lxor (xden y a) (xden y b)
  | XShr e n => N.shiftr (xden y e) n
  | XShl e n => N.shiftl (xden y e) n
  | XMod e n => (xden y e) mod 2^n
  end.

Fixpoint xset (e:xe) (j:N) : list N :=
  match e with
  | XLeaf => [j]
  | XAnd e c => if N.testbit c j then xset e j else []
  | XXor a b => xset a j ++ xset b j
  | XShr e n => xset e (j+n)
  | XShl e n => if j <? n then [] else xset e (j-n)
  | XMod e n => if j <? n then xset e j else []
  end.

Definition par (f:N->bool) (l:list N) : bool := fold_right (fun k b => xorb (f k) b) false l.

Lemma par_app: ∀ f l1 l2, par f (l1 ++ l2) = xorb (par f l1) (par f l2).
Proof.
  intros f l1 l2. induction l1 as [|a l1 IH]; simpl. reflexivity.
  rewrite IH. symmetry. apply xorb_assoc_reverse.
Qed.

Lemma xset_ok: ∀ y e j, N.testbit (xden y e) j = par (N.testbit y) (xset e j).
Proof.
  intros y e. induction e; intro j; simpl.
  - rewrite xorb_false_r. reflexivity.
  - rewrite N.land_spec, IHe. destruct (N.testbit c j); simpl.
    apply andb_true_r. apply andb_false_r.
  - rewrite N.lxor_spec, IHe1, IHe2, par_app. reflexivity.
  - rewrite N.shiftr_spec'. apply IHe.
  - destruct (j <? n) eqn:J.
    + apply N.ltb_lt in J. rewrite N.shiftl_spec_low by lia. reflexivity.
    + apply N.ltb_ge in J. rewrite N.shiftl_spec_high' by lia. apply IHe.
  - destruct (j <? n) eqn:J.
    + apply N.ltb_lt in J. rewrite N.mod_pow2_bits_low by lia. apply IHe.
    + apply N.ltb_ge in J. rewrite N.mod_pow2_bits_high by lia. reflexivity.
Qed.

(* parity normal form over the domain 0..31 *)
Definition D32 : list N := map N.of_nat (seq 0 32).
Definition cnt (k:N) (l:list N) : nat := count_occ N.eq_dec l k.
Definition nrm (l:list N) : list N := filter (fun k => Nat.odd (cnt k l)) D32.

(* G D l = xor over k in D of (odd (cnt k l) && f k) *)
Definition G (f:N->bool) (D l:list N) : bool :=
  fold_right (fun k b => xorb (Nat.odd (cnt k l) && f k) b) false D.

Lemma par_filter: ∀ f l D, par f (filter (fun k => Nat.odd (cnt k l)) D) = G f D l.
Proof.
  intros f l D. induction D as [|k D IH]; simpl. reflexivity.
  destruct (Nat.odd (cnt k l)); simpl; rewrite IH; reflexivity.
Qed.

Lemma G_cons_notin: ∀ f D a l, ~ In a D -> G f D (a::l) = G f D l.
Proof.
  intros f D a l NI. induction D as [|k D IH]; simpl. reflexivity.
  unfold cnt at 1. simpl. destruct (N.eq_dec a k) as [E|NE].
  - exfalso. apply NI. left. symmetry. exact E.
  - fold (cnt k l). rewrite IH. reflexivity. intro H. apply NI. right. exact H.
Qed.

Lemma G_cons_in: ∀ f D a l, NoDup D -> In a D -> G f D (a::l) = xorb (f a) (G f D l).
Proof.
  intros f D a l ND I. induction D as [|k D IH]; simpl. contradiction.
  inversion ND as [|k0 D0 NK ND' EQ]; subst.
  unfold cnt at 1. simpl. destruct (N.eq_dec a k) as [E|NE].
  - subst k. fold (cnt a l). rewrite (G_cons_notin f D a l NK).
    rewrite Nat.odd_succ, <- Nat.negb_odd.
    destruct (Nat.odd (cnt a l)), (f a), (G f D l); reflexivity.
  - fold (cnt k l). destruct I as [I|I]. exfalso. apply NE. symmetry. exact I.
    rewrite (IH ND' I). destruct (Nat.odd (cnt k l) && f k), (f a), (G f D l); reflexivity.
Qed.

Lemma D32_nodup: NoDup D32.
Proof. unfold D32. apply FinFun.Injective_map_NoDup. intros a b H. lia. apply seq_NoDup. Qed.

Lemma D32_in: ∀ k, k < 32 -> In k D32.
Proof.
  intros k K. unfold D32. replace k with (N.of_nat (N.to_nat k)) by lia.
  apply in_map. apply in_seq. lia.
Qed.

Lemma par_nrm: ∀ f l, (∀ k, 32 <= k -> f k = false) -> par f l = par f (nrm l).
Proof.
  intros f l HF. unfold nrm. rewrite par_filter.
  induction l as [|a l IH].
  - unfold G. generalize D32. intro D. induction D as [|k D IHD]; simpl; [reflexivity | exact IHD].
  - change (par f (a::l)) with (xorb (f a) (par f l)). destruct (N.lt_ge_cases a 32) as [A|A].
    + rewrite G_cons_in by (apply D32_nodup || apply D32_in; exact A). rewrite IH. reflexivity.
    + rewrite G_cons_notin. rewrite HF by exact A. rewrite IH. reflexivity.
      intro I. unfold D32 in I. apply in_map_iff in I. destruct I as (x & E & X). apply in_seq in X. lia.
Qed.

Fixpoint xbnd (e:xe) : N :=
  match e with
  | XLeaf => 32
  | XAnd e c => N.min (xbnd e) (N.size c)
  | XXor a b => N.max (xbnd a) (xbnd b)
  | XShr e n => xbnd e - n
  | XShl e n => xbnd e + n
  | XMod e n => N.min (xbnd e) n
  end.

Lemma testbit_size: ∀ c j, N.size c <= j -> N.testbit c j = false.
Proof.
  intros c j H. destruct (N.eq_dec c 0) as [->|NZ]. apply N.bits_0.
  apply N.bits_above_log2. rewrite N.size_log2 in H by exact NZ. lia.
Qed.

Lemma testbit_big32: ∀ y j, y < 2^32 -> 32 <= j -> N.testbit y j = false.
Proof.
  intros y j Y J. destruct (N.eq_dec y 0) as [->|NZ]. apply N.bits_0.
  apply N.bits_above_log2. apply N.log2_lt_pow2 in Y. lia. lia.
Qed.

Lemma xbnd_ok: ∀ y e j, y < 2^32 -> xbnd e <= j -> N.testbit (xden y e) j = false.
Proof.
  intros y e. induction e; intros j Y J; simpl in *.
  - apply testbit_big32; assumption.
  - rewrite N.land_spec. destruct (N.le_ge_cases (xbnd e) (N.size c)).
    + rewrite IHe by (assumption || lia). reflexivity.
    + rewrite (testbit_size c j) by lia. apply andb_false_r.
  - rewrite N.lxor_spec, IHe1, IHe2 by (assumption || lia). reflexivity.
  - rewrite N.shiftr_spec'. apply IHe; [assumption | lia].
  - destruct (N.lt_ge_cases j n).
    + apply N.shiftl_spec_low; assumption.
    + rewrite N.shiftl_spec_high' by assumption. apply IHe; [assumption | lia].
  - destruct (N.lt_ge_cases j n).
    + rewrite N.mod_pow2_bits_low by assumption. apply IHe; [assumption | lia].
    + apply N.mod_pow2_bits_high; assumption.
Qed.

Definition lsteq (l1 l2:list N) : bool := if list_eq_dec N.eq_dec l1 l2 then true else false.

Definition xcheck_lo (e1 e2:xe) : bool :=
  forallb (fun n => let j := N.of_nat n in lsteq (nrm (xset e1 j)) (nrm (xset e2 j))) (seq 0 64).

Definition xeq_check (e1 e2:xe) : bool :=
  xcheck_lo e1 e2 && (xbnd e1 <=? 64) && (xbnd e2 <=? 64).

(* kernel-conversion hints: unfold the check wrappers first, never the symbolic normalizer *)
Strategy expand [xcheck_lo xeq_check lsteq].
Strategy opaque [nrm xset].

Lemma lsteq_ok: ∀ l1 l2, lsteq l1 l2 = true -> l1 = l2.
Proof. intros l1 l2. unfold lsteq. destruct (list_eq_dec N.eq_dec l1 l2) as [E|]; [intros _; exact E | discriminate]. Qed.

Lemma xeq_lo: ∀ e1 e2 y j, y < 2^32 -> j < 64 ->
  xcheck_lo e1 e2 = true ->
  N.testbit (xden y e1) j = N.testbit (xden y e2) j.
Proof.
  intros e1 e2 y j Y J C. unfold xcheck_lo in C.
  rewrite forallb_forall in C. specialize (C (N.to_nat j)).
  assert (IN: In (N.to_nat j) (seq 0 64)) by (apply in_seq; clear - J; lia).
  specialize (C IN). cbv beta zeta in C. rewrite N2Nat.id in C. apply lsteq_ok in C. rename C into E.
  rewrite !xset_ok.
  assert (HF: ∀ k, 32 <= k -> N.testbit y k = false) by (intros; apply testbit_big32; assumption).
  rewrite (par_nrm _ (xset e1 j) HF), (par_nrm _ (xset e2 j) HF), E. reflexivity.
Qed.

Lemma xeq_hi: ∀ e1 e2 y j, y < 2^32 -> 64 <= j -> xbnd e1 <= 64 -> xbnd e2 <= 64 ->
  N.testbit (xden y e1) j = N.testbit (xden y e2) j.
Proof.
  intros e1 e2 y j Y J B1 B2.
  rewrite (xbnd_ok y e1 j Y) by (clear - J B1; lia).
  rewrite (xbnd_ok y e2 j Y) by (clear - J B2; lia). reflexivity.
Qed.

Theorem xeq_check_ok: ∀ e1 e2 y, y < 2^32 -> xeq_check e1 e2 = true -> xden y e1 = xden y e2.
Proof.
  intros e1 e2 y Y C. unfold xeq_check in C.
  apply andb_true_iff in C. destruct C as [C B2]. apply andb_true_iff in C. destruct C as [C B1].
  apply N.leb_le in B1, B2.
  apply N.bits_inj. intro j.
  destruct (N.lt_ge_cases j 64) as [J|J].
  - exact (xeq_lo e1 e2 y j Y J C).
  - exact (xeq_hi e1 e2 y j Y J B1 B2).
Qed.

Ltac reify_xe y t :=
  lazymatch t with
  | y => constr:(XLeaf)
  | N.land ?a ?c => let r := reify_xe y a in constr:(XAnd r c)
  | N.lxor ?a ?b => let ra := reify_xe y a in let rb := reify_xe y b in constr:(XXor ra rb)
  | N.shiftr ?a ?n => let r := reify_xe y a in constr:(XShr r n)
  | N.shiftl ?a ?n => let r := reify_xe y a in constr:(XShl r n)
  | N.modulo ?a (N.pow 2 ?n) => let r := reify_xe y a in constr:(XMod r n)
  end.

(* solve  lhs = rhs  where both are GF(2)-linear in y, given Y: y < 2^32 *)
Ltac xor_refl y Y :=
  match goal with |- ?l = ?r =>
    let el := reify_xe y l in let er := reify_xe y r in
    change (xden y el = xden y er); apply (xeq_check_ok el er y Y); vm_compute; reflexivity
  end.

(* self-test: tempering identity shape *)
Goal ∀ y, y < 2^32 -> N.lxor y (N.shiftr y 11) = N.lxor (N.shiftr y 11) y.
Proof. intros y Y. xor_refl y Y. Qed.
