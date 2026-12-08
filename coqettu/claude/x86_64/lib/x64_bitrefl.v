(* A verified reflective decision procedure for bit-slice identities: equality modulo 2^w of N
   expressions built from |, &, ^, <<, >>, "mod 2^k" and constants over opaque atoms.  Both sides are
   evaluated bit by bit (vm_compute) to formulas over the atoms' bits, which are constant-folded and
   compared syntactically.  Sound by construction; incomplete (it does no boolean reasoning beyond
   folding).  Written by Claude Opus 5.5 (claude-opus-5-5) and checked by Rocq. *)
From Stdlib Require Import Arith NArith Lia List Bool.
Import ListNotations.
Open Scope N.

Inductive bx := BA (a:nat) | BC (c:N) | BOr (x y:bx) | BAnd (x y:bx) | BXor (x y:bx)
              | BShl (x:bx) (k:N) | BShr (x:bx) (k:N) | BMod (x:bx) (k:N).

Fixpoint bden (env:list N) (e:bx) : N :=
  match e with
  | BA a => nth a env 0 | BC c => c
  | BOr x y => N.lor (bden env x) (bden env y) | BAnd x y => N.land (bden env x) (bden env y)
  | BXor x y => N.lxor (bden env x) (bden env y)
  | BShl x k => N.shiftl (bden env x) k | BShr x k => N.shiftr (bden env x) k
  | BMod x k => bden env x mod 2^k
  end.

Inductive bf := FC (b:bool) | FV (a:nat) (i:N) | FOr (x y:bf) | FAnd (x y:bf) | FXor (x y:bf).

Fixpoint fden (env:list N) (f:bf) : bool :=
  match f with
  | FC b => b | FV a i => N.testbit (nth a env 0) i
  | FOr x y => fden env x || fden env y | FAnd x y => fden env x && fden env y
  | FXor x y => xorb (fden env x) (fden env y)
  end.

Fixpoint feq (x y:bf) : bool :=
  match x, y with
  | FC a, FC b => Bool.eqb a b
  | FV a i, FV b j => Nat.eqb a b && (i =? j)
  | FOr a b, FOr c d | FAnd a b, FAnd c d | FXor a b, FXor c d => feq a c && feq b d
  | _, _ => false
  end.

Lemma feq_sound: forall x y, feq x y = true -> x = y.
Proof.
  induction x; destruct y; cbn; intro H; try discriminate H.
  - apply Bool.eqb_prop in H. subst. reflexivity.
  - apply andb_prop in H. destruct H as [H1 H2]. apply Nat.eqb_eq in H1. apply N.eqb_eq in H2. subst. reflexivity.
  - apply andb_prop in H. destruct H. f_equal; auto.
  - apply andb_prop in H. destruct H. f_equal; auto.
  - apply andb_prop in H. destruct H. f_equal; auto.
Qed.

Definition mkor x y := match x, y with
  | FC true, _ | _, FC true => FC true | FC false, z | z, FC false => z
  | _, _ => if feq x y then x else FOr x y end.
Definition mkand x y := match x, y with
  | FC false, _ | _, FC false => FC false | FC true, z | z, FC true => z
  | _, _ => if feq x y then x else FAnd x y end.
Definition mkxor x y := match x, y with
  | FC false, z | z, FC false => z
  | _, _ => if feq x y then FC false else FXor x y end.

Lemma mkor_den: forall env x y, fden env (mkor x y) = fden env x || fden env y.
Proof.
  intros. unfold mkor. destruct (feq x y) eqn:E.
  - apply feq_sound in E. subst y. destruct x as [[]| | | |]; cbn; rewrite ?Bool.orb_diag; reflexivity.
  - destruct x as [[]| | | |], y as [[]| | | |]; cbn; rewrite ?Bool.orb_false_r, ?Bool.orb_true_r; reflexivity.
Qed.
Lemma mkand_den: forall env x y, fden env (mkand x y) = fden env x && fden env y.
Proof.
  intros. unfold mkand. destruct (feq x y) eqn:E.
  - apply feq_sound in E. subst y. destruct x as [[]| | | |]; cbn; rewrite ?Bool.andb_diag; reflexivity.
  - destruct x as [[]| | | |], y as [[]| | | |]; cbn; rewrite ?Bool.andb_false_r, ?Bool.andb_true_r; reflexivity.
Qed.
Lemma mkxor_den: forall env x y, fden env (mkxor x y) = xorb (fden env x) (fden env y).
Proof.
  intros. unfold mkxor. destruct (feq x y) eqn:E.
  - apply feq_sound in E. subst y. destruct x as [[]| | | |]; cbn; rewrite ?Bool.xorb_nilpotent; reflexivity.
  - destruct x as [[]| | | |], y as [[]| | | |]; cbn; rewrite ?Bool.xorb_false_r; reflexivity.
Qed.

Fixpoint bit (e:bx) (i:N) : bf :=
  match e with
  | BA a => FV a i | BC c => FC (N.testbit c i)
  | BOr x y => mkor (bit x i) (bit y i) | BAnd x y => mkand (bit x i) (bit y i)
  | BXor x y => mkxor (bit x i) (bit y i)
  | BShl x k => if i <? k then FC false else bit x (i - k)
  | BShr x k => bit x (i + k)
  | BMod x k => if i <? k then bit x i else FC false
  end.

Lemma bit_sound: forall env e i, N.testbit (bden env e) i = fden env (bit e i).
Proof.
  induction e; intro i; cbn [bden bit fden].
  - reflexivity.
  - reflexivity.
  - rewrite N.lor_spec, mkor_den, IHe1, IHe2. reflexivity.
  - rewrite N.land_spec, mkand_den, IHe1, IHe2. reflexivity.
  - rewrite N.lxor_spec, mkxor_den, IHe1, IHe2. reflexivity.
  - destruct (N.ltb_spec i k). rewrite N.shiftl_spec_low by assumption. reflexivity.
    rewrite N.shiftl_spec_high' by assumption. apply IHe.
  - rewrite N.shiftr_spec'. apply IHe.
  - destruct (N.ltb_spec i k). rewrite N.mod_pow2_bits_low by assumption. apply IHe.
    rewrite N.mod_pow2_bits_high by assumption. reflexivity.
Qed.

Definition beq_upto (w:nat) (x y:bx) : bool :=
  forallb (fun i => feq (bit x (N.of_nat i)) (bit y (N.of_nat i))) (seq 0 w).

Theorem beq_upto_sound: forall w env x y, beq_upto w x y = true ->
  bden env x mod 2^(N.of_nat w) = bden env y mod 2^(N.of_nat w).
Proof.
  intros w env x y H. apply N.bits_inj. intro i.
  destruct (N.lt_ge_cases i (N.of_nat w)) as [I|I].
  - rewrite !N.mod_pow2_bits_low, !bit_sound by exact I.
    unfold beq_upto in H. rewrite forallb_forall in H.
    specialize (H (N.to_nat i)). rewrite N2Nat.id in H. f_equal. apply feq_sound, H, in_seq. lia.
  - rewrite !N.mod_pow2_bits_high by exact I. reflexivity.
Qed.

(* reification *)
Ltac br_index x l := lazymatch l with | x :: _ => constr:(O) | _ :: ?t => let n := br_index x t in constr:(S n) end.
Ltac br_add x l := lazymatch l with
  | nil => constr:(cons x nil) | x :: _ => l | ?y :: ?t => let t' := br_add x t in constr:(y :: t') end.
Ltac br_const c := lazymatch c with N0 => idtac | Npos ?p => br_pos p end
with br_pos p := lazymatch p with xH => idtac | xO ?q => br_pos q | xI ?q => br_pos q end.
Ltac br_atoms e l := lazymatch e with
  | N.lor ?x ?y => let l := br_atoms x l in br_atoms y l
  | N.land ?x ?y => let l := br_atoms x l in br_atoms y l
  | N.lxor ?x ?y => let l := br_atoms x l in br_atoms y l
  | N.shiftl ?x _ => br_atoms x l
  | N.shiftr ?x _ => br_atoms x l
  | N.modulo ?x (N.pow 2 _) => br_atoms x l
  | N0 => l | Npos _ => l
  | N.pow _ _ => l
  | _ => br_add e l end.
Ltac br_reify e l := lazymatch e with
  | N.lor ?x ?y => let a := br_reify x l in let b := br_reify y l in constr:(BOr a b)
  | N.land ?x ?y => let a := br_reify x l in let b := br_reify y l in constr:(BAnd a b)
  | N.lxor ?x ?y => let a := br_reify x l in let b := br_reify y l in constr:(BXor a b)
  | N.shiftl ?x ?k => let a := br_reify x l in constr:(BShl a k)
  | N.shiftr ?x ?k => let a := br_reify x l in constr:(BShr a k)
  | N.modulo ?x (N.pow 2 ?k) => let a := br_reify x l in constr:(BMod a k)
  | N0 => constr:(BC e) | Npos _ => constr:(BC e) | N.pow _ _ => constr:(BC e)
  | _ => let n := br_index e l in constr:(BA n) end.

(* solves  x mod 2^w = y mod 2^w  (w a closed numeral) *)
Ltac bitrefl := lazymatch goal with |- ?x mod 2^?w = ?y mod 2^?w =>
  let l := br_atoms x (@nil N) in let l := br_atoms y l in
  let a := br_reify x l in let b := br_reify y l in
  let wn := eval vm_compute in (N.to_nat w) in
  change (bden l a mod 2^(N.of_nat wn) = bden l b mod 2^(N.of_nat wn));
  apply beq_upto_sound; vm_compute; reflexivity end.

Goal forall x y, (N.lor (N.shiftl (N.shiftr x 3 mod 2^5) 2) (N.land y 12)) mod 2^4 =
                 (N.lor (N.land (N.shiftr x 1) 12) (N.land 12 y)) mod 2^4.
Proof. intros. bitrefl. Qed.

(* a structural bound on the width of an expression (None: unbounded) *)
Definition omin (a b:option N) := match a, b with Some x, Some y => Some (N.min x y) | None, z | z, None => z end.
Definition omax (a b:option N) := match a, b with Some x, Some y => Some (N.max x y) | _, _ => None end.
Fixpoint bw (e:bx) : option N :=
  match e with
  | BA _ => None | BC c => Some (N.size c)
  | BOr x y | BXor x y => omax (bw x) (bw y)
  | BAnd x y => omin (bw x) (bw y)
  | BShl x k => match bw x with Some w => Some (w + k) | None => None end
  | BShr x k => match bw x with Some w => Some (w - k) | None => None end
  | BMod x k => omin (bw x) (Some k)
  end.

Lemma bw_sound: forall env e w, bw e = Some w -> forall i, w <= i -> N.testbit (bden env e) i = false.
Proof.
  assert (SZ: forall c i, N.size c <= i -> N.testbit c i = false).
  { intros c i H. destruct c as [|p]. apply N.bits_0. apply N.bits_above_log2.
    rewrite N.size_log2 in H by discriminate. lia. }
  induction e; intros w0 W i I; cbn [bw bden] in *; unfold omin, omax in *.
  - discriminate W.
  - inversion W; subst. apply SZ, I.
  - destruct (bw e1), (bw e2); inversion W; subst.
    rewrite N.lor_spec, (IHe1 _ eq_refl), (IHe2 _ eq_refl) by lia. reflexivity.
  - rewrite N.land_spec. destruct (bw e1), (bw e2); inversion W; subst.
    + destruct (N.le_gt_cases n i). rewrite (IHe1 _ eq_refl) by assumption. reflexivity.
      rewrite (IHe2 _ eq_refl) by lia. apply Bool.andb_false_r.
    + rewrite (IHe1 _ eq_refl) by assumption. reflexivity.
    + rewrite (IHe2 _ eq_refl) by assumption. apply Bool.andb_false_r.
  - destruct (bw e1), (bw e2); inversion W; subst.
    rewrite N.lxor_spec, (IHe1 _ eq_refl), (IHe2 _ eq_refl) by lia. reflexivity.
  - destruct (bw e); inversion W; subst. rewrite N.shiftl_spec_high' by lia. apply (IHe _ eq_refl). lia.
  - destruct (bw e); inversion W; subst. rewrite N.shiftr_spec'. apply (IHe _ eq_refl). lia.
  - destruct (N.le_gt_cases k i) as [K|K].
    rewrite N.mod_pow2_bits_high by exact K. reflexivity.
    rewrite N.mod_pow2_bits_low by exact K. destruct (bw e); inversion W; subst; [apply (IHe _ eq_refl)|]; lia.
Qed.

Definition beq_full (x y:bx) : bool :=
  match bw x, bw y with
  | Some a, Some b => beq_upto (N.to_nat (N.max a b)) x y
  | _, _ => false end.

Theorem beq_full_sound: forall env x y, beq_full x y = true -> bden env x = bden env y.
Proof.
  intros env x y H. unfold beq_full in H. destruct (bw x) eqn:X; [|discriminate H]. destruct (bw y) eqn:Y; [|discriminate H].
  apply (beq_upto_sound _ env) in H. rewrite N2Nat.id in H. apply N.bits_inj. intro i.
  destruct (N.lt_ge_cases i (N.max n n0)) as [I|I].
  - rewrite <- (N.mod_pow2_bits_low (bden env x) _ _ I), H. apply N.mod_pow2_bits_low, I.
  - rewrite (bw_sound env x _ X), (bw_sound env y _ Y) by lia. reflexivity.
Qed.

(* solves  x = y  for expressions of structurally bounded width *)
Ltac bitrefl_eq := lazymatch goal with |- ?x = ?y =>
  let l := br_atoms x (@nil N) in let l := br_atoms y l in
  let a := br_reify x l in let b := br_reify y l in
  change (bden l a = bden l b); apply beq_full_sound; vm_compute; reflexivity end.
Goal forall x y, N.lor (N.shiftl (N.shiftr x 3 mod 2^5) 2) (N.land y 3) = N.lor (N.land y 3) (N.land (N.shiftr x 1) 124).
Proof. intros. bitrefl_eq. Qed.
