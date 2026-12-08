(* wctrans: definitions (combined program wct_prog = wctrans + strcmp, invariants, strcmp re-proved
   inside the combined program).  Full header (SEMANTICS, man-page SPECIFICATION, PROVENANCE, I/O
   specification) is in wctrans_proof.v.
   Model:   This specification and proof were written by Grok Bot (agent coqettu)
            and machine-checked by Rocq.
 *)
From Stdlib Require Import Utf8 NArith ZArith Lia List.
Require Import Picinae_armv8.
From Grok.lib Require Import GrokProgSubset.
From Grok.lifted Require strcmp_armv8.
From Grok.lifted Require wctrans_armv8.
From Grok.lib Require Import GrokCommon GrokStep.
From Grok.proofs Require strcmp_proof.
Import ARM8Notations.
Open Scope N.

Definition wct_prog : program := updateall2 wctrans_armv8.wctrans_armv8 strcmp_armv8.strcmp_armv8.

Theorem wct_prog_welltyped: welltyped_prog arm8typctx wct_prog.
Proof.
  intros s a. unfold wct_prog, updateall2, updateall.
  destruct (strcmp_armv8.strcmp_armv8 s a) as [[sz q]|] eqn:T0.
    pose proof (strcmp_proof.strcmp_welltyped s a) as WT. rewrite T0 in WT. exact WT.
    apply wctrans_armv8.welltyped.
Qed.

Lemma wct_prog_mono: ∀ prog, prog_subset wctrans_armv8.wctrans_armv8 prog -> prog_subset strcmp_armv8.strcmp_armv8 prog -> prog_subset wct_prog prog.
Proof.
  intros prog P1 P0. unfold wct_prog.
  rewrite <- (updateall2_prog_subset _ _ P0). apply updateall2_prog_mono. exact P1.
Qed.

(* strcmp(p,q) stops at index k with result msub 32 (p[k]) (q[k]) *)
Definition scmp (m:memory) (p q k:N) :=
  mem_eq m p q k /\ nilfree m p k /\ (m Ⓑ[p+k] ≠ m Ⓑ[q+k] \/ m Ⓑ[p+k] = 0 /\ m Ⓑ[q+k] = 0).

Definition T_TOUPPER : N := 0x19f8d0.
Definition T_TOLOWER : N := 0x19f8d8.

Section Invariants.
  Variables (sp mem raddr p q x19 x29 : N).
  Definition wct_frame := mem [Ⓠ sp ⊖ 32 := x29] [Ⓠ sp ⊖ 24 := raddr] [Ⓠ sp ⊖ 16 := x19].
  Definition wct_res (m:memory) (r:N) :=
    ∃ k1, scmp m p T_TOUPPER k1 /\
      ((m Ⓑ[p+k1] = m Ⓑ[T_TOUPPER+k1] /\ r = 1) \/
       (m Ⓑ[p+k1] ≠ m Ⓑ[T_TOUPPER+k1] /\
        ∃ k2, scmp m p T_TOLOWER k2 /\ r = if m Ⓑ[p+k2] =? m Ⓑ[T_TOLOWER+k2] then 2 else 0)).
  Definition wct_post (s:store) :=
    wct_res wct_frame (s R_X0) /\ s V_MEM64 = wct_frame /\ s R_SP = sp /\
    s R_X19 = wct_frame Ⓠ[sp ⊖ 16] /\ s R_X29 = wct_frame Ⓠ[sp ⊖ 32] /\ s R_X30 = wct_frame Ⓠ[sp ⊖ 24].
  Definition XS (s:store) := s R_X19 = x19 /\ s R_X29 = x29.
  Definition invs T (Inv Post: inv_type T) (NoInv:T) (s:store) (a:addr) : T :=
    match a with
    | 0x11f4a4 => Inv 1 (s R_X0 = p /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ XS s)
    | 0x11f4d0 => Post 1 (wct_post s)
    (* strcmp callee *)
    | 0x15eca4 => Inv 0 (s R_X0 = p /\ s R_X1 = q /\ s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ XS s)
    | 0x15eca8 => Inv 0 (∃ k, k < 2^64 /\ s R_X0 = p /\ s R_X1 = q /\ s R_X2 = k /\
                         mem_eq mem p q k /\ nilfree mem p k /\
                         s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ XS s)
    | 0x15ecc8 => Post 0 (∃ k, scmp mem p q k /\
                    s R_X0 = msub 32 (mem Ⓑ[p+k]) (mem Ⓑ[q+k]) /\
                    s V_MEM64 = mem /\ s R_SP = sp /\ s R_X30 = raddr /\ XS s)
    | _ => NoInv
    end.
  Definition exits0 := make_exits 0 wct_prog invs.
  Definition invs0 := make_invs 0 wct_prog invs.
  Definition exits1 := make_exits 1 wct_prog invs.
  Definition invs1 := make_invs 1 wct_prog invs.
End Invariants.

Lemma msub32_bytes_zero: ∀ a b, a < 2^8 -> b < 2^8 -> (msub 32 a b =? 0) = (a =? b).
Proof.
  intros a b A B.
  destruct (N.eqb_spec a b) as [->|NE].
  - apply N.eqb_eq. unfold msub. rewrite (N.mod_small b (2^32)) by lia.
    replace (b + (2^32 - b)) with (1 * 2^32) by lia. apply N.Div0.mod_mul.
  - apply N.eqb_neq. intro Z. apply NE.
    pose proof (msub32_bytes_sign a b A B) as S. rewrite Z in S. simpl in S.
    symmetry in S. apply N.compare_eq_iff in S. exact S.
Qed.

Theorem strcmp_correct_in_wct:
  ∀ prog s t xs'
    (P: prog_subset wct_prog prog)
    (ENTRY: startof t xs' = (Addr 0x15eca4, s))
    (MDL: models arm8typctx s),
  satisfies_all prog
    (invs0 (s R_SP) (s V_MEM64) (s R_X30) (s R_X0) (s R_X1) (s R_X19) (s R_X29))
    (exits0 (s R_SP) (s V_MEM64) (s R_X30) (s R_X0) (s R_X1) (s R_X19) (s R_X29))
    (xs'::t).
Proof.
  intros.
  set (sp := s R_SP). set (mem := s V_MEM64). set (raddr := s R_X30). set (p := s R_X0).
  set (q := s R_X1). set (x19 := s R_X19). set (x29 := s R_X29).
  assert (SP: s R_SP = sp) by reflexivity. assert (MEM: s V_MEM64 = mem) by reflexivity.
  assert (X30: s R_X30 = raddr) by reflexivity. assert (X0: s R_X0 = p) by reflexivity.
  assert (X1: s R_X1 = q) by reflexivity.
  assert (X19: s R_X19 = x19) by reflexivity. assert (X29: s R_X29 = x29) by reflexivity.
  clearbody sp mem raddr p q x19 x29.
  eapply satisfies_all_pmono with (p1:=wct_prog). exact P.
    intros a s1 t1 EXIT NOCODE. unfold invs0, make_invs. rewrite NOCODE. reflexivity.
    intros xs1 t1 START. rewrite ENTRY in START.
    clear - MDL SP MEM X30 X0 X1 X19 X29 START. rename t1 into t. rename xs1 into xs'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. arm8_step. repeat split; assumption.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply wct_prog_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  - destruct PRE as (X0 & X1 & MEM & SP & X30 & X19 & X29).
    repeat arm8_step.
    exists 0. repeat split; try assumption. all: first [apply mem_eq_0 | apply nilfree_0 | reflexivity].
  - destruct PRE as (k & KLT & X0 & X1 & X2 & EQ & NF & MEM & SP & X30 & X19 & X29).
    repeat arm8_step.
    + apply N.eqb_eq in BC. apply cbnz32_true in BC0; [|apply byte_lt32].
      destruct (N.lt_ge_cases (k+1) (2^64)) as [LT|GE].
      * exists (k+1). repeat split; try assumption.
        rewrite N.add_comm. apply N.mod_small. exact LT.
        apply mem_eq_succ; assumption.
        apply nilfree_succ. assumption. rewrite BC. exact BC0.
      * exists 0. repeat split; try assumption.
        all: first [ apply mem_eq_0 | apply nilfree_0 | reflexivity
                   | replace (1+k) with (2^64) by lia; reflexivity ].
    + apply N.eqb_eq in BC. apply cbnz32_false in BC0; [|apply byte_lt32].
      exists k. repeat split; try assumption.
      right. rewrite BC. split; assumption.
      rewrite BC, BC0. reflexivity.
    + apply N.eqb_neq in BC.
      exists k. repeat split; try assumption. left. assumption.
Qed.
