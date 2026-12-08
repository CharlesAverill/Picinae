(* twoway_strstr -- the two maximal-suffix loops and the memcmp call (cases of twoway_proof.v).
   Written by Claude Opus 5.5 (claude-opus-5-5) and checked by Rocq. *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.twoway_strstr_amd64 CoqEtTu.programs.memcmp_amd64 CoqEtTu.programs.memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail
               CoqEtTu.lib.x64_callback CoqEtTu.lib.twoway_words.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.memcmp_proof CoqEtTu.proofs.memchr_proof
               CoqEtTu.proofs.twoway_inv.
Open Scope N.

Lemma twoway_code_welltyped: welltyped_prog x64typctx twoway_code.
Proof.
  apply cb_welltyped; [exact twoway_strstr_amd64.welltyped|].
  apply cb_welltyped; [exact memcmp_amd64.welltyped | exact memchr_amd64.welltyped].
Qed.

Lemma tw_loop1: forall s0 m h n Lh Ln s2 t0, s0 R_RSP < 2^64 -> models x64typctx s2 ->
  PRE_AT s0 m h n Lh Ln 0x12465b s2 ->
  nextinv twoway_code (tw_invs s0 m h n Lh Ln) tw_exit false ((Addr 0x12465b, s2) :: t0).
Proof.
  intros s0 m h n Lh Ln s2 t0 RB MDL1 PRE. unfold PRE_AT, tw_invs in PRE.
  destruct PRE as (I & jp & k & p & MS & QI & QP & RDX & R9 & R15 & RSI & R12 & (SF & SL & RSP & OK) & TB & LNH).
  pose proof OK as (NH & ZH & NN & ZN & LN0 & LB & LnB & OVh & OVn).
  pose proof MS as (MB1 & MB2 & MB3 & MB4 & [mm [MM1 MJ]] & _).
  assert (QP': s2 V_MEM64 Ⓠ[16 + BASE (s0 R_RSP)] = p) by (rewrite <- QP, <- getmem_mod_l; f_equal; unfold BASE; mlia).
  assert (C1: s2 V_MEM64 Ⓑ[I ⊖ 1 + n + k] = X m n (I + k - 1)).
  { rewrite <- getmem_mod_l. replace ((I ⊖ 1 + n + k) mod 2^64) with ((n + (I + k - 1)) mod 2^64) by mlia.
    rewrite getmem_mod_l. exact (frame_byte m _ _ n (Ln + 1) (I + k - 1) SF RB OVn ltac:(lia)). }
  assert (C2: s2 V_MEM64 Ⓑ[n + jp + k] = X m n (jp + k)).
  { rewrite <- N.add_assoc. exact (frame_byte m _ _ n (Ln + 1) (jp + k) SF RB OVn ltac:(lia)). }
  repeat x64_step.
  all: rewrite ?QI, ?QP' in *.
  all: rewrite ?C1, ?C2 in *.
  all: assert (TWF: twf s0 m h n Lh Ln s2) by exact (conj SF (conj SL (conj RSP OK))).
  - (* equal, k = p *)
    apply N.ltb_lt in BC. apply N.eqb_eq in BC0. apply N.eqb_eq in BC1.
    destruct (ms_eq (X m n) Ln ltN order_ltN I jp k p mm MS ltac:(mlia) MM1 MJ BC0) as [[_ MS']|[KP _]]; [|lia].
    exists I, (jp + p), 1, p. split. exact MS'. split. first [reflexivity | exact QI]. split. first [reflexivity | exact QP'].
    split. reflexivity. split. rewrite BC1. mlia. split. reflexivity. split. reflexivity. split. exact R12.
    split. unfold twf; cb_reg; refine (conj SF (conj SL (conj _ OK))); first [reflexivity | exact RSP]. split. exact TB. exact LNH.
  - (* equal, k < p *)
    apply N.ltb_lt in BC. apply N.eqb_eq in BC0. apply N.eqb_neq in BC1.
    destruct (ms_eq (X m n) Ln ltN order_ltN I jp k p mm MS ltac:(mlia) MM1 MJ BC0) as [[KP _]|[_ MS']]; [lia|].
    exists I, jp, (k + 1), p. split. exact MS'. split. first [reflexivity | exact QI]. split. first [reflexivity | exact QP'].
    split. mlia. split. reflexivity. split. reflexivity. split. reflexivity. split. exact R12.
    split. unfold twf; cb_reg; refine (conj SF (conj SL (conj _ OK))); first [reflexivity | exact RSP]. split. exact TB. exact LNH.
  - (* keep the candidate: x (jp+k) < x (I+k-1) *)
    apply N.ltb_lt in BC. apply N.eqb_neq in BC0. apply N.ltb_lt in BC1.
    pose proof (ms_keep (X m n) Ln ltN order_ltN I jp k p mm MS ltac:(mlia) MM1 MJ BC1) as MS'.
    exists I, (jp + k), 1, (jp + k + 1 - I). split. exact MS'. split. first [reflexivity | exact QI].
    split. mlia. split. reflexivity. split. mlia. split. reflexivity. split. reflexivity. split. exact R12.
    destruct (frame_local_store s0 m (s2 V_MEM64) (16 + BASE (s0 R_RSP)) 8 (jp + k ⊖ (I ⊖ 1)) RB
                ltac:(lia) ltac:(lia) ltac:(clear - RB; unfold BASE; mlia) SF SL) as [F1 S1].
    split. unfold twf. cb_reg. split. exact F1. split. exact S1. split. first [reflexivity | exact RSP]. exact OK.
    split. apply tbl_store. intros o O1 O2 [i0 [j0 [I0 [J0 E0]]]]. clear - O1 O2 I0 J0 E0 RB. unfold BASE in *. mlia. exact TB. exact LNH.
  - (* new candidate at jp + 1 *)
    apply N.ltb_lt in BC. apply N.eqb_neq in BC0. apply N.ltb_ge in BC1.
    assert (LT: ltN (X m n (I + k - 1)) (X m n (jp + k))) by (unfold ltN; lia).
    pose proof (ms_new (X m n) Ln ltN order_ltN I jp k p mm MS ltac:(mlia) MM1 MJ LT) as MS'.
    exists (jp + 1), (jp + 1), 1, 1. split. exact MS'. split. mlia.
    split. reflexivity. split. reflexivity. split. mlia. split. reflexivity. split. reflexivity. split. exact R12.
    destruct (frame_local_store s0 m (s2 V_MEM64) (BASE (s0 R_RSP)) 8 jp RB
                ltac:(lia) ltac:(lia) ltac:(clear - RB; unfold BASE; mlia) SF SL) as [F1 S1].
    destruct (frame_local_store s0 m _ (16 + BASE (s0 R_RSP)) 8 1 RB
                ltac:(lia) ltac:(lia) ltac:(clear - RB; unfold BASE; mlia) F1 S1) as [F2 S2].
    split. unfold twf. cb_reg. split. exact F2. split. exact S2. split. first [reflexivity | exact RSP]. exact OK.
    split. apply tbl_store. intros o O1 O2 [i0 [j0 [I0 [J0 E0]]]]. clear - O1 O2 I0 J0 E0 RB. unfold BASE in *. mlia. apply tbl_store. intros o O1 O2 [i0 [j0 [I0 [J0 E0]]]]. clear - O1 O2 I0 J0 E0 RB. unfold BASE in *. mlia. exact TB. exact LNH.
  - (* exit: x[I..) is the maximal suffix for < *)
    apply N.ltb_ge in BC.
    destruct (ms_exit (X m n) Ln ltN order_ltN I jp k p MS ltac:(mlia)) as (MX & PER & MIN).
    exists 0, 0, 1, 1, I, p. split. apply (ms_init (X m n) Ln gtN). lia.
    split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
    split. exact MX. split. exact PER. split. lia. split. exact MIN.
    split. first [reflexivity | exact QI]. split. first [reflexivity | exact QP']. split. reflexivity. split. exact RSI. split. exact R12.
    split. unfold twf; cb_reg; refine (conj SF (conj SL (conj _ OK))); first [reflexivity | exact RSP]. split. exact TB. exact LNH.
Qed.
