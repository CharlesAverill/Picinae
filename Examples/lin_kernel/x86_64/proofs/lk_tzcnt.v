(* TZCNT as lifted by Ghidra: a 65-iteration two-variable Rep loop (tz_body).  The exec lemmas
   give the resulting store for the register forms the kernel uses; tz_result
   (../../../claude_glibc_2_44/amd64_simd.v) gives the value.  Copied from the sized_strscpy
   (RCX) and _find_next_bit (RDX) proofs.
   Model: written by Claude Opus 5.5 (claude-opus-5-5), an AI model by Anthropic,
   and machine-checked by Rocq. *)
Require Import Picinae_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List FunctionalExtensionality.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common amd64_simd amd64_avx2.
Open Scope N.

(* TZCNT RCX,RCX as lifted (amd64_avx2.v has the RAX form). *)
Definition tzcnt64_rcx_stmt : stmt :=
  Move (V_TEMP 0x480900) (Word 0x0 64) $;
  Move (V_TEMP 0x480a00) (Var R_RCX) $;
  Rep (Word 65 64) (tz_body 64 0x480900 0x480a00) $;
  Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480900)) (Word 0x0 64)))) $;
  Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
  Move R_RCX (Var (V_TEMP 0x480900)).

Lemma tzcnt64_rcx_exec: forall s c' s' x,
  exec_stmt archtyps s tzcnt64_rcx_stmt c' s' x ->
  let X := s R_RCX in
  let r := fst (N.iter 65 (tz_step 64) (0, X)) in
  x = None /\ reset_temps s s' = update (update (update s R_ZF (N.b2n (r =? 0))) R_CF (N.b2n (X =? 0))) R_RCX r.
Proof.
  intros s c' s' x XS X r. unfold tzcnt64_rcx_stmt in XS.
  do 2 (apply seq_move_inv in XS; destruct XS as [?n [?w [?E XS]]]).
  inv_exp E. inv_exp E0. ev_in XS.
  match goal with T: _ R_RCX = Some _ |- _ => vm_compute in T; injection T; clear T; intro T; subst_eq T end.
  inversion XS; subst; [ match goal with H: exec_stmt _ _ (Rep _ _) _ _ (Some _) |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [H _]; discriminate|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity] end |].
  match goal with H: exec_stmt _ _ (Rep _ _) _ _ None, H2: exec_stmt _ _ _ _ _ _ |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [_ [-> [R0 RO]]]|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity];
    rename H2 into XT end.
  do 2 (apply seq_move_inv in XT; destruct XT as [?n [?w [?E XT]]]).
  apply move_inv in XT. destruct XT as [?n [?w [?E [-> [-> ->]]]]].
  repeat match goal with H: eval_exp _ _ _ _ _ |- _ => inv_exp H end. typs regs_not_temp. ev.
  split. reflexivity.
  assert (RXc: s2 R_RCX = s R_RCX)
    by (rewrite RO by (apply regs_not_temp; discriminate); upd regs_not_temp; reflexivity).
  upd regs_not_temp. rewrite RXc, R0. upd regs_not_temp.
  change (N.succ 64) with 65. fold X. fold r.
  replace (N.b2n (r =? 0) mod 2^1) with (N.b2n (r =? 0)) by (destruct (r =? 0); reflexivity).
  replace (N.b2n (X =? 0) mod 2^1) with (N.b2n (X =? 0)) by (destruct (X =? 0); reflexivity).
  apply reset_eq.
  - intros v V. unfold update.
    destruct (v == R_RCX); [reflexivity|]. destruct (v == R_CF); [reflexivity|]. destruct (v == R_ZF); [reflexivity|].
    rewrite RO by (apply regs_not_temp; exact V). unfold update.
    destruct (v == V_TEMP 0x480a00) as [->|]; [exfalso; apply V; reflexivity|].
    destruct (v == V_TEMP 0x480900) as [->|]; [exfalso; apply V; reflexivity|]. reflexivity.
  - intros v V. unfold update.
    destruct (v == R_RCX) as [->|]; [discriminate|]. destruct (v == R_CF) as [->|]; [discriminate|].
    destruct (v == R_ZF) as [->|]; [discriminate|]. reflexivity.
Qed.

(* TZCNT RDX,RDX as lifted (amd64_avx2.v has the RAX form). *)
Definition tzcnt64_rdx_stmt : stmt :=
  Move (V_TEMP 0x480900) (Word 0x0 64) $;
  Move (V_TEMP 0x480a00) (Var R_RDX) $;
  Rep (Word 65 64) (tz_body 64 0x480900 0x480a00) $;
  Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480900)) (Word 0x0 64)))) $;
  Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
  Move R_RDX (Var (V_TEMP 0x480900)).

Lemma tzcnt64_rdx_exec: forall s c' s' x,
  exec_stmt archtyps s tzcnt64_rdx_stmt c' s' x ->
  let X := s R_RDX in
  let r := fst (N.iter 65 (tz_step 64) (0, X)) in
  x = None /\ reset_temps s s' = update (update (update s R_ZF (N.b2n (r =? 0))) R_CF (N.b2n (X =? 0))) R_RDX r.
Proof.
  intros s c' s' x XS X r. unfold tzcnt64_rdx_stmt in XS.
  do 2 (apply seq_move_inv in XS; destruct XS as [?n [?w [?E XS]]]).
  inv_exp E. inv_exp E0. ev_in XS.
  match goal with T: _ R_RDX = Some _ |- _ => vm_compute in T; injection T; clear T; intro T; subst_eq T end.
  inversion XS; subst; [ match goal with H: exec_stmt _ _ (Rep _ _) _ _ (Some _) |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [H _]; discriminate|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity] end |].
  match goal with H: exec_stmt _ _ (Rep _ _) _ _ None, H2: exec_stmt _ _ _ _ _ _ |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [_ [-> [R0 RO]]]|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity];
    rename H2 into XT end.
  do 2 (apply seq_move_inv in XT; destruct XT as [?n [?w [?E XT]]]).
  apply move_inv in XT. destruct XT as [?n [?w [?E [-> [-> ->]]]]].
  repeat match goal with H: eval_exp _ _ _ _ _ |- _ => inv_exp H end. typs regs_not_temp. ev.
  split. reflexivity.
  assert (RXd: s2 R_RDX = s R_RDX)
    by (rewrite RO by (apply regs_not_temp; discriminate); upd regs_not_temp; reflexivity).
  upd regs_not_temp. rewrite RXd, R0. upd regs_not_temp.
  change (N.succ 64) with 65. fold X. fold r.
  replace (N.b2n (r =? 0) mod 2^1) with (N.b2n (r =? 0)) by (destruct (r =? 0); reflexivity).
  replace (N.b2n (X =? 0) mod 2^1) with (N.b2n (X =? 0)) by (destruct (X =? 0); reflexivity).
  apply reset_eq.
  - intros v V. unfold update.
    destruct (v == R_RDX); [reflexivity|]. destruct (v == R_CF); [reflexivity|]. destruct (v == R_ZF); [reflexivity|].
    rewrite RO by (apply regs_not_temp; exact V). unfold update.
    destruct (v == V_TEMP 0x480a00) as [->|]; [exfalso; apply V; reflexivity|].
    destruct (v == V_TEMP 0x480900) as [->|]; [exfalso; apply V; reflexivity|]. reflexivity.
  - intros v V. unfold update.
    destruct (v == R_RDX) as [->|]; [discriminate|]. destruct (v == R_CF) as [->|]; [discriminate|].
    destruct (v == R_ZF) as [->|]; [discriminate|]. reflexivity.
Qed.

(* TZCNT R8,R8 as lifted (amd64_avx2.v has the RAX form). *)
Definition tzcnt64_r8_stmt : stmt :=
  Move (V_TEMP 0x480900) (Word 0x0 64) $;
  Move (V_TEMP 0x480a00) (Var R_R8) $;
  Rep (Word 65 64) (tz_body 64 0x480900 0x480a00) $;
  Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480900)) (Word 0x0 64)))) $;
  Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R8) (Word 0x0 64)))) $;
  Move R_R8 (Var (V_TEMP 0x480900)).

Lemma tzcnt64_r8_exec: forall s c' s' x,
  exec_stmt archtyps s tzcnt64_r8_stmt c' s' x ->
  let X := s R_R8 in
  let r := fst (N.iter 65 (tz_step 64) (0, X)) in
  x = None /\ reset_temps s s' = update (update (update s R_ZF (N.b2n (r =? 0))) R_CF (N.b2n (X =? 0))) R_R8 r.
Proof.
  intros s c' s' x XS X r. unfold tzcnt64_r8_stmt in XS.
  do 2 (apply seq_move_inv in XS; destruct XS as [?n [?w [?E XS]]]).
  inv_exp E. inv_exp E0. ev_in XS.
  match goal with T: _ R_R8 = Some _ |- _ => vm_compute in T; injection T; clear T; intro T; subst_eq T end.
  inversion XS; subst; [ match goal with H: exec_stmt _ _ (Rep _ _) _ _ (Some _) |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [H _]; discriminate|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity] end |].
  match goal with H: exec_stmt _ _ (Rep _ _) _ _ None, H2: exec_stmt _ _ _ _ _ _ |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [_ [-> [R0 RO]]]|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity];
    rename H2 into XT end.
  do 2 (apply seq_move_inv in XT; destruct XT as [?n [?w [?E XT]]]).
  apply move_inv in XT. destruct XT as [?n [?w [?E [-> [-> ->]]]]].
  repeat match goal with H: eval_exp _ _ _ _ _ |- _ => inv_exp H end. typs regs_not_temp. ev.
  split. reflexivity.
  assert (RX8: s2 R_R8 = s R_R8)
    by (rewrite RO by (apply regs_not_temp; discriminate); upd regs_not_temp; reflexivity).
  upd regs_not_temp. rewrite RX8, R0. upd regs_not_temp.
  change (N.succ 64) with 65. fold X. fold r.
  replace (N.b2n (r =? 0) mod 2^1) with (N.b2n (r =? 0)) by (destruct (r =? 0); reflexivity).
  replace (N.b2n (X =? 0) mod 2^1) with (N.b2n (X =? 0)) by (destruct (X =? 0); reflexivity).
  apply reset_eq.
  - intros v V. unfold update.
    destruct (v == R_R8); [reflexivity|]. destruct (v == R_CF); [reflexivity|]. destruct (v == R_ZF); [reflexivity|].
    rewrite RO by (apply regs_not_temp; exact V). unfold update.
    destruct (v == V_TEMP 0x480a00) as [->|]; [exfalso; apply V; reflexivity|].
    destruct (v == V_TEMP 0x480900) as [->|]; [exfalso; apply V; reflexivity|]. reflexivity.
  - intros v V. unfold update.
    destruct (v == R_R8) as [->|]; [discriminate|]. destruct (v == R_CF) as [->|]; [discriminate|].
    destruct (v == R_ZF) as [->|]; [discriminate|]. reflexivity.
Qed.


(* TZCNT RCX,<src> as lifted (gcd uses RSI, RDI and RAX as the source). *)
Definition tzcnt64_rsi_rcx_stmt : stmt :=
  Move (V_TEMP 0x480900) (Word 0x0 64) $;
  Move (V_TEMP 0x480a00) (Var R_RSI) $;
  Rep (Word 65 64) (tz_body 64 0x480900 0x480a00) $;
  Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480900)) (Word 0x0 64)))) $;
  Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
  Move R_RCX (Var (V_TEMP 0x480900)).

Lemma tzcnt64_rsi_rcx_exec: forall s c' s' x,
  exec_stmt archtyps s tzcnt64_rsi_rcx_stmt c' s' x ->
  let X := s R_RSI in
  let r := fst (N.iter 65 (tz_step 64) (0, X)) in
  x = None /\ reset_temps s s' = update (update (update s R_ZF (N.b2n (r =? 0))) R_CF (N.b2n (X =? 0))) R_RCX r.
Proof.
  intros s c' s' x XS X r. unfold tzcnt64_rsi_rcx_stmt in XS.
  do 2 (apply seq_move_inv in XS; destruct XS as [?n [?w [?E XS]]]).
  inv_exp E. inv_exp E0. ev_in XS.
  match goal with T: _ R_RSI = Some _ |- _ => vm_compute in T; injection T; clear T; intro T; subst_eq T end.
  inversion XS; subst; [ match goal with H: exec_stmt _ _ (Rep _ _) _ _ (Some _) |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [H _]; discriminate|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity] end |].
  match goal with H: exec_stmt _ _ (Rep _ _) _ _ None, H2: exec_stmt _ _ _ _ _ _ |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [_ [-> [R0 RO]]]|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity];
    rename H2 into XT end.
  do 2 (apply seq_move_inv in XT; destruct XT as [?n [?w [?E XT]]]).
  apply move_inv in XT. destruct XT as [?n [?w [?E [-> [-> ->]]]]].
  repeat match goal with H: eval_exp _ _ _ _ _ |- _ => inv_exp H end. typs regs_not_temp. ev.
  split. reflexivity.
  assert (RXc: s2 R_RSI = s R_RSI)
    by (rewrite RO by (apply regs_not_temp; discriminate); upd regs_not_temp; reflexivity).
  upd regs_not_temp. rewrite RXc, R0. upd regs_not_temp.
  change (N.succ 64) with 65. fold X. fold r.
  replace (N.b2n (r =? 0) mod 2^1) with (N.b2n (r =? 0)) by (destruct (r =? 0); reflexivity).
  replace (N.b2n (X =? 0) mod 2^1) with (N.b2n (X =? 0)) by (destruct (X =? 0); reflexivity).
  apply reset_eq.
  - intros v V. unfold update.
    destruct (v == R_RCX); [reflexivity|]. destruct (v == R_CF); [reflexivity|]. destruct (v == R_ZF); [reflexivity|].
    rewrite RO by (apply regs_not_temp; exact V). unfold update.
    destruct (v == V_TEMP 0x480a00) as [->|]; [exfalso; apply V; reflexivity|].
    destruct (v == V_TEMP 0x480900) as [->|]; [exfalso; apply V; reflexivity|]. reflexivity.
  - intros v V. unfold update.
    destruct (v == R_RCX) as [->|]; [discriminate|]. destruct (v == R_CF) as [->|]; [discriminate|].
    destruct (v == R_ZF) as [->|]; [discriminate|]. reflexivity.
Qed.

Definition tzcnt64_rdi_rcx_stmt : stmt :=
  Move (V_TEMP 0x480900) (Word 0x0 64) $;
  Move (V_TEMP 0x480a00) (Var R_RDI) $;
  Rep (Word 65 64) (tz_body 64 0x480900 0x480a00) $;
  Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480900)) (Word 0x0 64)))) $;
  Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
  Move R_RCX (Var (V_TEMP 0x480900)).

Lemma tzcnt64_rdi_rcx_exec: forall s c' s' x,
  exec_stmt archtyps s tzcnt64_rdi_rcx_stmt c' s' x ->
  let X := s R_RDI in
  let r := fst (N.iter 65 (tz_step 64) (0, X)) in
  x = None /\ reset_temps s s' = update (update (update s R_ZF (N.b2n (r =? 0))) R_CF (N.b2n (X =? 0))) R_RCX r.
Proof.
  intros s c' s' x XS X r. unfold tzcnt64_rdi_rcx_stmt in XS.
  do 2 (apply seq_move_inv in XS; destruct XS as [?n [?w [?E XS]]]).
  inv_exp E. inv_exp E0. ev_in XS.
  match goal with T: _ R_RDI = Some _ |- _ => vm_compute in T; injection T; clear T; intro T; subst_eq T end.
  inversion XS; subst; [ match goal with H: exec_stmt _ _ (Rep _ _) _ _ (Some _) |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [H _]; discriminate|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity] end |].
  match goal with H: exec_stmt _ _ (Rep _ _) _ _ None, H2: exec_stmt _ _ _ _ _ _ |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [_ [-> [R0 RO]]]|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity];
    rename H2 into XT end.
  do 2 (apply seq_move_inv in XT; destruct XT as [?n [?w [?E XT]]]).
  apply move_inv in XT. destruct XT as [?n [?w [?E [-> [-> ->]]]]].
  repeat match goal with H: eval_exp _ _ _ _ _ |- _ => inv_exp H end. typs regs_not_temp. ev.
  split. reflexivity.
  assert (RXc: s2 R_RDI = s R_RDI)
    by (rewrite RO by (apply regs_not_temp; discriminate); upd regs_not_temp; reflexivity).
  upd regs_not_temp. rewrite RXc, R0. upd regs_not_temp.
  change (N.succ 64) with 65. fold X. fold r.
  replace (N.b2n (r =? 0) mod 2^1) with (N.b2n (r =? 0)) by (destruct (r =? 0); reflexivity).
  replace (N.b2n (X =? 0) mod 2^1) with (N.b2n (X =? 0)) by (destruct (X =? 0); reflexivity).
  apply reset_eq.
  - intros v V. unfold update.
    destruct (v == R_RCX); [reflexivity|]. destruct (v == R_CF); [reflexivity|]. destruct (v == R_ZF); [reflexivity|].
    rewrite RO by (apply regs_not_temp; exact V). unfold update.
    destruct (v == V_TEMP 0x480a00) as [->|]; [exfalso; apply V; reflexivity|].
    destruct (v == V_TEMP 0x480900) as [->|]; [exfalso; apply V; reflexivity|]. reflexivity.
  - intros v V. unfold update.
    destruct (v == R_RCX) as [->|]; [discriminate|]. destruct (v == R_CF) as [->|]; [discriminate|].
    destruct (v == R_ZF) as [->|]; [discriminate|]. reflexivity.
Qed.

Definition tzcnt64_rax_rcx_stmt : stmt :=
  Move (V_TEMP 0x480900) (Word 0x0 64) $;
  Move (V_TEMP 0x480a00) (Var R_RAX) $;
  Rep (Word 65 64) (tz_body 64 0x480900 0x480a00) $;
  Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x480900)) (Word 0x0 64)))) $;
  Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
  Move R_RCX (Var (V_TEMP 0x480900)).

Lemma tzcnt64_rax_rcx_exec: forall s c' s' x,
  exec_stmt archtyps s tzcnt64_rax_rcx_stmt c' s' x ->
  let X := s R_RAX in
  let r := fst (N.iter 65 (tz_step 64) (0, X)) in
  x = None /\ reset_temps s s' = update (update (update s R_ZF (N.b2n (r =? 0))) R_CF (N.b2n (X =? 0))) R_RCX r.
Proof.
  intros s c' s' x XS X r. unfold tzcnt64_rax_rcx_stmt in XS.
  do 2 (apply seq_move_inv in XS; destruct XS as [?n [?w [?E XS]]]).
  inv_exp E. inv_exp E0. ev_in XS.
  match goal with T: _ R_RAX = Some _ |- _ => vm_compute in T; injection T; clear T; intro T; subst_eq T end.
  inversion XS; subst; [ match goal with H: exec_stmt _ _ (Rep _ _) _ _ (Some _) |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [H _]; discriminate|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity] end |].
  match goal with H: exec_stmt _ _ (Rep _ _) _ _ None, H2: exec_stmt _ _ _ _ _ _ |- _ =>
    apply (tz_rep_exec 64 0x480900 0x480a00) in H; [destruct H as [_ [-> [R0 RO]]]|lia|discriminate|upd regs_not_temp; reflexivity|upd regs_not_temp; reflexivity];
    rename H2 into XT end.
  do 2 (apply seq_move_inv in XT; destruct XT as [?n [?w [?E XT]]]).
  apply move_inv in XT. destruct XT as [?n [?w [?E [-> [-> ->]]]]].
  repeat match goal with H: eval_exp _ _ _ _ _ |- _ => inv_exp H end. typs regs_not_temp. ev.
  split. reflexivity.
  assert (RXc: s2 R_RAX = s R_RAX)
    by (rewrite RO by (apply regs_not_temp; discriminate); upd regs_not_temp; reflexivity).
  upd regs_not_temp. rewrite RXc, R0. upd regs_not_temp.
  change (N.succ 64) with 65. fold X. fold r.
  replace (N.b2n (r =? 0) mod 2^1) with (N.b2n (r =? 0)) by (destruct (r =? 0); reflexivity).
  replace (N.b2n (X =? 0) mod 2^1) with (N.b2n (X =? 0)) by (destruct (X =? 0); reflexivity).
  apply reset_eq.
  - intros v V. unfold update.
    destruct (v == R_RCX); [reflexivity|]. destruct (v == R_CF); [reflexivity|]. destruct (v == R_ZF); [reflexivity|].
    rewrite RO by (apply regs_not_temp; exact V). unfold update.
    destruct (v == V_TEMP 0x480a00) as [->|]; [exfalso; apply V; reflexivity|].
    destruct (v == V_TEMP 0x480900) as [->|]; [exfalso; apply V; reflexivity|]. reflexivity.
  - intros v V. unfold update.
    destruct (v == R_RCX) as [->|]; [discriminate|]. destruct (v == R_CF) as [->|]; [discriminate|].
    destruct (v == R_ZF) as [->|]; [discriminate|]. reflexivity.
Qed.

