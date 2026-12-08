(* memrchr -- backward bounded search for a byte

   Input: R0 = s, R1 = c, R2 = n, with 0 < s and s+n <= 2^32.  The result is
   the address of the greatest matching index below n, or zero when no byte
   matches.  The invariant uses 0xffffffff as the exhausted-scan sentinel.

   Binary: coqettu/alpine_musl/armv7/lib/ld-musl-armhf.so.1, musl 1.2.6-r6
   sha256 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
   memrchr at lifted entry 0x5b4a8.  Ghidra 12.0 + pcode2coq.
   Specification and proof by Kimi, machine-checked by Rocq.  The proof stops
   before BX LR because its ISA-mode-switch userop is unmodeled.
 *)

From Stdlib Require Import NArith Lia.
Require Import Picinae_armv7.
From Picinae.coqettu.kimi.armv7 Require Import armv7_common memrchr_armv7.
Import ARM7Notations.
Open Scope N.

Definition memrchr_entry : addr := 0x5b4a8.
Definition memrchr_return : addr := 0x5b4c4.
Definition memrchr_sentinel : N := 0xffffffff.

Lemma memrchr_addr_eq (s r n : N) :
  0 < s -> s+n <= 2^32 -> r < n -> s ⊕ r = s+r.
Proof. intros. psimpl. rewrite N.mod_small by lia. reflexivity. Qed.

Definition memrchr_suffix (m : memory) (s c r n : N) : Prop :=
  forall j, r < j -> j < n -> m Ⓑ[s ⊕ j] <> c mod 2^8.

Definition memrchr_frame (s0 s : store) : Prop :=
  0 < s0 R_R0 /\ s0 R_R0 + s0 R_R2 <= 2^32 /\
  s V_MEM32 = s0 V_MEM32 /\ s R_SP = s0 R_SP /\ s R_LR = s0 R_LR.

Definition memrchr_scan (s0 s : store) : Prop :=
  exists r, (r < s0 R_R2 \/ r = memrchr_sentinel) /\
    s R_R3 = (s0 R_R0) ⊕ r /\ s R_R12 = (s0 R_R0) ⊖ 1 /\
    s R_R1 = (s0 R_R1) mod 2^8 /\
    memrchr_suffix (s0 V_MEM32) (s0 R_R0) (s0 R_R1) r (s0 R_R2) /\
    (r = memrchr_sentinel ->
      forall j, j < s0 R_R2 -> s0 V_MEM32 Ⓑ[(s0 R_R0) ⊕ j] <> (s0 R_R1) mod 2^8) /\
    memrchr_frame s0 s.

Definition memrchr_post (s0 s : store) : Prop :=
  exists r,
    ((r = memrchr_sentinel /\ s R_R0 = 0 /\
      forall j, j < s0 R_R2 -> s0 V_MEM32 Ⓑ[(s0 R_R0) ⊕ j] <> (s0 R_R1) mod 2^8) \/
     (r < s0 R_R2 /\ s R_R0 = (s0 R_R0) ⊕ r /\
      s0 V_MEM32 Ⓑ[(s0 R_R0) ⊕ r] = (s0 R_R1) mod 2^8)) /\
    memrchr_frame s0 s.

Definition memrchr_invs (s0 : store) (t : trace) : option Prop :=
  match t with
  | (Addr a, s) :: _ =>
      match a with
      | 0x5b4a8 => Some (s = s0)
      | 0x5b4b2 => Some (memrchr_scan s0 s)
      | 0x5b4c4 => Some (memrchr_post s0 s)
      | _ => None
      end
  | _ => None
  end.

Definition memrchr_exit (t : trace) : bool :=
  match t with
  | (Addr a, _) :: _ => a =? memrchr_return
  | _ => false
  end.

Theorem memrchr_nwc : forall s1 s2, memrchr_armv7 s1 = memrchr_armv7 s2.
Proof. reflexivity. Qed.

Theorem memrchr_welltyped : welltyped_prog arm7typctx memrchr_armv7.
Proof. exact welltyped. Qed.

Theorem memrchr_preserves_memory :
  forall_endstates memrchr_armv7 (fun _ s _ s' => s V_MEM32 = s' V_MEM32).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem memrchr_preserves_lr :
  forall_endstates memrchr_armv7 (fun _ s _ s' => s R_LR = s' R_LR).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem memrchr_preserves_callee_saved :
  forall v,
    match v with
    | R_R4 | R_R5 | R_R6 | R_R7 | R_R8 | R_R9 | R_R10 | R_R11 | R_SP => true
    | _ => false
    end = true ->
    forall_endstates memrchr_armv7 (fun _ s _ s' => s v = s' v).
Proof.
  intros v HV. apply noassign_prog_same.
  destruct v; simpl in HV; try discriminate; prove_noassign.
Qed.

Theorem memrchr_correct :
  forall prog (EXT : prog_subset memrchr_armv7 prog) s0 t xs
         (ENTRY : startof t xs = (Addr memrchr_entry, s0))
         (MDL : models arm7typctx s0)
         (VALID : 0 < s0 R_R0 /\ s0 R_R0 + s0 R_R2 <= 2^32),
    satisfies_all prog (memrchr_invs s0) memrchr_exit (xs :: t).
Proof.
  intros prog EXT s0 t [x' s'] ENTRY MDL VALID.
  eapply satisfies_all_pmono with (p1 := memrchr_armv7); [exact EXT | |].
  - intros a s1 t1 EXIT NOCODE. unfold memrchr_invs.
    repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - intros [x1 s1] t1 START. rewrite ENTRY in START.
    clear - s0 MDL VALID START.
    rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
    apply prove_invs.
    + simpl. rewrite ENTRY. arm7_step. reflexivity.
    + intros.
      erewrite startof_prefix in ENTRY; try eassumption.
      eapply models_at_invariant; try eassumption.
        apply memrchr_welltyped.
      intro MDL1.
      clear - PRE MDL1 VALID.
      destruct_inv 32 PRE.

      * simpl in PRE. subst s1. do 4 arm7_step.
        unfold memrchr_scan, memrchr_frame, memrchr_sentinel.
        exists ((s0 R_R2) ⊖ 1).
        destruct (N.eq_dec (s0 R_R2) 0) as [NZ|NZ].
        -- subst. repeat split; elimstore; psimpl; try reflexivity; try lia.
           all: try (right; reflexivity).
           intros j HJ1 HJ2. lia.
        -- repeat split; elimstore; psimpl; try reflexivity; try lia.
           all: try (rewrite msub_sub by lia; lia).
           all: try (left; lia).
           all: try (intros j HJ1 HJ2; rewrite msub_sub in HJ1 by lia; lia).

      * unfold memrchr_scan, memrchr_frame, memrchr_sentinel in *.
        destruct PRE as (r & CASE & R3 & R12 & R1 & SUFFIX & EXH & P0 & PN & MEM & SP & LR).
        do 2 arm7_step.
        -- destruct (1 ⊕ r =? 0) eqn:E; cbn in BC; try discriminate.
           arm7_step. unfold memrchr_post.
           exists r. split; [|repeat split; assumption]. left.
           assert (HS : r = memrchr_sentinel).
           { destruct CASE as [LT|EQ]; [|exact EQ]. exfalso.
             psimpl in E. rewrite !N.mod_small in E by lia. lia. }
           repeat split; try assumption; try reflexivity.
           intros j HJ. exact (EXH HS j HJ).
        -- destruct (1 ⊕ r =? 0) eqn:E; cbn in BC; try discriminate.
           assert (HR : r < s0 R_R2).
           { destruct CASE as [LT|EQ]; [exact LT|]. exfalso.
             subst r. cbn in E. discriminate. }
           do 4 arm7_step. arm7_step.
           ++ apply N.eqb_eq in BC0. arm7_step. unfold memrchr_post.
              exists r. split; [|repeat split; assumption]. right.
              repeat split; try assumption; try reflexivity.
              psimpl in BC0.               rewrite (memrchr_addr_eq (s0 R_R0) r (s0 R_R2)) by (destruct VALID; assumption). exact BC0.
           ++ apply N.eqb_neq in BC0. unfold memrchr_scan, memrchr_sentinel.
              exists (r ⊖ 1). repeat split; elimstore; psimpl; try assumption; try reflexivity.
              Unshelve.
              all: try (rewrite msub_sub by lia; lia).
              all: try (destruct (N.eq_dec r 0) as [Z|Z]; [subst; right; reflexivity|left; lia]).
              intros j HJ1 HJ2. destruct (N.eq_dec j r) as [JE|JE].
              all: try (subst j; psimpl in BC0;
                rewrite (memrchr_addr_eq (s0 R_R0) r (s0 R_R2))
                  by (destruct VALID; assumption); exact BC0).
              all: try (apply SUFFIX; lia).
              intro HS0. destruct (N.eq_dec r 0) as [Z|NZ].
              ** subst r. intros j HJ. destruct (N.eq_dec j 0) as [JE|JE].
                 --- subst j. psimpl in BC0.
                     rewrite (memrchr_addr_eq (s0 R_R0) 0 (s0 R_R2))
                       by (destruct VALID; assumption). rewrite N.add_0_r. exact BC0.
                 --- apply SUFFIX; lia.
              ** exfalso. rewrite msub_sub in HS0 by lia.
                 rewrite N.mod_small in HS0 by lia.
                 unfold memrchr_sentinel in HS0. lia.
Qed.
