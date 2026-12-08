(* Calling an unknown function through a pointer (a comparison callback).

   The callee is any program pc entered at f.  Its contract (cb_contract) is a
   hypothesis of the caller's theorem: from entry state s1, the only way it
   leaves its code is by returning to the return address r = s1[RSP], and
   when it gets there RAX's low 32 bits = cf (RDI) (RSI) of s1, memory has
   changed only in the Fc bytes below s1's RSP, RSP = s1's RSP + 8, and RBX,
   RBP, R12-R15 and DF are preserved (the System V ABI's requirements).  cf
   is a fixed function: each caller theorem assumes the contract only for the
   states the caller actually passes.  call_ret composes such a callee with a
   caller inside any program containing both (via Picinae's exec_subroutine).

   Model:   Written by Claude Opus 5.5 (claude-opus-5-5), an AI model by
            Anthropic, and machine-checked by Rocq. *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose.
Open Scope N.

(* The callee's contract: a postcondition P holding when control reaches the
   return address r, and no other way out of the callee's code. *)
Definition ret_invs (r:N) (P:store -> Prop) (t:trace) :=
  match t with (Addr a,st)::_ => if a =? r then Some (P st) else None | _ => None end.
Definition ret_exit (r:N) (t:trace) := match t with (Addr a,_)::_ => a =? r | _ => false end.

Definition cb_ret (s1:store) := s1 V_MEM64 Ⓠ[s1 R_RSP].
Definition cb_post (cf:N -> N -> N) (Fc:N) (s1 st:store) :=
  st R_RAX mod 2^32 = cf (s1 R_RDI) (s1 R_RSI) /\ stack_frame (s1 V_MEM64) (st V_MEM64) (s1 R_RSP) Fc /\
  st R_RSP = s1 R_RSP ⊕ 8 /\ callee_saved_eq s1 st /\ st R_DF = s1 R_DF.
Definition cb_contract (pc:program) (f:N) (cf:N -> N -> N) (Fc:N) (s1:store) :=
  forall t xs', startof t xs' = (Addr f, s1) ->
  satisfies_all pc (ret_invs (cb_ret s1) (cb_post cf Fc s1)) (ret_exit (cb_ret s1)) (xs'::t).

(* The callee's invariants seen from the whole program: the postcondition at r,
   False anywhere outside the callee's code. *)
Definition ret_close (pc:program) (r:N) (P:store -> Prop) (t:trace) :=
  match t with (Addr a,s)::_ => if a =? r then Some (P s) else if pc s a then None else Some False
  | _ => None end.

Theorem call_ret:
  forall p pc Invs1 xp1 f r P s1 t1
    (PS: prog_subset pc p) (RIN: forall s, p s r <> None)
    (CALLER: forall a s t, pc s a <> None -> Invs1 ((Addr a,s)::t) = None /\ xp1 ((Addr a,s)::t) = false)
    (RCALLER: forall s t, Invs1 ((Addr r,s)::t) = None /\ xp1 ((Addr r,s)::t) = false)
    (CALLEE: forall t xs', startof t xs' = (Addr f, s1) -> satisfies_all pc (ret_invs r P) (ret_exit r) (xs'::t))
    (POST: forall s' t2, startof t2 (Addr r, s') = (Addr f, s1) -> P s' ->
           nextinv p Invs1 xp1 true ((Addr r,s')::t2++t1)),
  nextinv p Invs1 xp1 true ((Addr f,s1)::t1).
Proof.
  unfold nextinv. intros p pc Invs1 xp1 f r P s1 t1 PS RIN CALLER RCALLER CALLEE POST XP.
  eapply exec_subroutine with (Invs2 := ret_close pc r P) (xp2 := ret_exit r).
  - intros t xs' START. eapply satisfies_all_pmono_ext with (Invs := ret_invs r P).
    + exact PS.
    + intros a s t' X _. unfold ret_invs. unfold ret_exit in X. rewrite X. reflexivity.
    + intros [|[[a|i] s] t'] H; try reflexivity. unfold ret_close, ret_invs, ret_exit in *.
      destruct (a =? r). reflexivity. destruct H as [H|H]. discriminate H.
      destruct (pc s a). reflexivity. contradiction.
    + intros xs'' t'' S. apply CALLEE. rewrite S. exact START.
  - split; [|split].
    + intros [|[[a|i] s] t].
      * cbv [effinv effexit ret_close ret_exit effinv_impl]. split; [|reflexivity].
        destruct (Invs1 nil), (xp1 nil); cbv [orb]; tauto.
      * cbv [effinv effexit ret_close ret_exit].
        destruct (a =? r) eqn:E.
        -- apply N.eqb_eq in E. subst a. destruct (RCALLER s t) as [I1 X1]. rewrite I1, X1.
           destruct (p s r) eqn:PR; [|contradiction (RIN s)]. split; [cbv [effinv_impl orb]; tauto | reflexivity].
        -- destruct (pc s a) eqn:PCA.
           ++ destruct (CALLER a s t) as [I1 X1]. rewrite PCA. discriminate. rewrite I1, X1.
              rewrite (PS _ _ _ PCA). split; [cbv [effinv_impl orb]; tauto | reflexivity].
           ++ split. destruct (Invs1 _), (xp1 _), (p s a); cbv [effinv_impl orb]; tauto.
              destruct (p s a); reflexivity.
      * cbv [effinv effexit ret_close ret_exit]. split; [|reflexivity].
        destruct (Invs1 _), (xp1 _); cbv [effinv_impl orb]; tauto.
    + intros [[a|i] s] t; reflexivity.
    + intros [[a|i] s] t; reflexivity.
  - intros a' s' t2 ENTRY XP' UT PRE.
    unfold get_postcondition, ret_exit in PRE. destruct (a' =? r) eqn:E; [|contradiction PRE].
    apply N.eqb_eq in E. subst a'. destruct (p s' r); [|contradiction PRE].
    unfold ret_close in PRE. rewrite N.eqb_refl in PRE.
    apply POST; [exact ENTRY|exact PRE|].
    rewrite app_comm_cons. apply exec_prog_app.
      eapply exec_prog_tail. eassumption.
      destruct t1. exact I. simpl. rewrite ENTRY. eapply exec_prog_final. eassumption.
      assumption.
Qed.

Lemma cb_subset: forall (pc q:program), (forall s a, pc s a <> None -> q s a = None) -> prog_subset pc (updateall2 pc q).
Proof.
  intros pc q D s a insn H. unfold updateall2, updateall. rewrite D by (rewrite H; discriminate). exact H.
Qed.

Lemma cb_welltyped: forall (pc q:program), welltyped_prog x64typctx pc -> welltyped_prog x64typctx q ->
  welltyped_prog x64typctx (updateall2 pc q).
Proof.
  intros pc q W1 W2 s a. unfold updateall2, updateall. destruct (q s a) as [[sz x]|] eqn:Q.
  pose proof (W2 s a) as W. rewrite Q in W. exact W. apply W1.
Qed.

(* the result as a signed 32-bit integer *)
Definition cmp_neg (v:N) := 2^31 <= v mod 2^32.

(* Stack-slot helpers for callers that keep state in their own frame across a callback. *)
Lemma slot_other: forall (M:memory) rsp j k v, 8 <= k <= 2^62 -> 8 <= j <= 2^62 -> (k + 8 <= j \/ j + 8 <= k) ->
  (M [Ⓠ rsp ⊖ j := v]) Ⓠ[rsp ⊖ k] = M Ⓠ[rsp ⊖ k].
Proof.
  intros M rsp j k v K J D. apply getmem_noverlap. intros [x [y [X [Y E]]]].
  unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma slot_same: forall (M:memory) a v, (M [Ⓠ a := v]) Ⓠ[a] = v mod 2^64.
Proof. intros. apply getmem_setmem. discriminate. Qed.

Lemma slot_frame: forall M M' rsp R Fc k, stack_frame M M' (rsp ⊖ R) Fc -> R + Fc < 2^62 -> 8 <= k <= R ->
  M' Ⓠ[rsp ⊖ k] = M Ⓠ[rsp ⊖ k].
Proof.
  intros M M' rsp R Fc k SF B K. apply (stack_frame_get8 _ _ _ Fc _ SF). lia.
  unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma frame_compose: forall m M M' rsp R Fc, stack_frame m M rsp (R + Fc) -> stack_frame M M' (rsp ⊖ R) Fc ->
  R + Fc < 2^62 -> stack_frame m M' rsp (R + Fc).
Proof.
  intros m M M' rsp R Fc S1 S2 B. eapply (stack_frame_trans _ _ _ _ _ _ _ S1 S2).
  intros b H. split. exact H. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma frame_weaken: forall m M rsp F F', stack_frame m M rsp F -> F <= F' -> F' < 2^63 -> stack_frame m M rsp F'.
Proof.
  intros m M rsp F F' S FF B b H. apply S. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma frame_read8: forall m M rsp F a, stack_frame m M rsp F -> F < 2^62 -> ~ overlap 64 a 8 (rsp ⊖ F) F ->
  M Ⓠ[a] = m Ⓠ[a].
Proof.
  intros m M rsp F a S B NO. apply getmem_frame_mem. intros a' A'.
  rewrite <- !getmem_1 with (e:=LittleE). apply S.
  destruct (N.le_gt_cases F (msub 64 a' (msub 64 rsp F))) as [H|H]. exact H.
  exfalso. apply NO. exists (msub 64 a' a), (msub 64 a' (msub 64 rsp F)). split. exact A'. split. exact H.
  unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

(* When the caller's invariants live only on the caller's code q, the precondition
   computed over the union with an opaque callee pc equals the one over q alone.
   This lets destruct_inv enumerate q's addresses without evaluating pc. *)
Lemma precond_restrict: forall (pc q:program) Invs xp a s t,
  (forall s a, pc s a <> None -> q s a = None) ->
  (forall a s t, q s a = None -> Invs ((Addr a,s)::t) = None) ->
  get_precondition (updateall2 pc q) Invs xp a s t = get_precondition q Invs xp a s t.
Proof.
  intros pc q Invs xp a s t D N. unfold get_precondition. destruct (xp _); [reflexivity|].
  unfold updateall2, updateall. destruct (q s a) eqn:Q. reflexivity.
  destruct (pc s a); [|reflexivity]. rewrite (N a s t Q). reflexivity.
Qed.

Lemma frame_same_store: forall m M rsp F a v, stack_frame m M rsp F ->
  stack_frame (m [Ⓠa := v]) (M [Ⓠa := v]) rsp F.
Proof.
  intros m M rsp F a v SF b B. rewrite !getmem_1.
  destruct (N.lt_ge_cases (msub 64 b a) 8) as [H|H].
  - apply overlap_getbyte_updated. exists 0, (msub 64 b a). split. lia. split. exact H.
    unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
  - rewrite !setmem_frame by exact H. rewrite <- !getmem_1 with (e:=LittleE). apply SF, B.
Qed.

(* Shared tactics for the callback callers. *)
Ltac cb_reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].
Ltac cb_regin H := repeat first [rewrite update_updated in H | rewrite update_frame in H by discriminate].
Ltac cb_blia := change (2^61) with 2305843009213693952 in *; change (2^62) with 4611686018427387904 in *;
  change (2^63) with 9223372036854775808 in *; lia.
Ltac cb_fr := repeat (apply stack_frame_store; [cb_blia|cb_blia|]); apply stack_frame_refl.
Ltac cb_slot := repeat (rewrite slot_other by cb_blia); rewrite slot_same; apply N.mod_small.
