(* memmove -- copy memory, areas may overlap (musl x86_64, C)

   SEMANTICS
   ---------
   musl's memmove (src/string/memmove.c) is, with WS = 8,

       if (d==s) return d;
       if ((uintptr_t)s-(uintptr_t)d-n <= -2*n) return memcpy(d, s, n);
       if (d<s) {
           if ((uintptr_t)s % WS == (uintptr_t)d % WS) {
               while ((uintptr_t)d % WS) { if (!n--) return dest; *d++ = *s++; }
               for (; n>=WS; n-=WS, d+=WS, s+=WS) *(WT * )d = *(WT * )s;
           }
           for (; n; n--) *d++ = *s++;
       } else {
           if ((uintptr_t)s % WS == (uintptr_t)d % WS) {
               while ((uintptr_t)(d+n) % WS) { if (!n--) return dest; d[n] = s[n]; }
               while (n>=WS) n-=WS, *(WT * )(d+n) = *(WT * )(s+n);
           }
           while (n) n--, d[n] = s[n];
       }
       return dest;

   The second test sends areas that do not overlap to memcpy (a tail jump,
   composed with memcpy_correct from proofs/memcpy_proof.v).  Overlapping
   areas are copied forward (byte loop with MOVSB, 8-byte loop, byte loop)
   when d < s and backward when d > s.  The copy is tracked as the set of
   destination offsets written so far (lib/x64_mmove.v): forward [0,k),
   backward [k,n); no load ever reads a source byte that an earlier store
   overwrote.

   SPECIFICATION (man 3 memmove, Linux man-pages 6.9.1)
   ----------------------------------------------------
     The memmove() function copies n bytes from memory area src to memory
     area dest.  The memory areas may overlap: copying takes place as though
     the bytes in src are first copied into a temporary array that does not
     overlap src or dest, and the bytes are then copied from the temporary
     array to dest.
     RETURN VALUE: The memmove() function returns a pointer to dest.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            memmove at 0x34680, memcpy at 0x23a40 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see lift.sh and programs/memmove_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = d, RSI = s, RDX = n; RSP = rsp; DF = 0; m = memory.
            Precondition (memmove_ok): n < 2^63; neither area reaches the
            end of the address space (d + n < 2^64, s + n < 2^64); the
            two areas are outside the 16 bytes below rsp (memcpy's saved
            registers).  The areas may overlap each other arbitrarily.
   Output:  At a RET (memmove's 0x134732/0x134790 or memcpy's 0x123baa/
            0x123c6e): RAX = d; d[i] = (old) s[i] for i < n; every byte outside
            d[0..n) and the 16 bytes below rsp is unchanged; RSP = rsp; RBX,
            RBP, R12-R15 are unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.memmove_amd64 CoqEtTu.programs.memcpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_tail
               CoqEtTu.lib.x64_memcpy_sets CoqEtTu.lib.x64_mmove CoqEtTu.lib.x64_callback.
Require Import CoqEtTu.proofs.memcpy_inv CoqEtTu.proofs.memcpy_proof.
Open Scope N.

Definition memmove_ok (d s n rsp:N) :=
  n < 2^63 /\ d + n < 2^64 /\ s + n < 2^64 /\
  ~ overlap 64 d n (rsp ⊖ 16) 16 /\ ~ overlap 64 s n (rsp ⊖ 16) 16.

Definition memmove_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x134732 | 0x134790 | 0x123baa | 0x123c6e => true
  | _ => false end | _ => false end.

Definition memmove_post (s0:store) (m d s n:N) (st:store) :=
  st R_RAX = d /\ (forall i, i < n -> st V_MEM64 Ⓑ[d ⊕ i] = m Ⓑ[s ⊕ i]) /\
  (forall b, ~ (msub 64 b d < n) -> 16 <= msub 64 b (s0 R_RSP ⊖ 16) -> st V_MEM64 Ⓑ[b] = m Ⓑ[b]) /\
  st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

(* the common frame of every loop *)
Definition mframe (s0:store) (d:N) (st:store) :=
  st R_RAX = d /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

Definition memmove_invs (s0:store) (m d s n:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x134680 => Some (st V_MEM64 = m /\ st R_RDI = d /\ st R_RSI = s /\ st R_RDX = n /\ st R_DF = 0 /\
                      st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  (* forward, d < s *)
  | 0x1346c6 => Some (exists k, k <= n /\ cpy m (st V_MEM64) d s (fun i => i < k) /\
                      st R_RDI = d + k /\ st R_RSI = s + k /\ st R_RDX = n - k /\
                      d < s /\ st R_DF = 0 /\ mframe s0 d st)
  | 0x13470c => Some (exists k j, k + j <= n /\ j mod 8 = 0 /\ j <= (n - k) - (n - k) mod 8 /\
                      cpy m (st V_MEM64) d s (fun i => i < k + j) /\
                      st R_RDI = d + k /\ st R_RSI = s + k /\ st R_RDX = n - k /\ st R_RCX = j /\
                      st R_R9 = (n - k) - (n - k) mod 8 /\ d < s /\ mframe s0 d st)
  | 0x13472d => Some (exists k j, k + j <= n /\ cpy m (st V_MEM64) d s (fun i => i < k + j) /\
                      st R_RDI = d + k /\ st R_RSI = s + k /\ st R_RDX = n - k /\ st R_RCX = j /\
                      d < s /\ mframe s0 d st)
  (* backward, s < d *)
  | 0x134738 => Some (exists k, k <= n /\ cpy m (st V_MEM64) d s (fun i => k <= i < n) /\
                      st R_RDX = k /\ st R_RSI = s /\ s < d /\ mframe s0 d st)
  | 0x13476c => Some (exists k c, k <= n /\ k mod 8 <= c <= k /\ c mod 8 = k mod 8 /\
                      cpy m (st V_MEM64) d s (fun i => c <= i < n) /\
                      st R_RDX = k /\ st R_RCX = c /\ st R_R8 = k mod 8 /\
                      st R_RSI = s /\ s < d /\ mframe s0 d st)
  | 0x13478b => Some (exists k, k <= n /\ cpy m (st V_MEM64) d s (fun i => k <= i < n) /\
                      st R_RDX = k /\ st R_RSI = s /\ s < d /\ mframe s0 d st)
  | 0x134732 | 0x134790 | 0x123baa | 0x123c6e => Some (memmove_post s0 m d s n st)
  | _ => None
  end | _ => None end.

Definition memmove_code : program := updateall2 memmove_amd64 memcpy_amd64.

Lemma memmove_code_welltyped: welltyped_prog x64typctx memmove_code.
Proof. apply cb_welltyped; [exact memmove_amd64.welltyped | exact memcpy_amd64.welltyped]. Qed.

(* destruct_inv is slow on the union with memcpy's code; memcpy's
   addresses carry no memmove invariant except its exits. *)
Lemma memmove_precond: forall s0 m d s n a st t,
  get_precondition memmove_code (memmove_invs s0 m d s n) memmove_exit a st t =
  get_precondition memmove_amd64 (memmove_invs s0 m d s n) memmove_exit a st t.
Proof.
  intros. unfold get_precondition. destruct (memmove_exit _) eqn:X; [reflexivity|].
  unfold memmove_code, updateall2, updateall.
  destruct (memcpy_amd64 st a) eqn:MC; [|reflexivity].
  destruct (memmove_amd64 st a) eqn:MM; [reflexivity|].
  unfold memmove_invs.
  repeat first
  [ reflexivity | discriminate X | (vm_compute in MC; discriminate MC)
  | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

(* the memcpy test: s - n - d <= -2n (mod 2^64) means the areas are disjoint *)
Lemma memcpy_branch_nov: forall d s n, d < 2^64 -> s < 2^64 -> n < 2^63 ->
  (0 ⊖ n ⊖ n <? s ⊖ n ⊖ d) = false -> nov d s n.
Proof.
  intros d s n DB SB NB BC i j I J E. apply N.ltb_ge in BC.
  unfold msub in *. change (2^64) with 18446744073709551616 in *.
  change (2^63) with 9223372036854775808 in *. lia.
Qed.

Ltac ml := unfold msub in *; change (2^64) with 18446744073709551616 in *;
  change (2^63) with 9223372036854775808 in *; lia.

Ltac post_tac C1 C2 :=
  repeat first
  [ exact C1 | (intros ? ? _; apply C2; assumption)
  | match goal with |- callee_saved_eq _ _ => callee_saved_tac | |- _ /\ _ => split end
  | sreflexivity | sassumption | (cb_reg; first [reflexivity | assumption]) ].

Ltac fin_tac DS :=
  repeat match goal with |- _ /\ _ => split end;
  try exact DS; try reflexivity; try assumption; try (unfold mframe; cb_reg; conj_tac).

Theorem memmove_correct:
  forall prog s0 t s' x' m d s n
         (MEMMOVE: prog_subset memmove_amd64 prog) (MEMCPY: prog_subset memcpy_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x134680, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (D: s0 R_RDI = d) (S: s0 R_RSI = s) (Nn: s0 R_RDX = n)
         (DF: s0 R_DF = 0) (OK: memmove_ok d s n (s0 R_RSP)),
  satisfies_all prog (memmove_invs s0 m d s n) memmove_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m d s n MEMMOVE MEMCPY ENTRY MDL MEM D S Nn DF OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (DB: d < 2^64) by (rewrite <- D; apply (MDL R_RDI 64); reflexivity).
  assert (SB: s < 2^64) by (rewrite <- S; apply (MDL R_RSI 64); reflexivity).
  set (p := memmove_code).
  eapply satisfies_all_pmono with (p1:=p).
  { apply updateall2_lub; assumption. }
  { intros a s1 t1 EXIT NOCODE. unfold p, memmove_code, updateall2, updateall in NOCODE.
    destruct (memcpy_amd64 s1 a) eqn:MC; [discriminate NOCODE|].
    unfold memmove_invs.
    repeat first
    [ reflexivity | discriminate EXIT | (vm_compute in NOCODE; discriminate NOCODE) | (vm_compute in MC; discriminate MC)
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ]. }
  intros [x1 s1] t1 START.
  assert (START2: startof t1 (x1,s1) = (Addr 0x134680, s0)) by (etransitivity; [exact START | exact ENTRY]).
  clear START. rename START2 into START.
  apply prove_invs.
  simpl. rewrite START. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in START; try eassumption.
  eapply models_at_invariant; try eassumption. apply memmove_code_welltyped. intro MDL1.
  pose proof OK as (N63 & DN & SN & NDS & NSS).
  clear - PRE MDL MDL1 OK N63 DN SN NDS NSS RB DB SB START.
  unfold p in PRE. rewrite memmove_precond in PRE.
  destruct_inv 64 PRE.
  - (* entry *)
    destruct PRE as (MEM & RDI & RSI & RDX & DF & RSP & CS).
    do 3 x64_step.
    { apply N.eqb_eq in BC. split; [reflexivity|]. rewrite MEM, BC.
      split; [reflexivity|]. split; [reflexivity|]. conj_tac. }
    do 8 x64_step.
    2: { (* disjoint: tail-call memcpy *)
      do 2 x64_step.
      match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s5 := S) end.
      apply (models_after_steps p _ _ _ _ s5 t _ s2 t0 MDL1 memmove_code_welltyped). intro MDL5.
      assert (NOV: nov d s n) by (apply memcpy_branch_nov; assumption).
      assert (R5: s5 R_RSP = s0 R_RSP) by (unfold s5; cb_reg; exact RSP).
      assert (CS5: callee_saved_eq s0 s5) by (unfold s5; callee_saved_tac).
      eapply (tail_leaf_ni p memcpy_amd64 _ _ (memcpy_invs s5 m d s n) memcpy_exit).
      + apply prog_subset_updateall2.
      + intros a st t' EXIT NOCODE. unfold memcpy_invs.
        repeat first
        [ reflexivity | discriminate EXIT | discriminate NOCODE
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
      + intros t' [x'' s''] START'.
        apply memcpy_correct;
          first [ apply prog_subset_refl | exact START' | exact MDL5 | reflexivity
                | (unfold s5; cb_reg; assumption)
                | (rewrite R5; exact (conj NOV (conj NDS (conj NSS N63)))) ].
      + intros a st t' NC X2. unfold memmove_invs, memmove_exit. unfold memcpy_exit in X2.
        repeat first
        [ split | reflexivity | (exfalso; apply NC; reflexivity) | discriminate X2
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
      + intros a st t' X2. unfold memmove_exit, memmove_invs, memcpy_invs. unfold memcpy_exit in X2.
        repeat first
        [ discriminate X2
        | (split; [reflexivity|]; unfold post_or_true, true_inv; intro POST)
        | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
        all: destruct POST as (PA & PB & PC & PR & PCS).
        all: split; [exact PA|]; split; [exact PB|]; split; [rewrite <- R5; exact PC|].
        all: split; [rewrite PR; exact R5|]; exact (callee_saved_eq_trans _ _ _ CS5 PCS).
      + intros [[a|i] st] t'; reflexivity.
      + intros [[a|i] st] t'; reflexivity.
      + intros a st t' X. unfold memcpy_exit in X. addr_cases X; discriminate.
      + split; reflexivity.
      + intros. split; reflexivity. }
    do 4 x64_step.
    all: repeat x64_step.
    all: apply N.eqb_neq in BC.
    1-2: apply N.ltb_lt in BC1.
    3-4: apply N.ltb_ge in BC1.
    all: assert (CP0: forall W:N -> Prop, (forall i, ~ W i) -> cpy m (s2 V_MEM64) d s W)
           by (intros W NW; rewrite MEM; eapply cpy_equiv; [|apply cpy_empty]; intro i; split; [intros []|apply NW]).
    + (* forward, same alignment *)
      exists 0. split. lia. split. apply CP0. intro i. lia.
      split. lia. split. lia. split. lia. split. exact BC1. split. exact DF. unfold mframe. cb_reg. conj_tac.
    + (* forward, different alignment: byte loop *)
      exists 0, 0. split. lia. split. apply CP0. intro i. lia.
      split. lia. split. lia. split. lia. split. reflexivity. split. exact BC1. unfold mframe. cb_reg. conj_tac.
    + (* backward, same alignment *)
      exists n. split. lia. split. apply CP0. intro i. lia.
      split. reflexivity. split. reflexivity. split. lia. unfold mframe. cb_reg. conj_tac.
    + (* backward, different alignment: byte loop *)
      exists n. split. lia. split. apply CP0. intro i. lia.
      split. reflexivity. split. reflexivity. split. lia. unfold mframe. cb_reg. conj_tac.
  - (* forward alignment loop *)
    destruct PRE as (k & KN & CP & RDI & RSI & RDX & DS & DF & RAX & RSP & CS).
    repeat x64_step.
    + (* aligned: on to the 8-byte loop *)
      exists k, 0. split. lia. split. reflexivity. split. lia.
      split. eapply cpy_equiv; [|exact CP]. intro i. lia.
      split. reflexivity. split. exact RSI. split. reflexivity.
      split. apply N.eqb_eq in BC. exact BC.
      split. apply land_align8. lia. split. exact DS. unfold mframe. cb_reg. conj_tac.
    + (* n ran out *)
      apply N.eqb_eq in BC0. assert (K: k = n) by lia. rewrite K in CP.
      destruct (cpy_done m _ d s n _ (fun i => iff_refl _) CP) as [C1 C2].
      post_tac C1 C2.
    + (* MOVSB *)
      apply N.eqb_neq in BC0.
      exists (k + 1). split. lia.
      split. rewrite (fwd_load m (s2 V_MEM64) d s k n k 1 (s + k) CP DS ltac:(lia) (N.le_refl k)) by (first [lia | reflexivity]).
        apply fwd_store. exact CP. lia. lia. reflexivity. reflexivity.
      split. ml. split. ml. split. ml. fin_tac DS.
  - (* forward 8-byte loop *)
    destruct PRE as (k & j & KJ & J8 & JQ & CP & RDI & RSI & RDX & RCX & R9 & DS & RAX & RSP & CS).
    repeat x64_step.
    + (* done: on to the byte loop *)
      apply N.eqb_eq in BC.
      exists (k + j), 0. split. lia. split. eapply cpy_equiv; [|exact CP]. intro i. lia.
      split. ml. split. ml. split. ml. fin_tac DS.
    + (* copy 8 bytes *)
      apply N.eqb_neq in BC.
      assert (J8': j + 8 <= n - k - (n - k) mod 8) by ml.
      exists k, (j + 8). split. lia. split. ml. split. exact J8'.
      split.
      { rewrite (fwd_load m (s2 V_MEM64) d s (k + j) n (k + j) 8 (s + k + j) CP DS ltac:(lia) (N.le_refl _))
          by first [lia | rewrite N.add_assoc; reflexivity].
        eapply cpy_equiv; [|apply (fwd_store m (s2 V_MEM64) d s (k + j) 8 (d + k + j) (s + k + j) CP)].
        intro i. lia. lia. ml. rewrite N.add_assoc; reflexivity. rewrite N.add_assoc; reflexivity. }
      split. reflexivity. split. reflexivity. split. exact RDX. split. ml. fin_tac DS.
  - (* forward byte loop *)
    destruct PRE as (k & j & KJ & CP & RDI & RSI & RDX & RCX & DS & RAX & RSP & CS).
    repeat x64_step.
    + (* done *)
      apply N.eqb_eq in BC.
      assert (E: forall i, i < k + j <-> i < n) by (intro i; lia).
      destruct (cpy_done m _ d s n _ E CP) as [C1 C2].
      post_tac C1 C2.
    + (* copy a byte *)
      apply N.eqb_neq in BC.
      exists k, (j + 1). split. lia.
      split.
      { rewrite (fwd_load m (s2 V_MEM64) d s (k + j) n (k + j) 1 (s + k + j) CP DS ltac:(lia) (N.le_refl _))
          by first [lia | rewrite N.add_assoc; reflexivity].
        eapply cpy_equiv; [|apply (fwd_store m (s2 V_MEM64) d s (k + j) 1 (d + k + j) (s + k + j) CP)].
        intro i. lia. lia. ml. rewrite N.add_assoc; reflexivity. rewrite N.add_assoc; reflexivity. }
      split. reflexivity. split. reflexivity. split. reflexivity. split. ml. fin_tac DS.
  - (* backward alignment loop *)
    destruct PRE as (k & KN & CP & RDX & RSI & SD & RAX & RSP & CS).
    repeat x64_step.
    + (* aligned: on to the 8-byte loop *)
      exists k, k. split. lia. split. ml. split. reflexivity. split. exact CP. fin_tac SD.
    + (* n ran out *)
      apply N.eqb_eq in BC0. rewrite BC0 in CP.
      assert (E: forall i, 0 <= i < n <-> i < n) by (intro i; lia).
      destruct (cpy_done m _ d s n _ E CP) as [C1 C2].
      post_tac C1 C2.
    + (* copy byte k-1 *)
      apply N.eqb_neq in BC0.
      exists (k - 1). split. lia.
      split.
      { rewrite (bwd_load m (s2 V_MEM64) d s k n (k - 1) 1 (s + k ⊖ 1) CP SD ltac:(lia) ltac:(lia)) by ml.
        apply bwd_store. exact CP. lia. lia. lia. lia. ml. ml. }
      split. ml. fin_tac SD.
  - (* backward 8-byte loop *)
    destruct PRE as (k & c & KN & CK & C8 & CP & RDX & RCX & R8 & RSI & SD & RAX & RSP & CS).
    repeat x64_step.
    + (* done: on to the byte loop *)
      apply N.eqb_eq in BC.
      exists (k mod 8). split. ml. split. rewrite <- BC. exact CP. fin_tac SD.
    + (* copy the 8 bytes below c *)
      apply N.eqb_neq in BC.
      assert (C8': k mod 8 + 8 <= c) by ml.
      exists k, (c - 8). split. exact KN. split. ml. split. ml.
      split.
      { rewrite (bwd_load m (s2 V_MEM64) d s c n (c - 8) 8 (s + c ⊖ 8) CP SD ltac:(lia) ltac:(lia)) by ml.
        apply bwd_store. exact CP. lia. lia. lia. lia. ml. ml. }
      split. exact RDX. split. ml. fin_tac SD.
  - (* backward byte loop *)
    destruct PRE as (k & KN & CP & RDX & RSI & SD & RAX & RSP & CS).
    repeat x64_step.
    + (* done *)
      apply N.eqb_eq in BC. rewrite BC in CP.
      assert (E: forall i, 0 <= i < n <-> i < n) by (intro i; lia).
      destruct (cpy_done m _ d s n _ E CP) as [C1 C2].
      post_tac C1 C2.
    + (* copy byte k-1 *)
      apply N.eqb_neq in BC.
      exists (k - 1). split. lia.
      split.
      { rewrite (bwd_load m (s2 V_MEM64) d s k n (k - 1) 1 (s + k ⊖ 1) CP SD ltac:(lia) ltac:(lia)) by ml.
        apply bwd_store. exact CP. lia. lia. lia. lia. ml. ml. }
      split. ml. fin_tac SD.
Qed.
Print Assumptions memmove_correct.
