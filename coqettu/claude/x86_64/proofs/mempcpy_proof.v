(* mempcpy -- copy memory, returning the end (musl x86_64, C), composed with memcpy

   SEMANTICS
   ---------
   musl src/string/mempcpy.c:

       void *mempcpy(void *dest, const void *src, size_t n)
       {
           return (char * )memcpy(dest, src, n) + n;
       }

   compiled to PUSH RBX; RBX = n; CALL memcpy; RAX += RBX; POP RBX; RET.
   memcpy's contract (memcpy_proof.v) is used through call_leaf_ni.

   SPECIFICATION (man 3 mempcpy, Linux man-pages 6.9.1)
   ----------------------------------------------------
     The mempcpy() function is nearly identical to the memcpy(3) function.
     It copies n bytes from the object beginning at src into the object
     pointed to by dest.  But instead of returning the value of dest it
     returns a pointer to the byte following the last written byte.
     RETURN VALUE: dest + n.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            mempcpy at 0x658d5, memcpy at 0x23a40 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py (XMM registers as slices of
            R_YMMn; see the overlay's header for what it adds to the trusted
            base).
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = d, RSI = s, RDX = n; RSP = rsp; DF = 0; m = memory.
            Precondition (mempcpy_ok): n < 2^63; the n bytes at d, the n bytes
            at s and the 32 bytes below rsp are pairwise disjoint.
   Output:  At the RET (0x1658e2): RAX = d + n; d[i] = (old) s[i] for i < n;
            every byte outside d[0..n) and the 32 bytes below rsp is
            unchanged; RSP = rsp; RBX, RBP, R12-R15 are unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.mempcpy_amd64 CoqEtTu.programs.memcpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_memcpy_sets CoqEtTu.lib.x64_compose.
Require Import CoqEtTu.proofs.memcpy_inv CoqEtTu.proofs.memcpy_proof.
Open Scope N.

Definition mempcpy_program : program := updateall2 mempcpy_amd64 memcpy_amd64.

Lemma mempcpy_program_welltyped: welltyped_prog x64typctx mempcpy_program.
Proof.
  intros s a. unfold mempcpy_program, updateall2, updateall.
  destruct (memcpy_amd64 s a) as [[sz q]|] eqn:SC.
    pose proof (memcpy_amd64.welltyped s a) as WT. rewrite SC in WT. exact WT.
    apply mempcpy_amd64.welltyped.
Qed.

Definition mempcpy_ok (d s n rsp:N) :=
  nov d s n /\ ~ overlap 64 d n (rsp ⊖ 32) 32 /\ ~ overlap 64 s n (rsp ⊖ 32) 32 /\ n < 2^63.

Definition mempcpy_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x1658e2 => true
  | _ => false end | _ => false end.

Definition mempcpy_post (s0:store) (m d s n:N) (st:store) :=
  st R_RAX = d ⊕ n /\ (forall i, i < n -> st V_MEM64 Ⓑ[d ⊕ i] = m Ⓑ[s ⊕ i]) /\
  (forall b, ~ (msub 64 b d < n) -> 32 <= msub 64 b (s0 R_RSP ⊖ 32) -> st V_MEM64 Ⓑ[b] = m Ⓑ[b]) /\
  st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

Definition mempcpy_invs (s0:store) (m d s n:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x1658d5 => Some (st V_MEM64 = m /\ st R_RDI = d /\ st R_RSI = s /\ st R_RDX = n /\ st R_DF = 0 /\
                      st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | 0x1658d9 => Some (st V_MEM64 = m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX] /\ st R_RDI = d /\ st R_RSI = s /\ st R_RDX = n /\
                      st R_DF = 0 /\ st R_RBX = n /\ st R_RSP = s0 R_RSP ⊖ 8 /\
                      st R_RBP = s0 R_RBP /\ st R_R12 = s0 R_R12 /\ st R_R13 = s0 R_R13 /\
                      st R_R14 = s0 R_R14 /\ st R_R15 = s0 R_R15)
  | 0x1658e2 => Some (mempcpy_post s0 m d s n st)
  | _ => None
  end | _ => None end.

(* a byte at least 32 above rsp-32 is outside the slot rsp-k *)
Lemma far32: forall b rsp k, 32 <= msub 64 b (rsp ⊖ 32) -> (k = 8 \/ k = 16) -> ~ overlap 64 b 1 (rsp ⊖ k) 8.
Proof.
  intros b rsp k B K [x [y [X [Y E]]]]. unfold msub in *. change (2^64) with 18446744073709551616 in *.
  destruct K; subst k; lia.
Qed.

Lemma area32: forall x n rsp i k, ~ overlap 64 x n (rsp ⊖ 32) 32 -> i < n -> (k = 8 \/ k = 16) ->
  ~ overlap 64 (x ⊕ i) 1 (rsp ⊖ k) 8.
Proof.
  intros x n rsp i k NOV I K [a [y [A [Y E]]]]. apply NOV. exists i, (32 - k + y).
  split. exact I. split. lia. clear NOV. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma nov32_16: forall a n rsp, ~ overlap 64 a n (rsp ⊖ 32) 32 -> ~ overlap 64 a n (rsp ⊖ 16 ⊖ 16) 16.
Proof.
  intros a n rsp NOV [i [j [I [J E]]]]. apply NOV. exists i, j. split. exact I. split. lia.
  rewrite E. clear. unfold msub. change (2^64) with 18446744073709551616. lia.
Qed.

Theorem mempcpy_correct:
  forall prog s0 t s' x' m d s n
         (MEMPCPY: prog_subset mempcpy_amd64 prog) (MEMCPY: prog_subset memcpy_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x1658d5, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (D: s0 R_RDI = d) (S: s0 R_RSI = s) (Nn: s0 R_RDX = n)
         (DF: s0 R_DF = 0) (OK: mempcpy_ok d s n (s0 R_RSP)),
  satisfies_all prog (mempcpy_invs s0 m d s n) mempcpy_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m d s n MEMPCPY MEMCPY ENTRY MDL MEM D S Nn DF OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (RBXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=mempcpy_program).
    unfold mempcpy_program. apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold mempcpy_invs.
    unfold mempcpy_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m d s n MDL MEM D S Nn DF OK RB RBXB START.
  rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply mempcpy_program_welltyped. intro MDL1.
  clear - PRE MDL1 OK RB RBXB. rename t1 into t.
  destruct OK as (NOV & NDS & NSS & NB).
  destruct_inv 64 PRE.
  - destruct PRE as (MEM & D & S & Nn & DF & RSP & CS).
    pose proof CS as (B0 & B1 & B2 & B3 & B4 & B5).
    repeat x64_step. conj_tac.
  - destruct PRE as (MEM & RDI & RSI & RDX & DF & RBX & RSP & B1 & B2 & B3 & B4 & B5).
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps mempcpy_program _ _ _ _ s2 nil _ s1 t MDL1 mempcpy_program_welltyped).
    intro MDL2.
    assert (S2M: s2 V_MEM64 = m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX] [Ⓠs0 R_RSP ⊖ 16 := 0x1658de]) by (unfold s2; reg; sreflexivity).
    assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 16) by (unfold s2; reg; reflexivity).
    eapply (call_leaf_ni mempcpy_program memcpy_amd64 _ _ (memcpy_invs s2 (s2 V_MEM64) d s n) memcpy_exit).
    + apply prog_subset_updateall2.
    + intros a st t' EXIT NOCODE. unfold memcpy_invs.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s'] START.
      apply memcpy_correct; [apply prog_subset_refl | exact START | exact MDL2 | reflexivity
        | unfold s2; reg; exact RDI | unfold s2; reg; exact RSI | unfold s2; reg; exact RDX | unfold s2; reg; exact DF |].
      rewrite S2R. split. exact NOV. split. apply nov32_16, NDS. split. apply nov32_16, NSS. exact NB.
    + intros a st t' NCD. unfold mempcpy_invs, mempcpy_exit.
      repeat first
      [ split | reflexivity | (exfalso; apply NCD; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|i] st] t'; reflexivity.
    + intros [[a|i] st] t'; reflexivity.
    + intros a st t' X. unfold memcpy_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (memcpy_exit _) eqn:EX; [|destruct PRE].
      unfold memcpy_exit in EX. addr_cases EX.
      all: simpl in PRE.
      all: apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 mempcpy_program_welltyped); intro MDL3.
      all: destruct PRE as (RAX & CPY & FR & RSP' & CS').
      all: rewrite S2R in FR, RSP'.
      all: assert (SLOT: forall k, (k = 8 \/ k = 16) -> s' V_MEM64 Ⓠ[s0 R_RSP ⊖ k] = s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ k])
        by (intros k K; apply getmem_frame_mem; intros a A; rewrite <- !getmem_1 with (e:=LittleE); apply FR;
            [ intro H; apply NDS; exists (msub 64 a d), (32 - k + msub 64 a (s0 R_RSP ⊖ k)); split; [exact H|]; split; [lia|]
            | ]; clear - A K RB; unfold msub in *; change (2^64) with 18446744073709551616 in *; destruct K; subst k; lia).
      all: assert (RA: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = 0x1658de)
        by (rewrite SLOT by auto; rewrite S2M, getmem_setmem by discriminate; reflexivity).
      all: assert (RX: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBX)
        by (rewrite SLOT by auto; rewrite S2M, getmem_noverlap, getmem_setmem by
              (first [discriminate | (intros [i [j [I [J E]]]]; clear - I J E RB; unfold msub in *; change (2^64) with 18446744073709551616 in *; lia)]);
            apply N.mod_small, RBXB).
      all: destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5); unfold s2 in D0, D1, D2, D3, D4, D5;
           rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
      all: x64_step; rewrite RA; repeat x64_step.
      all: split; [rewrite RBX; reflexivity|].
      all: split; [ intros i I; rewrite (CPY i I), S2M, !getmem_noverlap by (apply (area32 s n); auto); reflexivity |].
      all: split; [ intros b Bd Bs; rewrite (FR b Bd) by (clear - Bs; unfold msub in *; change (2^64) with 18446744073709551616 in *; lia);
                    rewrite S2M, !getmem_noverlap by (apply far32; auto); reflexivity |].
      all: split; [apply N.mod_small, RB|].
      all: unfold callee_saved_eq; reg; rewrite RX, D1, D2, D3, D4, D5; repeat split; assumption.
Qed.
