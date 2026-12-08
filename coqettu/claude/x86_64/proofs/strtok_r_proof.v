(* strtok_r -- split a string into tokens, reentrant (musl x86_64, C),
   composed with strspn and strcspn (and through it strchrnul, strlen, memset)

   SEMANTICS
   ---------
   musl src/string/strtok_r.c:

       char *strtok_r(char *restrict s, const char *restrict sep, char **restrict p)
       {
           if (!s && !(s = *p)) return NULL;
           s += strspn(s, sep);
           if ( ! *s) return *p = 0;
           *p = s + strcspn(s, sep);
           if ( **p) *( *p)++ = 0;
           else *p = 0;
           return s;
       }

   The code is strtok's (proofs/strtok_proof.v) with the static pointer
   replaced by *p (p kept in R12, which is pushed with RBP and RBX).
   strspn's and strcspn's contracts (strspn_proof.v, strcspn_proof.v) are
   used through call_leaf_ni.

   SPECIFICATION (man 3 strtok_r, Linux man-pages 6.9.1)
   -----------------------------------------------------
     char *strtok_r(char *_Nullable restrict str, const char *restrict delim,
                    char **restrict saveptr);

     The strtok_r() function is a reentrant version of strtok().  The
     saveptr argument is a pointer to a char * variable that is used
     internally by strtok_r() in order to maintain context between
     successive calls that parse the same string.
     On the first call to strtok_r(), str should point to the string to be
     parsed, and the value of *saveptr is ignored (but see VERSIONS).  In
     subsequent calls, str should be NULL, and saveptr (and the buffer that
     it points to) should be unchanged since the previous call.
     [strtok:] The start of the next token is determined by searching for
     the next nondelimiter byte in str.  If such a byte is found, it is
     taken as the start of the next token.  If no such byte is found, then
     there are no more tokens, and strtok() returns NULL. [...] The end of
     each token is found by searching until either the next delimiter byte
     is encountered or until the terminating null byte is encountered.  If
     a delimiter byte is found, it is overwritten with a null byte to
     terminate the current token, and strtok() saves a pointer to the
     following byte.
     RETURN VALUE: a pointer to the next token, or NULL if there are no
     more tokens.
     VERSIONS (glibc): on some implementations, *saveptr is required to be
     NULL on the first call to strtok_r() that is being used to parse str.
     (musl ignores *saveptr when str is not NULL, as proved here.)

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            strtok_r at 0x65c96, strspn at 0x24500, strcspn at 0x24240 (Ghidra
            image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq with Claude's private overlay
            tools/lifter/pcode2coq_private.py (no overlay-specific
            instructions occur in strtok_r); see programs/strtok_r_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = x, RSI = c (sep), RDX = p (saveptr); RSP = rsp; DF = 0;
            m = memory.  Let s = x if x <> 0 and otherwise s = m[p] (8 bytes).
            Precondition (strtok_r_ok): *p's 8 bytes lie outside the 128 bytes
            below rsp and, if s <> 0, s and c are strings lying, through their
            terminators, outside the 128 bytes below rsp.
   Output:  At the RET (0x165cdd), up to the 128 bytes below rsp:
            s = 0: RAX = 0, memory unchanged.  s <> 0: there is k with
            s[0..k-1] in c and s[k] not in c (t = s + k), and
              t[0] = 0: RAX = 0 and *p becomes 0;
              t[0] <> 0: RAX = t and there is j with t[0..j-1] nonzero and not
              in c, and either t[j] = 0 and *p becomes 0, or t[j] is in c,
              t[j] becomes 0 and *p becomes t + j + 1.
            RSP = rsp; RBX, RBP, R12-R15 are unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.strtok_r_amd64 CoqEtTu.programs.strspn_amd64 CoqEtTu.programs.strcspn_amd64
               CoqEtTu.programs.strchrnul_amd64 CoqEtTu.programs.strlen_amd64 CoqEtTu.programs.memset_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strchrnul_proof CoqEtTu.proofs.memset_proof
               CoqEtTu.proofs.strcspn_proof CoqEtTu.proofs.strpbrk_proof CoqEtTu.proofs.strsep_proof
               CoqEtTu.proofs.strspn_proof CoqEtTu.proofs.strtok_proof.
Open Scope N.

Definition strtok_r_program : program := updateall2 strtok_r_amd64 (updateall2 strspn_amd64 strcspn_program).

Lemma strtok_r_program_welltyped: welltyped_prog x64typctx strtok_r_program.
Proof.
  intros s a. unfold strtok_r_program, updateall2 at 1, updateall.
  destruct (updateall2 strspn_amd64 strcspn_program s a) as [[sz q]|] eqn:SC; [|apply strtok_r_amd64.welltyped].
  unfold updateall2, updateall in SC.
  destruct (strcspn_program s a) as [[sz' q']|] eqn:SC2.
    pose proof (strcspn_program_welltyped s a) as WT. rewrite SC2 in WT. injection SC as <- <-. exact WT.
    pose proof (strspn_amd64.welltyped s a) as WT. rewrite SC in WT. exact WT.
Qed.

Definition strtok_r_s (m x p:N) := if x =? 0 then m Ⓠ[p] else x.

Definition strtok_r_ok (m x c p rsp:N) :=
  ~ overlap 64 p 8 (rsp ⊖ 128) 128 /\ (strtok_r_s m x p <> 0 -> str2_ok 128 m (strtok_r_s m x p) c rsp).

Definition strtok_r_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x165cdd => true
  | _ => false end | _ => false end.

Definition strtok_r_post (s0:store) (m s c p:N) (st:store) :=
  ((s = 0 /\ st R_RAX = 0 /\ stack_frame m (st V_MEM64) (s0 R_RSP) 128) \/
   (s <> 0 /\ exists k, span m s c k /\ ~ inset m c (m Ⓑ[s ⊕ k]) /\
     ((m Ⓑ[s ⊕ k] = 0 /\ st R_RAX = 0 /\ stack_frame (m [Ⓠp := 0]) (st V_MEM64) (s0 R_RSP) 128) \/
      (m Ⓑ[s ⊕ k] <> 0 /\ st R_RAX = s ⊕ k /\ exists j, seg m (s ⊕ k) c j /\
        ((m Ⓑ[s ⊕ k ⊕ j] = 0 /\ stack_frame (m [Ⓠp := 0]) (st V_MEM64) (s0 R_RSP) 128) \/
         (inset m c (m Ⓑ[s ⊕ k ⊕ j]) /\
          stack_frame (m [Ⓑs ⊕ k ⊕ j := 0] [Ⓠp := s ⊕ k ⊕ j ⊕ 1]) (st V_MEM64) (s0 R_RSP) 128)))))) /\
  st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

Definition strtok_r_invs (s0:store) (m x c p:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x165c96 => Some (st V_MEM64 = m /\ st R_RDI = x /\ st R_RSI = c /\ st R_RDX = p /\ st R_RSP = s0 R_RSP /\
                      st R_DF = 0 /\ callee_saved_eq s0 st)
  | 0x165cab => Some (st V_MEM64 = m [Ⓠs0 R_RSP ⊖ 8 := s0 R_R12] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBP]
                                     [Ⓠs0 R_RSP ⊖ 24 := s0 R_RBX] /\
                      st R_RDI = strtok_r_s m x p /\ st R_RSI = c /\ strtok_r_s m x p <> 0 /\
                      st R_RBX = strtok_r_s m x p /\ st R_RBP = c /\ st R_R12 = p /\
                      st R_RSP = s0 R_RSP ⊖ 24 /\ st R_DF = 0 /\
                      st R_R13 = s0 R_R13 /\ st R_R14 = s0 R_R14 /\ st R_R15 = s0 R_R15)
  | 0x165cbe => Some (exists k, span m (strtok_r_s m x p) c k /\ ~ inset m c (m Ⓑ[strtok_r_s m x p ⊕ k]) /\
                      strtok_r_s m x p <> 0 /\ m Ⓑ[strtok_r_s m x p ⊕ k] <> 0 /\
                      stack_frame m (st V_MEM64) (s0 R_RSP) 128 /\
                      st V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_R12 /\ st V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = s0 R_RBP /\
                      st V_MEM64 Ⓠ[s0 R_RSP ⊖ 24] = s0 R_RBX /\
                      st R_RDI = strtok_r_s m x p ⊕ k /\ st R_RSI = c /\ st R_RBX = strtok_r_s m x p ⊕ k /\
                      st R_R12 = p /\ st R_RSP = s0 R_RSP ⊖ 24 /\ st R_DF = 0 /\
                      st R_R13 = s0 R_R13 /\ st R_R14 = s0 R_R14 /\ st R_R15 = s0 R_R15)
  | 0x165cdd => Some (strtok_r_post s0 m (strtok_r_s m x p) c p st)
  | _ => None
  end | _ => None end.

(* ---- facts about the three pushes (R12, RBP, RBX) and the return address ---- *)

Lemma push4_byte: forall (m:memory) a L rsp v1 v2 v3 v4 i,
  ~ overlap 64 a (L + 1) (rsp ⊖ 128) 128 -> i <= L ->
  (m [Ⓠrsp ⊖ 8 := v1] [Ⓠrsp ⊖ 16 := v2] [Ⓠrsp ⊖ 24 := v3] [Ⓠrsp ⊖ 32 := v4]) Ⓑ[a ⊕ i] = m Ⓑ[a ⊕ i].
Proof.
  intros m a L rsp v1 v2 v3 v4 i NOV I. rewrite !getmem_noverlap. reflexivity.
  - intros [p [q [P [Q E]]]]. apply NOV. exists i, (120 + q). split. lia. split. lia. mlia.
  - intros [p [q [P [Q E]]]]. apply NOV. exists i, (112 + q). split. lia. split. lia. mlia.
  - intros [p [q [P [Q E]]]]. apply NOV. exists i, (104 + q). split. lia. split. lia. mlia.
  - intros [p [q [P [Q E]]]]. apply NOV. exists i, (96 + q). split. lia. split. lia. mlia.
Qed.

Lemma push3_q: forall (m:memory) p rsp v1 v2 v3,
  ~ overlap 64 p 8 (rsp ⊖ 128) 128 ->
  (m [Ⓠrsp ⊖ 8 := v1] [Ⓠrsp ⊖ 16 := v2] [Ⓠrsp ⊖ 24 := v3]) Ⓠ[p] = m Ⓠ[p].
Proof.
  intros m p rsp v1 v2 v3 NOV. rewrite !getmem_noverlap. reflexivity.
  - intros [i [q [P [Q E]]]]. apply NOV. exists i, (120 + q). split. lia. split. lia. mlia.
  - intros [i [q [P [Q E]]]]. apply NOV. exists i, (112 + q). split. lia. split. lia. mlia.
  - intros [i [q [P [Q E]]]]. apply NOV. exists i, (104 + q). split. lia. split. lia. mlia.
Qed.

Lemma frame128_3p: forall (m:memory) rsp v1 v2 v3,
  stack_frame m (m [Ⓠrsp ⊖ 8 := v1] [Ⓠrsp ⊖ 16 := v2] [Ⓠrsp ⊖ 24 := v3]) rsp 128.
Proof.
  intros. apply stack_frame_store. lia. reflexivity. apply stack_frame_store. lia. reflexivity.
  apply stack_frame_store. lia. reflexivity. apply stack_frame_refl.
Qed.

Lemma frame128_4: forall (m:memory) rsp v1 v2 v3 v4,
  stack_frame m (m [Ⓠrsp ⊖ 8 := v1] [Ⓠrsp ⊖ 16 := v2] [Ⓠrsp ⊖ 24 := v3] [Ⓠrsp ⊖ 32 := v4]) rsp 128.
Proof.
  intros. apply stack_frame_store. lia. reflexivity. apply stack_frame_store. lia. reflexivity.
  apply stack_frame_store. lia. reflexivity. apply stack_frame_store. lia. reflexivity. apply stack_frame_refl.
Qed.

Lemma slot128r: forall (M M':memory) rsp F v k, stack_frame M M' (rsp ⊖ 32) F -> F <= 96 ->
  (k = 8 \/ k = 16 \/ k = 24) -> M Ⓠ[rsp ⊖ k] = v -> M' Ⓠ[rsp ⊖ k] = v.
Proof.
  intros M M' rsp F v k SF FB K V. rewrite <- V. apply getmem_frame_mem. intros a A.
  rewrite <- !getmem_1 with (e:=LittleE). apply SF. destruct K as [K|[K|K]]; subst k; mlia.
Qed.

Ltac reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].
Ltac sexact := match goal with H: ?T |- ?G => constr_eq T G; exact H end.

Theorem strtok_r_correct:
  forall prog s0 t st' x' m x c p
         (STRTOK_R: prog_subset strtok_r_amd64 prog) (STRSPN: prog_subset strspn_amd64 prog)
         (STRCSPN: prog_subset strcspn_amd64 prog) (STRCHRNUL: prog_subset strchrnul_amd64 prog)
         (STRLEN: prog_subset strlen_amd64 prog) (MEMSET: prog_subset memset_amd64 prog)
         (ENTRY: startof t (x',st') = (Addr 0x165c96, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (S: s0 R_RDI = x) (C: s0 R_RSI = c) (P: s0 R_RDX = p) (DF: s0 R_DF = 0)
         (OK: strtok_r_ok m x c p (s0 R_RSP)),
  satisfies_all prog (strtok_r_invs s0 m x c p) strtok_r_exit ((x',st')::t).
Proof.
  intros prog s0 t st' x' m x c p STRTOK_R STRSPN STRCSPN STRCHRNUL STRLEN MEMSET ENTRY MDL MEM S C P DF OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (RBXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  assert (RBPB: s0 R_RBP < 2^64) by (apply (MDL R_RBP 64); reflexivity).
  assert (R12B: s0 R_R12 < 2^64) by (apply (MDL R_R12 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=strtok_r_program).
    unfold strtok_r_program, strcspn_program, strchrnul_program. repeat apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold strtok_r_invs.
    unfold strtok_r_program, strcspn_program, strchrnul_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m x c p MDL MEM S C P DF OK RB RBXB RBPB R12B START.
  rename t1 into t. rename s1 into st'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply strtok_r_program_welltyped. intro MDL1.
  clear - PRE MDL1 OK RB RBXB RBPB R12B. rename t1 into t.
  destruct OK as [OVp OKs].
  destruct_inv 64 PRE.
  - (* entry *)
    destruct PRE as (MEM & RDI & RSI & RDX & RSP & DF & CS).
    pose proof CS as (B0 & B1 & B2 & B3 & B4 & B5).
    assert (PQ: (m [Ⓠs0 R_RSP ⊖ 8 := s0 R_R12] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBP] [Ⓠs0 R_RSP ⊖ 24 := s0 R_RBX]) Ⓠ[p] = m Ⓠ[p])
      by (apply push3_q; exact OVp).
    repeat x64_step.
    all: rewrite ?PQ in *.
    all: change (2^7) with 128.
    + apply N.eqb_eq in BC. apply N.eqb_eq in BC0.
      split. left. split. unfold strtok_r_s. rewrite BC. exact BC0. split. reflexivity. apply frame128_3p.
      split. apply N.mod_small, RB.
      unfold callee_saved_eq. reg. repeat split; first [apply N.mod_small; sexact | sexact].
    + apply N.eqb_neq in BC0. assert (SE: m Ⓠ[p] = strtok_r_s m x p) by (unfold strtok_r_s; rewrite BC; reflexivity).
      split. reflexivity. split. exact SE. split. reflexivity. split. rewrite <- SE. exact BC0. split. exact SE.
      repeat split; first [reflexivity | sexact].
    + assert (SE: x = strtok_r_s m x p) by (unfold strtok_r_s; rewrite BC; reflexivity). apply N.eqb_neq in BC.
      split. reflexivity. split. exact SE. split. reflexivity. split. rewrite <- SE. exact BC. split. exact SE.
      repeat split; first [reflexivity | sexact].
  - (* call strspn(s, c) *)
    destruct PRE as (MEM & RDI & RSI & SNZ & RBX & RBP & R12 & RSP & DF & B3 & B4 & B5).
    set (s := strtok_r_s m x p) in *.
    destruct (OKs SNZ) as (Ls & Lc & NS & ZS & NC & ZC & OVs & OVc).
    assert (SB: s < 2^64) by (rewrite <- RDI; apply (MDL1 R_RDI 64); reflexivity).
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps strtok_r_program _ _ _ _ s2 nil _ s1 t MDL1 strtok_r_program_welltyped).
    intro MDL2.
    assert (S2M: s2 V_MEM64 = m [Ⓠs0 R_RSP ⊖ 8 := s0 R_R12] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBP]
                                [Ⓠs0 R_RSP ⊖ 24 := s0 R_RBX] [Ⓠs0 R_RSP ⊖ 32 := 0x165cb0]) by (unfold s2; reg; sreflexivity).
    assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 32) by (unfold s2; reg; reflexivity).
    assert (AS: forall i, i <= Ls -> s2 V_MEM64 Ⓑ[s ⊕ i] = m Ⓑ[s ⊕ i])
      by (intros i I; rewrite S2M; exact (push4_byte _ _ _ _ _ _ _ _ _ OVs I)).
    assert (AC: forall i, i <= Lc -> s2 V_MEM64 Ⓑ[c ⊕ i] = m Ⓑ[c ⊕ i])
      by (intros i I; rewrite S2M; exact (push4_byte _ _ _ _ _ _ _ _ _ OVc I)).
    eapply (call_leaf_ni strtok_r_program strspn_amd64 _ _ (strspn_invs s2 (s2 V_MEM64) s c) strspn_exit).
    + eapply prog_subset_trans. apply strspn_in_strtok. apply prog_subset_updateall2.
    + intros a st t' EXIT NOCODE. unfold strspn_invs.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s''] START.
      apply strspn_correct; [apply prog_subset_refl | exact START | exact MDL2 | reflexivity
                            | unfold s2; reg; exact RDI | unfold s2; reg; exact RSI |].
      exists Ls, Lc. split. intros i I. rewrite AS by lia. apply NS, I.
      split. rewrite AS by lia. exact ZS.
      split. intros i I. rewrite AC by lia. apply NC, I.
      split. rewrite AC by lia. exact ZC.
      rewrite S2R. split; apply nov128_40; assumption.
    + intros a st t' NCD. unfold strtok_r_invs, strtok_r_exit.
      unfold strspn_amd64, strcspn_program, strchrnul_program, updateall2, updateall in NCD.
      repeat first
      [ split | reflexivity | (exfalso; apply NCD; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|i] st] t'; reflexivity.
    + intros [[a|i] st] t'; reflexivity.
    + intros a st t' X. unfold strspn_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (strspn_exit _) eqn:EX; [|destruct PRE].
      unfold strspn_exit in EX. addr_cases EX.
      all: simpl in PRE.
      all: apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 strtok_r_program_welltyped).
      all: intro MDL3.
      all: destruct PRE as [[k [RAX [SP NI]]] [SF [RSP' [CS' DF']]]].
      all: rewrite S2R in SF, RSP'.
      all: assert (KL: k <= Ls) by (apply (span_len (s2 V_MEM64) s c k Ls); [rewrite AS by lia; exact ZS | exact SP]).
      all: assert (SPm: span m s c k) by (apply (span_agree (s2 V_MEM64) m s c k Lc); [intros i I; apply AS; lia | exact AC | exact ZC | exact SP]).
      all: rewrite (AS k KL), (inset_agree _ m c Lc _ AC ZC) in NI.
      all: assert (F2: stack_frame m (s2 V_MEM64) (s0 R_RSP) 128) by (rewrite S2M; apply frame128_4).
      all: assert (F3: stack_frame m (s' V_MEM64) (s0 R_RSP) 128) by exact (frame128_40 _ _ _ _ RB F2 SF).
      all: assert (BK: s' V_MEM64 Ⓑ[s + k] = m Ⓑ[s ⊕ k])
             by (rewrite <- getmem_mod_l; apply (fr128_byte _ _ _ _ (Ls + 1) _ F3 OVs); clear - KL; lia).
      all: assert (RA: s2 V_MEM64 Ⓠ[s0 R_RSP ⊖ 32] = 0x165cb0) by (rewrite S2M, getmem_setmem by discriminate; reflexivity).
      all: assert (RA': s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 32] = 0x165cb0)
             by (rewrite <- RA; apply getmem_frame_mem; intros a A; rewrite <- !getmem_1 with (e:=LittleE); apply SF; mlia).
      all: assert (Q24: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 24] = s0 R_RBX)
             by (apply (slot128r (s2 V_MEM64) _ (s0 R_RSP) 40 _ 24 SF); [lia | right; right; reflexivity |];
                 rewrite S2M; rewrite !getmem_noverlap by (intros [i [j [I [J E]]]]; mlia);
                 rewrite getmem_setmem by discriminate; apply N.mod_small, RBXB).
      all: assert (Q16: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = s0 R_RBP)
             by (apply (slot128r (s2 V_MEM64) _ (s0 R_RSP) 40 _ 16 SF); [lia | right; left; reflexivity |];
                 rewrite S2M; rewrite !getmem_noverlap by (intros [i [j [I [J E]]]]; mlia);
                 rewrite getmem_setmem by discriminate; apply N.mod_small, RBPB).
      all: assert (Q8: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_R12)
             by (apply (slot128r (s2 V_MEM64) _ (s0 R_RSP) 40 _ 8 SF); [lia | left; reflexivity |];
                 rewrite S2M; rewrite !getmem_noverlap by (intros [i [j [I [J E]]]]; mlia);
                 rewrite getmem_setmem by discriminate; apply N.mod_small, R12B).
      all: destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
      all: unfold s2 in D0, D1, D2, D3, D4, D5, DF'.
      all: rewrite !update_frame in D0, D1, D2, D3, D4, D5, DF' by discriminate.
      all: rewrite R12 in D2.
      all: x64_step; rewrite RA'; repeat x64_step.
      all: rewrite RBX in BC; rewrite BK in BC.
      all: change (2^7) with 128.
      all: rewrite ?D2.
      all: lazymatch goal with
      | |- _ /\ _ /\ callee_saved_eq _ _ =>
          apply N.eqb_eq in BC;
          split; [ right; split; [exact SNZ|]; exists k; split; [exact SPm|]; split; [exact NI|]; left; split; [exact BC|];
                   split; [reflexivity | apply stack_frame_same_store, F3] |];
          split; [apply N.mod_small, RB|];
          unfold callee_saved_eq; reg;
          rewrite !getmem_noverlap by (apply nov_slot_q; [exact OVp | lia]);
          rewrite Q24, Q16, Q8, D3, D4, D5; repeat split; sexact
      | |- exists _, _ =>
          apply N.eqb_neq in BC;
          exists k; split; [exact SPm|]; split; [exact NI|]; split; [exact SNZ|]; split; [exact BC|];
          split; [exact F3|]; split; [exact Q8|]; split; [exact Q16|]; split; [exact Q24|];
          split; [rewrite ?RBX; reflexivity|]; split; [first [exact RBP | rewrite D1; exact RBP]|];
          split; [rewrite ?RBX; reflexivity|];
          split; [first [exact D2 | reflexivity]|]; split; [reflexivity|]; split; [rewrite DF'; exact DF|];
          rewrite D3, D4, D5; repeat split; sexact
      end.
  - (* call strcspn(t, c) *)
    destruct PRE as (k & SP & NI & SNZ & TNZ & FR & Q8 & Q16 & Q24 & RDI & RSI & RBX & R12 & RSP & DF & B3 & B4 & B5).
    set (s := strtok_r_s m x p) in *.
    destruct (OKs SNZ) as (Ls & Lc & NS & ZS & NC & ZC & OVs & OVc).
    assert (KL: k <= Ls) by exact (span_len m s c k Ls ZS SP).
    set (u := s ⊕ k) in *.
    assert (UB: u < 2^64) by (apply N.mod_lt; discriminate).
    assert (UT: forall i, u ⊕ i = s ⊕ (k + i)) by (intro i; unfold u; rewrite N.add_mod_idemp_l, N.add_assoc by discriminate; reflexivity).
    pose proof (nov_tail s Ls k _ _ OVs KL) as OVu. fold u in OVu.
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps strtok_r_program _ _ _ _ s2 nil _ s1 t MDL1 strtok_r_program_welltyped).
    intro MDL2.
    assert (S2M: s2 V_MEM64 = s1 V_MEM64 [Ⓠs0 R_RSP ⊖ 32 := 0x165cc3]) by (unfold s2; reg; sreflexivity).
    assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 32) by (unfold s2; reg; reflexivity).
    assert (F2: stack_frame m (s2 V_MEM64) (s0 R_RSP) 128)
      by (rewrite S2M; apply stack_frame_store; [lia | reflexivity | exact FR]).
    assert (AS: forall i, i <= Ls - k -> s2 V_MEM64 Ⓑ[u ⊕ i] = m Ⓑ[u ⊕ i])
      by (intros i I; apply (fr128_byte _ _ _ _ (Ls - k + 1) _ F2 OVu); lia).
    assert (AC: forall i, i <= Lc -> s2 V_MEM64 Ⓑ[c ⊕ i] = m Ⓑ[c ⊕ i])
      by (intros i I; apply (fr128_byte _ _ _ _ (Lc + 1) _ F2 OVc); lia).
    assert (ZU: m Ⓑ[u ⊕ (Ls - k)] = 0) by (rewrite UT; replace (k + (Ls - k)) with Ls by (clear - KL; lia); exact ZS).
    eapply (call_leaf_ni strtok_r_program strcspn_program _ _ (strcspn_invs s2 (s2 V_MEM64) u c) strcspn_exit).
    + eapply prog_subset_trans; apply prog_subset_updateall2.
    + intros a st t' EXIT NOCODE. unfold strcspn_invs.
      unfold strcspn_program, strchrnul_program, updateall2, updateall in NOCODE.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s''] START.
      apply strcspn_correct_self; [exact START | exact MDL2 | reflexivity
                                  | unfold s2; reg; exact RDI | unfold s2; reg; exact RSI
                                  | unfold s2; reg; exact DF |].
      exists (Ls - k), Lc. split. intros i I. rewrite AS, UT by lia. apply NS. lia.
      split. rewrite AS by lia. exact ZU.
      split. intros i I. rewrite AC by lia. apply NC, I.
      split. rewrite AC by lia. exact ZC.
      rewrite S2R. split; apply nov128_96; assumption.
    + intros a st t' NCD. unfold strtok_r_invs, strtok_r_exit.
      unfold strcspn_program, strchrnul_program, updateall2, updateall in NCD.
      repeat first
      [ split | reflexivity | (exfalso; apply NCD; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|i] st] t'; reflexivity.
    + intros [[a|i] st] t'; reflexivity.
    + intros a st t' X. unfold strcspn_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UTR PRE.
      unfold get_postcondition in PRE.
      destruct (strcspn_exit _) eqn:EX; [|destruct PRE].
      unfold strcspn_exit in EX. addr_cases EX.
      simpl in PRE.
      apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 strtok_r_program_welltyped).
      intro MDL3.
      destruct PRE as [[j [RAX [SG END]]] [SF [RSP' CS']]].
      rewrite S2R in SF, RSP'.
      assert (JL: j <= Ls - k) by exact (seg_len _ m u c j (Ls - k) AS ZU SG).
      assert (SGm: seg m u c j) by (apply (seg_agree (s2 V_MEM64) m u c j Lc); [intros i I; apply AS; lia | exact AC | exact ZC | exact SG]).
      rewrite (AS j JL), (inset_agree _ m c Lc _ AC ZC) in END.
      assert (F3: stack_frame m (s' V_MEM64) (s0 R_RSP) 128) by exact (frame128 _ _ _ _ RB F2 SF).
      assert (BJ: s' V_MEM64 Ⓑ[j + s1 R_RBX] = m Ⓑ[u ⊕ j])
        by (rewrite RBX, (N.add_comm j u), <- getmem_mod_l; apply (fr128_byte _ _ _ _ (Ls - k + 1) _ F3 OVu); clear - JL; lia).
      assert (RA: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 32] = 0x165cc3)
        by (rewrite (frame_q' _ _ _ _ SF) by (intros a A; mlia); rewrite S2M, getmem_setmem by discriminate; reflexivity).
      assert (Q24': s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 24] = s0 R_RBX)
        by (apply (slot128r (s2 V_MEM64) _ (s0 R_RSP) 96 _ 24 SF); [lia | right; right; reflexivity |];
            rewrite S2M, getmem_noverlap by (intros [i [j' [I [J E]]]]; mlia); exact Q24).
      assert (Q16': s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = s0 R_RBP)
        by (apply (slot128r (s2 V_MEM64) _ (s0 R_RSP) 96 _ 16 SF); [lia | right; left; reflexivity |];
            rewrite S2M, getmem_noverlap by (intros [i [j' [I [J E]]]]; mlia); exact Q16).
      assert (Q8': s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_R12)
        by (apply (slot128r (s2 V_MEM64) _ (s0 R_RSP) 96 _ 8 SF); [lia | left; reflexivity |];
            rewrite S2M, getmem_noverlap by (intros [i [j' [I [J E]]]]; mlia); exact Q8).
      assert (NB: forall q, 8 <= q <= 128 -> ~ overlap 64 (s0 R_RSP ⊖ q) 8 (u ⊕ j) 1)
        by (intros q Q; exact (nov_slot_b u (Ls - k) _ q j OVu JL Q)).
      assert (NP: forall q, 8 <= q <= 128 -> ~ overlap 64 (s0 R_RSP ⊖ q) 8 p 8)
        by (intros q Q; exact (nov_slot_q p _ q OVp Q)).
      destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
      unfold s2 in D0, D1, D2, D3, D4, D5.
      rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
      rewrite R12 in D2.
      x64_step; rewrite RA; repeat x64_step.
      all: rewrite BJ in BC.
      all: rewrite RBX in *.
      all: rewrite ?D2.
      all: change (2^7) with 128.
      * apply N.eqb_eq in BC.
        split. right. split. exact SNZ. exists k. split. exact SP. split. exact NI. right. split. exact TNZ. split. reflexivity.
          exists j. split. exact SGm. left. split. exact BC. apply stack_frame_same_store, F3.
        split. apply N.mod_small, RB.
        unfold callee_saved_eq. reg. rewrite !getmem_noverlap by (apply NP; lia).
        rewrite Q24', Q16', Q8', D3, D4, D5. repeat split; sexact.
      * apply N.eqb_neq in BC. destruct END as [Z|IN]. contradiction.
        assert (EQM: forall M:memory, M [Ⓑj + u := 0] [Ⓠp := 1 + j + u] = M [Ⓑu ⊕ j := 0] [Ⓠp := u ⊕ j ⊕ 1]).
        { intro M. rewrite <- (setmem_mod_l _ _ 1 M (j + u)), (N.add_comm j u).
          rewrite <- (setmem_mod_r _ _ 8 _ _ (1 + j + u)), <- (setmem_mod_r _ _ 8 _ _ (u ⊕ j ⊕ 1)).
          f_equal. change (8*8) with 64. clear. mlia. }
        rewrite EQM.
        split. right. split. exact SNZ. exists k. split. exact SP. split. exact NI. right. split. exact TNZ. split. reflexivity.
          exists j. split. exact SGm. right. split. exact IN. apply stack_frame_same_store, stack_frame_same_store, F3.
        split. apply N.mod_small, RB.
        unfold callee_saved_eq. reg. rewrite !getmem_noverlap by first [apply NP; lia | apply NB; lia].
        rewrite Q24', Q16', Q8', D3, D4, D5. repeat split; sexact.
Qed.

Print Assumptions strtok_r_correct.
