(* strlcpy -- size-bounded string copy (musl x86_64, C), composed with the
   hand-written assembly strlen

   SEMANTICS
   ---------
   musl src/string/strlcpy.c:

       size_t strlcpy(char *d, const char *s, size_t n)
       {
           char *d0 = d;
           size_t *wd;
           if (!n--) goto finish;
           if (((uintptr_t)s & ALIGN) == ((uintptr_t)d & ALIGN)) {
               for (; ((uintptr_t)s & ALIGN) && n && ( *d=*s); n--, s++, d++);
               if (n && *s) {
                   wd=(void * )d; ws=(const void * )s;
                   for (; n>=sizeof(size_t) && !HASZERO( *ws);
                          n-=sizeof(size_t), ws++, wd++) *wd = *ws;
                   d=(void * )wd; s=(const void * )ws;
               }
           }
           for (; n && ( *d=*s); n--, s++, d++);
           *d = 0;
       finish:
           return d-d0 + strlen(s);
       }

   The binary saves RBX (it holds n, then the HASZERO constant, then d-d0
   across the call) and CALLs strlen (0x1348c0, proved in strlen_proof.v),
   whose contract is used through call_leaf_ni.  The copy is tracked by
   `upto` from stpncpy_proof.v (bytes d[0..k) copied; nothing outside
   d[0..n) changed, relative to the memory after PUSH RBX).

   SPECIFICATION (man 3 strlcpy, Linux man-pages 6.9.1)
   ---------------------------------------------------
     strlcpy() copies the string pointed to by src into a string in the
     buffer pointed to by dst. The programmer is responsible for allocating
     a buffer large enough, that is, strlen(src) + 1. [...] If the
     destination buffer, limited by its size, isn't large enough to hold the
     copy, the resulting string is truncated (but it is guaranteed to be
     null-terminated).
     RETURN VALUE: strlen(src).
   (with the BSD convention that nothing is written when size = 0.)

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            strlcpy at 0x24340, strlen at 0x348c0 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/strlcpy_amd64.v, strlen_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = dst, RSI = src, RDX = n; RSP = rsp; m = memory; DF clear.
            src is a string of length L (src[0..L) nonzero, src[L] = 0).
            Precondition (strlcpy_ok): stpncpy_ok (n < 2^63; the n bytes at
            dst, the n bytes at src and the 16 bytes below rsp pairwise
            disjoint), and the string src[0..L] is disjoint from dst[0..n)
            and from the 16 bytes below rsp.
   Output:  At the RET (0x124450): RAX = L.  If n <> 0, with K = min(L, n-1):
            dst[i] = src[i] for i < K and dst[K] = 0.  Every byte outside
            dst[0..n) and the 16 bytes below rsp is unchanged.  RSP = rsp;
            RBX, RBP, R12-R15 are unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.strlcpy_amd64 CoqEtTu.programs.strlen_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_haszero
               CoqEtTu.lib.x64_memcpy_sets CoqEtTu.lib.x64_compose.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.stpncpy_proof.
Open Scope N.

Definition strlcpy_program : program := updateall2 strlcpy_amd64 strlen_amd64.

Lemma strlcpy_program_welltyped: welltyped_prog x64typctx strlcpy_program.
Proof.
  intros s a. unfold strlcpy_program, updateall2, updateall.
  destruct (strlen_amd64 s a) as [[sz q]|] eqn:SC.
    pose proof (strlen_welltyped s a) as WT. rewrite SC in WT. exact WT.
    apply strlcpy_amd64.welltyped.
Qed.

Definition strlcpy_ok (d src n L rsp:N) :=
  stpncpy_ok d src n rsp /\ ~ overlap 64 d n src (L + 1) /\ ~ overlap 64 src (L + 1) (rsp ⊖ 16) 16.

Definition strlcpy_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x124450 => true
  | _ => false end | _ => false end.

Definition strlcpy_post (s0:store) (m d src n L:N) (s:store) :=
  s R_RAX = L /\
  (n <> 0 -> (forall i, i < N.min L (n - 1) -> s V_MEM64 Ⓑ[d ⊕ i] = m Ⓑ[src ⊕ i]) /\
             s V_MEM64 Ⓑ[d ⊕ N.min L (n - 1)] = 0) /\
  (forall b, ~ (msub 64 b d < n) -> 16 <= msub 64 b (s0 R_RSP ⊖ 16) -> s V_MEM64 Ⓑ[b] = m Ⓑ[b]) /\
  s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s.

Definition strlcpy_invs (s0:store) (m d src n L:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x124340 => Some (s V_MEM64 = m /\ s R_RDI = d /\ s R_RSI = src /\ s R_RDX = n /\
                      s R_RSP = s0 R_RSP /\ s R_DF = 0 /\ callee_saved_eq s0 s)
  (* alignment loop *)
  | 0x124394 => Some (exists k, st s0 m d src n k s /\ k < n /\ s R_RAX = n - 1 - k /\
                      s R_RDI = src ⊕ k /\ s R_RDX = d ⊕ k /\ s R_R8 = d)
  (* final byte loop *)
  | 0x124368 => Some (exists k, st s0 m d src n k s /\ k < n /\ s R_RAX = d ⊕ (n - 1) /\
                      s R_RDI = src ⊕ k /\ s R_RDX = d ⊕ k /\ s R_R8 = d)
  (* word loop *)
  | 0x12440b => Some (exists k e, st s0 m d src n k s /\ k <= e /\ e < n /\ n - 1 - e < 8 /\
                      (e - k) mod 8 = 0 /\ s R_RDI = src ⊕ k /\ s R_RDX = d ⊕ k /\
                      s R_R10 = src ⊕ e /\ s R_R11 = src ⊕ (n - 1) /\
                      s R_RBX = 0xfefefefefefefeff /\ s R_R8 = d)
  (* the call strlen(src + k) *)
  | 0x124447 => Some (exists k, st s0 m d src n k s /\ s R_RDI = src ⊕ k /\ s R_RBX = k /\
                      (n = 0 \/ (k < n /\ (k = n - 1 \/ m Ⓑ[src ⊕ k] = 0) /\ s V_MEM64 Ⓑ[d ⊕ k] = 0)))
  | 0x124450 => Some (strlcpy_post s0 m d src n L s)
  | _ => None
  end | _ => None end.

(* ---- facts ---- *)

Ltac sexact := match goal with H: ?T |- ?G => constr_eq T G; exact H end.

(* a source byte read during the copy is the original one *)
Lemma src_byte: forall m M d src n rsp v i, upto (m [Ⓠrsp ⊖ 8 := v]) M d src 0 n ->
  stpncpy_ok d src n rsp -> i < n -> M Ⓑ[src + i] = m Ⓑ[src ⊕ i].
Proof. intros. rewrite <- getmem_mod_l. eapply src_read; eassumption. Qed.

(* a store to d+j does not affect src+k *)
Lemma nov_rd1: forall (M:memory) d src n j k v, nov d src n -> j < n -> k < n ->
  (M [Ⓑd + j := v]) Ⓑ[src + k] = M Ⓑ[src + k].
Proof.
  intros M d src n j k v NOV J K. apply getmem_noverlap. intros [x [y [X [Y E]]]].
  apply (NOV j k J K). assert (x = 0) by lia. assert (y = 0) by lia. subst x y.
  rewrite !N.add_0_r in E. symmetry. exact E.
Qed.

(* storing at d+k (inside the region, past the copied prefix) keeps upto k *)
Lemma upto_store_k: forall m1 M d src k n v, upto m1 M d src k n -> k < n -> n < 2^63 ->
  upto m1 (setmem 64 LittleE 1 M (d + k) v) d src k n.
Proof.
  intros m1 M d src k n v [C F] K NB. split.
  - intros i I. rewrite byte_setmem_cases by (discriminate || reflexivity).
    destruct (N.ltb_spec (msub 64 (d ⊕ i) (d + k)) 1) as [H|H].
    + exfalso. mlia.
    + apply C, I.
  - intros b B. rewrite byte_setmem_cases by (discriminate || reflexivity).
    destruct (N.ltb_spec (msub 64 b (d + k)) 1) as [H|H].
    + exfalso. apply B. mlia.
    + apply F, B.
Qed.

Lemma store_read0: forall (M:memory) a k, (M [Ⓑa + k := 0]) Ⓑ[a ⊕ k] = 0.
Proof. intros. rewrite <- setmem_mod_l, getmem_setmem by discriminate. reflexivity. Qed.

Theorem strlcpy_correct:
  forall prog s t s' x' m d src n L
         (STRLCPY: prog_subset strlcpy_amd64 prog) (STRLEN: prog_subset strlen_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x124340, s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (D: s R_RDI = d) (S: s R_RSI = src) (Nn: s R_RDX = n)
         (DF: s R_DF = 0) (NL: nilfree m src L) (ZL: m Ⓑ[src ⊕ L] = 0)
         (OK: strlcpy_ok d src n L (s R_RSP)),
  satisfies_all prog (strlcpy_invs s m d src n L) strlcpy_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m d src n L STRLCPY STRLEN ENTRY MDL MEM D S Nn DF NL ZL OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (RBXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  assert (DB: d < 2^64) by (rewrite <- D; apply (MDL R_RDI 64); reflexivity).
  assert (SB: src < 2^64) by (rewrite <- S; apply (MDL R_RSI 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=strlcpy_program).
    unfold strlcpy_program. apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold strlcpy_invs.
    unfold strlcpy_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m d src n L MDL MEM D S Nn DF NL ZL OK RB RBXB DB SB START.
  rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply strlcpy_program_welltyped. intro MDL1.
  clear - PRE MDL1 OK NL ZL RB RBXB DB SB. rename t1 into t.
  destruct OK as [OK [NDS NSS]].
  assert (NB: n < 2^63) by (destruct OK as [_ [_ [_ NB]]]; exact NB).
  assert (LB: L < 2^64) by exact (nilfree_bound m src L NL ZL).
  destruct_inv 64 PRE.
  - destruct PRE as [MEM [D [S [Nn [RSP [DF CS]]]]]].
    repeat x64_step. all: bc_norm.
    all: pose proof (proj1 CS) as B.
    all: exists 0; split; [st_tac|].
    all: try (rewrite B; split; [intros i I; lia | reflexivity]).
    all: try (intros i I; lia).
    all: repeat split; try (rewrite N.add_0_r, N.mod_small by assumption; reflexivity);
         try (left; assumption); try lia; try mlia64.
  - (* final byte loop *)
    destruct PRE as [k [[KN [UP [NZ [RSP [DF CS]]]]] [KLT [RAX [RDI [RDX R8]]]]]].
    assert (KB: k < 2^64) by lia.
    repeat x64_step. all: bc_norm.
    all: pose proof (upto_frame0 _ _ _ _ _ _ UP) as UP0.
    all: repeat match goal with H: context [getmem 64 LittleE 1 ?M (?a + ?b)] |- _ =>
           rewrite (src_byte _ M _ a _ _ _ b UP0 OK KLT) in H end.
    all: try rewrite (N.mod_small k) in * by exact KB.
    all: lazymatch goal with
    | |- exists _, st _ _ _ _ _ _ _ /\ _ < _ /\ _ =>
        exists (k + 1); split; [st_tac; try upto_tac; try (apply nz_succ; assumption); lia |];
        split; [lia|]; split; [reflexivity|]; split; [f_equal; lia|]; split; [f_equal; lia|]; sexact
    | _ =>
        exists k; split;
        [ unfold st; refine (conj _ (conj _ (conj _ (conj _ (conj _ _)))));
          [ lia | reg; apply upto_store_k; [assumption | lia | exact NB] | assumption
          | reg; sassumption | reg; sassumption | cs_tac ] |];
        split; [first [reflexivity | sexact]|]; split; [reflexivity|]; right; split; [exact KLT|];
        split; [first [left; lia | right; assumption] | apply store_read0]
    end.
  - (* alignment loop *)
    destruct PRE as [k [[KN [UP [NZ [RSP [DF CS]]]]] [KLT [RAX [RDI [RDX R8]]]]]].
    assert (KB: k < 2^64) by lia.
    repeat x64_step. all: bc_norm.
    all: pose proof (upto_frame0 _ _ _ _ _ _ UP) as UP0.
    all: pose proof OK as [NOVds _].
    all: repeat match goal with H: context [getmem 64 LittleE 1 (setmem 64 LittleE 1 ?M (?x + ?j) ?v) (?a + ?b)] |- _ =>
           rewrite (nov_rd1 M x a _ j b v NOVds KLT KLT) in H end.
    all: repeat match goal with H: context [getmem 64 LittleE 1 ?M (?a + ?b)] |- _ =>
           rewrite (src_byte _ M _ a _ _ _ b UP0 OK KLT) in H end.
    all: try contradiction.
    all: lazymatch goal with
    | |- exists _ _, _ =>
        (* enter the word loop *)
        exists k, (k + (n - 1 - k .& 18446744073709551608));
        assert (A: n - 1 - k .& 18446744073709551608 = (n - 1 - k) - (n - 1 - k) mod 8)
          by (apply land_align8_; lia);
        pose proof (N.mod_lt (n - 1 - k) 8 ltac:(discriminate)) as ML;
        pose proof (N.div_mod (n - 1 - k) 8 ltac:(discriminate)) as DM;
        split; [st_tac|]; rewrite A;
        split; [lia|]; split; [lia|]; split; [lia|];
        split; [replace (k + (n - 1 - k - (n - 1 - k) mod 8) - k) with (8 * ((n - 1 - k) / 8)) by lia;
                rewrite N.mul_comm; apply N.Div0.mod_mul|];
        split; [reflexivity|]; split; [sexact|]; split; [f_equal; lia|]; split; [f_equal; lia|];
        split; [reflexivity|]; sexact
    | |- exists _, _ /\ _ /\ msub 64 _ 1 = _ /\ _ =>
        (* next alignment byte *)
        exists (k + 1); split; [st_tac; try upto_tac; try (apply nz_succ; assumption); lia |];
        split; [lia|]; split; [mlia64|]; split; [f_equal; lia|]; split; [f_equal; lia|]; sexact
    | _ =>
        (* to the final byte loop *)
        exists k; split; [st_tac; try upto_tac|];
        split; [lia|]; split; [mlia64|]; split; [reflexivity|]; split; [reflexivity|]; sexact
    end.
  - (* word loop *)
    destruct PRE as [k [e [[KN [UP [NZ [RSP [DF CS]]]]] [KE [EN [NE [EK [RDI [RDX [R10 [R11 [RBX R8]]]]]]]]]]]].
    repeat x64_step. all: bc_norm.
    all: pose proof (upto_frame0 _ _ _ _ _ _ UP) as UP0.
    2: {
      (* no zero byte in this word: copy it *)
      assert (K8: k + 8 <= e) by (apply k8_le; [exact KE | clear - KN EN NB; lia | assumption | exact EK]).
      clear BC.
      rewrite (N.land_comm (_ ⊖ _)) in BC0.
      rewrite (src_read_q m (s1 V_MEM64) d src n (s0 R_RSP) (s0 R_RBX) k UP0 OK) in BC0 by (clear - K8 EN; lia).
      exists (k + 8), e. split.
      { unfold st. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
        - clear - K8 EN; lia.
        - reg. apply upto_word; [exact UP | clear - K8 EN; lia | exact NB |].
          intros j J. rewrite (getmem_mod_l _ _ _ (s1 V_MEM64) (src + (k + j))).
          rewrite (src_read1 m (s1 V_MEM64) d src n (s0 R_RSP) (s0 R_RBX) (k + j) UP0 OK) by (clear - J K8 EN; lia).
          reflexivity.
        - intros i I. apply (nilfree_add8 m src k NZ BC0 i I).
        - reg. sassumption.
        - reg. sassumption.
        - cs_tac. }
      split. clear - K8; lia. split. exact EN. split. exact NE.
      split. clear - EK K8. rewrite N.sub_add_distr. rewrite <- (N.mod_add (e - k - 8) 1) by discriminate.
        replace (e - k - 8 + 1 * 8) with (e - k) by lia. exact EK.
      split. f_equal. clear; lia. split. f_equal. clear; lia.
      repeat split; first [reflexivity | sexact]. }
    all: clear BC; exists k; split; [st_tac|].
    all: split; [clear - KE EN; lia|]; split; [f_equal; clear; lia|].
    all: split; [reflexivity|]; split; [reflexivity|]; sexact.
  - (* the call strlen(src + k) *)
    destruct PRE as [k [[KN [UP [NZ [RSP [DF CS]]]]] [RDI [RBXk FIN]]]].
    pose proof (upto_frame0 _ _ _ _ _ _ UP) as UP0.
    assert (KL: k <= L).
    { destruct (N.le_gt_cases k L) as [H|H]. exact H. exfalso. exact (NZ L H ZL). }
    pose proof OK as [NOVds [ND [NS _]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps strlcpy_program _ _ _ _ s2 nil _ s1 t MDL1 strlcpy_program_welltyped).
    intro MDL2.
    assert (S2M: s2 V_MEM64 = s1 V_MEM64 [Ⓠs0 R_RSP ⊖ 16 := 0x12444c]) by (unfold s2; reg; sreflexivity).
    assert (SR: forall i, i <= L -> s2 V_MEM64 Ⓑ[src ⊕ i] = m Ⓑ[src ⊕ i]).
    { intros i I. rewrite S2M, getmem_noverlap.
      - rewrite (proj2 UP).
        + apply getmem_noverlap. intros [x [y [X [Y E]]]]. apply NSS. exists i, (8 + y).
          split. lia. split. lia. clear - E X Y I RB. mlia64.
        + intro H. apply NDS. exists (msub 64 (src ⊕ i) d), i. split. exact H. split. lia.
          clear - DB SB. mlia64.
      - intros [x [y [X [Y E]]]]. apply NSS. exists i, y. split. lia. split. lia. clear - E X Y RB. mlia64. }
    eapply (call_leaf_ni strlcpy_program strlen_amd64 _ _ (strlen_invs s2 (s2 V_MEM64) (src ⊕ k)) strlen_exit).
    + apply prog_subset_updateall2.
    + intros a s t' EXIT NOCODE. unfold strlen_invs.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s'] START. apply strlen_correct; first
        [ apply prog_subset_refl | assumption | reflexivity | (unfold s2; reg; assumption) ].
    + intros a s t' NC. unfold strlcpy_invs, strlcpy_exit.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|i] s] t'; reflexivity.
    + intros [[a|i] s] t'; reflexivity.
    + intros a s t' X. unfold strlen_exit in X. addr_cases X. discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (strlen_exit _) eqn:EX; [|destruct PRE].
      unfold strlen_exit in EX. addr_cases EX.
      simpl in PRE.
      apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 strlcpy_program_welltyped).
      intro MDL3.
      destruct PRE as [[j [RAX [NF Z]]] [MEM' [RSP' CS']]].
      assert (E: forall i, (src ⊕ k) ⊕ i = src ⊕ (k + i))
        by (intro i; rewrite N.add_mod_idemp_l by discriminate; f_equal; lia).
      assert (JL: j = L - k).
      { destruct (N.lt_trichotomy j (L - k)) as [H|[H|H]].
        - exfalso. rewrite E, SR in Z by (clear - H KL; lia). exact (NL (k + j) ltac:(clear - H KL; lia) Z).
        - exact H.
        - exfalso. apply (NF (L - k) H). rewrite E, SR by (clear - KL; lia).
          replace (k + (L - k)) with L by (clear - KL; lia). exact ZL. }
      subst j.
      assert (RA: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 16] = 0x12444c)
        by (rewrite MEM', S2M, getmem_setmem by discriminate; reflexivity).
      assert (R8v: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBX).
      { rewrite MEM', S2M, getmem_noverlap by (intros [x [y [X [Y E']]]]; clear - E' X Y RB; mlia64).
        transitivity ((m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX]) Ⓠ[s0 R_RSP ⊖ 8]).
        - apply getmem_frame_mem. intros a A. rewrite <- !getmem_1 with (e:=LittleE).
          apply (proj2 UP). apply (stack_outside_dest d n (s0 R_RSP) 8 a ND); [left; reflexivity | exact A].
        - rewrite getmem_setmem by discriminate. apply N.mod_small, RBXB. }
      destruct CS' as (C0 & C1 & C2 & C3 & C4 & C5).
      unfold s2 in C0, C1, C2, C3, C4, C5.
      rewrite !update_frame in C0, C1, C2, C3, C4, C5 by discriminate.
      rewrite MEM' in RA, R8v.
      assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 16) by (unfold s2; reg; reflexivity).
      x64_step. rewrite S2R, RA. repeat x64_step.
      rewrite RBXk.
      split. rewrite N.sub_add by exact KL. apply N.mod_small, LB.
      split.
      { intro NZn. destruct FIN as [N0|[KLT [KC DK]]]. contradiction.
        assert (KM: N.min L (n - 1) = k).
        { destruct KC as [KC|KC].
          - rewrite N.min_r by (clear - KC KL; lia). symmetry. exact KC.
          - assert (KE: k = L).
            { destruct (N.lt_ge_cases k L) as [H|H]. exfalso. exact (NL k H KC). clear - H KL; lia. }
            rewrite N.min_l by (clear - KE KLT; lia). symmetry. exact KE. }
        rewrite KM. split.
        - intros i I. rewrite S2M, getmem_noverlap
            by (apply (area_noverlap d n (s0 R_RSP) 16 i); [exact ND | clear - I KLT; lia | right; reflexivity]).
          rewrite (proj1 UP i I). apply getmem_noverlap.
          apply (area_noverlap src n (s0 R_RSP) 8 i); [exact NS | clear - I KLT; lia | left; reflexivity].
        - rewrite <- getmem_mod_l, S2M, getmem_noverlap
            by (apply (area_noverlap d n (s0 R_RSP) 16 k); [exact ND | exact KLT | right; reflexivity]).
          exact DK. }
      split.
      { intros b B1 B2. rewrite S2M, getmem_noverlap by (apply above_stack_noverlap; [exact B2 | right; reflexivity]).
        rewrite (proj2 UP b B1). apply getmem_noverlap. apply above_stack_noverlap; [exact B2 | left; reflexivity]. }
      split. apply N.mod_small, RB.
      destruct CS as (B1 & B2 & B3 & B4 & B5). unfold callee_saved_eq. reg.
      rewrite R8v, C1, C2, C3, C4, C5. repeat split; first [reflexivity | sexact].
Qed.
