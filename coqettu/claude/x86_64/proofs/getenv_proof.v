(* getenv -- environment lookup (musl x86_64, C), composed with strchrnul,
   strlen and strncmp

   SEMANTICS
   ---------
   musl src/env/getenv.c:

       char *getenv(const char *name)
       {
           size_t l = __strchrnul(name, '=') - name;
           if (l && !name[l] && __environ) {
               for (char **e = __environ; *e; e++)
                   if (!strncmp(name, *e, l) && l[*e] == '=')
                       return *e + l+1;
           }
           return 0;
       }

   The binary pushes R12, RBP, RBX, calls strchrnul(name, '='), keeps
   l = RAX - name in R12, reads __environ through its GOT slot at 0x1a3fa8
   and walks the array with RBX, calling strncmp(name, *e, l) for each
   entry.  strchrnul's contract (strchrnul_proof.v, itself proved with
   strlen's) and strncmp's (strncmp_proof.v) are used through call_leaf_ni;
   neither callee is re-verified here.

   SPECIFICATION (man 3 getenv, Linux man-pages 6.9.1, paraphrased)
   ----------------------------------------------------------------
     The getenv() function searches the environment list to find the
     environment variable name, and returns a pointer to the corresponding
     value string.  It returns a pointer to the value in the environment,
     or NULL if there is no match.
   musl returns NULL at once for an empty name or a name containing '='.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            getenv at 0x4228d, strchrnul at 0x24140, strlen at 0x348c0,
            strncmp at 0x24480; GOT slot of __environ at 0xa3fa8
            (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/getenv_amd64.v etc.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = name; RSP = rsp; m = memory.  envp m = the value of
            __environ (the qword at the address held in the GOT slot), slot m j
            = its j-th entry.  Precondition (getenv_ok): name is a string;
            when envp m <> 0 the array has a NULL entry at some N with the
            entries before it nonzero strings; and name, the GOT slot, the
            __environ variable, the array through entry N and each string
            through its terminator lie outside the 64 bytes below rsp (which
            getenv and its callees may write).
   Output:  At the RET (0x1422c0): with l the index of the first '=' or NUL
            in name (cfree), either RAX = 0 because l = 0, name[l] = '=' or
            envp m = 0; or there is J such that no entry before J matches
            (envmatch: its first l bytes equal name's and its byte l is '='),
            and either slot J = NULL and RAX = 0, or slot J matches and
            RAX = slot J + l + 1.  Nothing outside the 64 bytes below rsp
            changes; RSP = rsp; RBX, RBP, R12-R15 are unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.getenv_amd64 CoqEtTu.programs.strchrnul_amd64
               CoqEtTu.programs.strlen_amd64 CoqEtTu.programs.strncmp_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strchrnul_proof CoqEtTu.proofs.strncmp_proof.
Open Scope N.

Definition getenv_program : program :=
  updateall2 getenv_amd64 (updateall2 strncmp_amd64 strchrnul_program).

Lemma getenv_program_welltyped: welltyped_prog x64typctx getenv_program.
Proof.
  intros s a. unfold getenv_program, updateall2 at 1, updateall.
  destruct (updateall2 strncmp_amd64 strchrnul_program s a) as [[sz q]|] eqn:SL.
  - unfold updateall2, updateall in SL. destruct (strchrnul_program s a) as [[sz' q']|] eqn:SL2.
    + inversion SL; subst. pose proof (strchrnul_program_welltyped s a) as WT. rewrite SL2 in WT. exact WT.
    + pose proof (strncmp_welltyped s a) as WT. rewrite SL in WT. exact WT.
  - apply getenv_amd64.welltyped.
Qed.

Lemma strchrnul_in_ge: prog_subset strchrnul_program getenv_program.
Proof.
  eapply prog_subset_trans; [apply (prog_subset_updateall2 _ strncmp_amd64)|].
  apply prog_subset_updateall2.
Qed.

Lemma strncmp_in_ge: prog_subset strncmp_amd64 getenv_program.
Proof.
  intros s a insn SC. unfold getenv_program. apply prog_subset_updateall2.
  unfold strchrnul_program, updateall2, updateall.
  destruct (strlen_amd64 s a) eqn:T.
  - exfalso. revert SC T. unfold strncmp_amd64, strlen_amd64.
    repeat first
    [ discriminate
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - destruct (strchrnul_amd64 s a) eqn:T2; [|exact SC].
    exfalso. revert SC T2. unfold strncmp_amd64, strchrnul_amd64.
    repeat first
    [ discriminate
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

(* ---- the specification ---- *)

Definition envp (m:memory) := m Ⓠ[m Ⓠ[0x1a3fa8]].
Definition slot (m:memory) (j:N) := m Ⓠ[envp m ⊕ 8 * j].

(* entry e is "name=...": its first l bytes are name's and byte l is '=' *)
Definition envmatch (m:memory) (name l e:N) :=
  (forall i, i < l -> m Ⓑ[e ⊕ i] = m Ⓑ[name ⊕ i]) /\ m Ⓑ[e ⊕ l] = 0x3d.

Definition notyet (m:memory) (name l J:N) :=
  forall j, j < J -> slot m j <> 0 /\ ~ envmatch m name l (slot m j).

Definition getenv_ok (m name rsp:N) :=
  (exists Ln, nilfree m name Ln /\ m Ⓑ[name ⊕ Ln] = 0 /\ ~ overlap 64 name (Ln + 1) (rsp ⊖ 64) 64) /\
  ~ overlap 64 0x1a3fa8 8 (rsp ⊖ 64) 64 /\ ~ overlap 64 (m Ⓠ[0x1a3fa8]) 8 (rsp ⊖ 64) 64 /\
  (envp m <> 0 -> exists N, slot m N = 0 /\ (forall j, j < N -> slot m j <> 0) /\
     (forall j, j <= N -> ~ overlap 64 (envp m ⊕ 8 * j) 8 (rsp ⊖ 64) 64) /\
     (forall j, j < N -> exists Lj, nilfree m (slot m j) Lj /\ m Ⓑ[slot m j ⊕ Lj] = 0 /\
                          ~ overlap 64 (slot m j) (Lj + 1) (rsp ⊖ 64) 64)).

Definition getenv_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x1422c0 => true
  | _ => false end | _ => false end.

Definition getenv_post (s0:store) (m name:N) (s:store) :=
  (exists l, cfree m name 0x3d l /\ (m Ⓑ[name ⊕ l] = 0 \/ m Ⓑ[name ⊕ l] = 0x3d) /\
    (((l = 0 \/ m Ⓑ[name ⊕ l] <> 0 \/ envp m = 0) /\ s R_RAX = 0) \/
     (l <> 0 /\ m Ⓑ[name ⊕ l] = 0 /\ envp m <> 0 /\
      exists J, notyet m name l J /\
        ((slot m J = 0 /\ s R_RAX = 0) \/
         (slot m J <> 0 /\ envmatch m name l (slot m J) /\ s R_RAX = slot m J ⊕ (l + 1)))))) /\
  stack_frame m (s V_MEM64) (s0 R_RSP) 64 /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s.

(* ---- the stack frame ---- *)

Definition mpush3 (s0:store) (m:N) :=
  m [Ⓠs0 R_RSP ⊖ 8 := s0 R_R12] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBP] [Ⓠs0 R_RSP ⊖ 24 := s0 R_RBX].

(* nothing outside the 64 bytes below rsp has changed; the saved registers are intact *)
Definition frm64 (s0:store) (m M:memory) :=
  (forall b, 64 <= msub 64 b (s0 R_RSP ⊖ 64) -> M Ⓑ[b] = m Ⓑ[b]) /\
  M Ⓠ[s0 R_RSP ⊖ 8] = s0 R_R12 /\ M Ⓠ[s0 R_RSP ⊖ 16] = s0 R_RBP /\ M Ⓠ[s0 R_RSP ⊖ 24] = s0 R_RBX.

Definition cs3 (s0 s:store) := s R_R13 = s0 R_R13 /\ s R_R14 = s0 R_R14 /\ s R_R15 = s0 R_R15.

(* name's lookup key: l <> 0, no '=' in name, name[l] = NUL *)
Definition key (m:memory) (name l:N) := l <> 0 /\ cfree m name 0x3d l /\ m Ⓑ[name ⊕ l] = 0.

Definition getenv_invs (s0:store) (m name:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0x14228d => Some (s V_MEM64 = m /\ s R_RDI = name /\ s R_RSP = s0 R_RSP /\ callee_saved_eq s0 s)
  (* CALL strchrnul(name, '=') *)
  | 0x142299 => Some (s V_MEM64 = mpush3 s0 m /\ s R_RDI = name /\ s R_RSI = 0x3d /\ s R_RBP = name /\
                      s R_RSP = s0 R_RSP ⊖ 24 /\ cs3 s0 s)
  (* the loop over the environment *)
  | 0x1422c5 => Some (exists l J, key m name l /\ envp m <> 0 /\ notyet m name l J /\
                      frm64 s0 m (s V_MEM64) /\ s R_RBX = envp m ⊕ 8 * J /\ s R_RBP = name /\
                      s R_R12 = l /\ s R_RSP = s0 R_RSP ⊖ 24 /\ cs3 s0 s)
  (* CALL strncmp(name, e, l) *)
  | 0x1422d3 => Some (exists l J, key m name l /\ envp m <> 0 /\ notyet m name l J /\ slot m J <> 0 /\
                      frm64 s0 m (s V_MEM64) /\ s R_RDI = name /\ s R_RSI = slot m J /\ s R_RDX = l /\
                      s R_RBX = envp m ⊕ 8 * J /\ s R_RBP = name /\
                      s R_R12 = l /\ s R_RSP = s0 R_RSP ⊖ 24 /\ cs3 s0 s)
  | 0x1422c0 => Some (getenv_post s0 m name s)
  | _ => None
  end | _ => None end.

Ltac reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].

Lemma qs: forall rsp a b, ((a + 8 <=? b) && (b <=? 64) && (8 <=? a))%bool = true ->
  ~ overlap 64 (rsp ⊖ a) 8 (rsp ⊖ b) 8.
Proof.
  intros rsp a b H. apply andb_prop in H. destruct H as [H H3]. apply andb_prop in H.
  destruct H as [H1 H2]. apply N.leb_le in H1, H2, H3.
  intros [x [y [X [Y E]]]]. mlia.
Qed.

Lemma frm64_init:
  forall s0 m, s0 R_R12 < 2^64 -> s0 R_RBP < 2^64 -> s0 R_RBX < 2^64 -> frm64 s0 m (mpush3 s0 m).
Proof.
  intros s0 m B1 B2 B3. unfold mpush3. split; [|split; [|split]].
  - intros b B.
    rewrite (stack_store_frame _ (s0 R_RSP) 24 _ b 64) by (assumption || lia).
    rewrite (stack_store_frame _ (s0 R_RSP) 16 _ b 64) by (assumption || lia).
    rewrite (stack_store_frame _ (s0 R_RSP) 8 _ b 64) by (assumption || lia).
    reflexivity.
  - rewrite getmem_noverlap by exact (qs _ 8 24 eq_refl).
    rewrite getmem_noverlap by exact (qs _ 8 16 eq_refl).
    rewrite getmem_setmem by discriminate. apply N.mod_small. assumption.
  - rewrite getmem_noverlap by exact (qs _ 16 24 eq_refl).
    rewrite getmem_setmem by discriminate. apply N.mod_small. assumption.
  - rewrite getmem_setmem by discriminate. apply N.mod_small. assumption.
Qed.

Lemma frm64_ra: forall s0 m M v, frm64 s0 m M -> frm64 s0 m (M [Ⓠs0 R_RSP ⊖ 32 := v]).
Proof.
  intros s0 m M v [F [S8 [S16 S24]]]. split; [|split; [|split]].
  - intros b B. rewrite (stack_store_frame _ (s0 R_RSP) 32 _ b 64) by (assumption || lia). apply F, B.
  - rewrite getmem_noverlap by exact (qs _ 8 32 eq_refl). exact S8.
  - rewrite getmem_noverlap by exact (qs _ 16 32 eq_refl). exact S16.
  - rewrite getmem_noverlap by exact (qs _ 24 32 eq_refl). exact S24.
Qed.

Lemma f64_32: forall b rsp, 64 <= msub 64 b (rsp ⊖ 64) -> 32 <= msub 64 b (rsp ⊖ 32 ⊖ 32).
Proof. intros. mlia. Qed.

Lemma slot64: forall a rsp j, (j = 8 \/ j = 16 \/ j = 24 \/ j = 32) ->
  msub 64 a (rsp ⊖ j) < 8 -> 32 <= msub 64 a (rsp ⊖ 32 ⊖ 32).
Proof. intros a rsp j J A. destruct J as [J|[J|[J|J]]]; subst j; mlia. Qed.

Lemma frm64_after:
  forall s0 m M M', frm64 s0 m M -> stack_frame M M' (s0 R_RSP ⊖ 32) 32 -> frm64 s0 m M'.
Proof.
  intros s0 m M M' [F [S8 [S16 S24]]] SF. split; [|split; [|split]].
  - intros b B. rewrite (SF b (f64_32 b _ B)). apply F, B.
  - rewrite <- S8. apply getmem_frame_mem. intros a A. rewrite <- !getmem_1 with (e:=LittleE).
    apply SF. apply (slot64 a _ 8). left; reflexivity. exact A.
  - rewrite <- S16. apply getmem_frame_mem. intros a A. rewrite <- !getmem_1 with (e:=LittleE).
    apply SF. apply (slot64 a _ 16). right; left; reflexivity. exact A.
  - rewrite <- S24. apply getmem_frame_mem. intros a A. rewrite <- !getmem_1 with (e:=LittleE).
    apply SF. apply (slot64 a _ 24). right; right; left; reflexivity. exact A.
Qed.

Lemma ra_after64:
  forall M M' rsp v, stack_frame M M' (rsp ⊖ 32) 32 -> M Ⓠ[rsp ⊖ 32] = v -> M' Ⓠ[rsp ⊖ 32] = v.
Proof.
  intros M M' rsp v SF V. rewrite <- V. apply getmem_frame_mem. intros a A.
  rewrite <- !getmem_1 with (e:=LittleE). apply SF. apply (slot64 a _ 32). right; right; right; reflexivity. exact A.
Qed.

Lemma frm64_byte:
  forall s0 m M x n i, frm64 s0 m M -> ~ overlap 64 x n (s0 R_RSP ⊖ 64) 64 -> i < n ->
  M Ⓑ[x ⊕ i] = m Ⓑ[x ⊕ i].
Proof.
  intros s0 m M x n i [F _] NOV I. apply F.
  destruct (N.le_gt_cases 64 (msub 64 (x ⊕ i) (s0 R_RSP ⊖ 64))) as [H|H]. exact H. exfalso.
  apply NOV. exists i, (msub 64 (x ⊕ i) (s0 R_RSP ⊖ 64)). split. exact I. split. exact H. mlia.
Qed.

Lemma frm64_q:
  forall s0 m M x, frm64 s0 m M -> ~ overlap 64 x 8 (s0 R_RSP ⊖ 64) 64 -> M Ⓠ[x] = m Ⓠ[x].
Proof.
  intros s0 m M x [F _] NOV. apply getmem_frame_mem. intros a A.
  rewrite <- !getmem_1 with (e:=LittleE). apply F.
  destruct (N.le_gt_cases 64 (msub 64 a (s0 R_RSP ⊖ 64))) as [H|H]. exact H. exfalso.
  apply NOV. exists (msub 64 a x), (msub 64 a (s0 R_RSP ⊖ 64)). split. exact A. split. exact H. mlia.
Qed.

Lemma frame64: forall s0 m M, frm64 s0 m M -> stack_frame m M (s0 R_RSP) 64.
Proof. intros s0 m M [F _] b B. apply F, B. Qed.

Lemma nilfree_unique':
  forall m p a b, nilfree m p a -> m Ⓑ[p ⊕ a] = 0 -> nilfree m p b -> m Ⓑ[p ⊕ b] = 0 -> a = b.
Proof.
  intros m p a b NA ZA NB ZB. destruct (N.lt_trichotomy a b) as [H|[H|H]].
  - exfalso. exact (NB a H ZA).
  - exact H.
  - exfalso. exact (NA b H ZB).
Qed.

Lemma notyet_len: forall m name l J N, notyet m name l J -> slot m N = 0 -> J <= N.
Proof.
  intros m name l J N NY Z. destruct (N.le_gt_cases J N) as [H|H]. exact H.
  exfalso. exact (proj1 (NY N H) Z).
Qed.

Lemma sub_off: forall p k, p < 2^64 -> k < 2^64 -> msub 64 (p ⊕ k) p = k.
Proof. intros. mlia. Qed.

Lemma off_eq: forall p k, p < 2^64 -> k < 2^64 -> (p ⊕ k =? p) = (k =? 0).
Proof.
  intros p k P K. destruct (N.eqb_spec k 0) as [->|NZ].
  - rewrite N.add_0_r, N.mod_small by exact P. apply N.eqb_refl.
  - apply N.eqb_neq. intro E. apply NZ. mlia.
Qed.

Lemma sub_off': forall p k, p < 2^64 -> k < 2^64 -> msub 64 (p + k) p = k.
Proof. intros. mlia. Qed.

Ltac num_bc :=
  repeat match goal with
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H
  | H: (_ =? _) = false |- _ => apply N.eqb_neq in H
  end.

Lemma add_ret: forall s l, 1 + s ⊕ l = s ⊕ (l + 1).
Proof. intros. f_equal. lia. Qed.

Lemma add_next: forall e J, 8 ⊕ (e ⊕ 8 * J) = e ⊕ 8 * (J + 1).
Proof. intros. rewrite N.add_mod_idemp_r by discriminate. f_equal. lia. Qed.

Lemma notyet_succ: forall m name l J, notyet m name l J -> slot m J <> 0 -> ~ envmatch m name l (slot m J) ->
  notyet m name l (J + 1).
Proof.
  intros m name l J NY SJ NM j Jj. destruct (N.eq_dec j J) as [->|NE].
  - split; assumption.
  - apply NY. lia.
Qed.

Ltac sexact := match goal with H: ?T |- ?G => constr_eq T G; exact H end.

Lemma byte_lt: forall (m:memory) a, m Ⓑ[a] < 2^32.
Proof. intros. eapply N.lt_le_trans. apply (getmem_bound 64 LittleE 1). discriminate. Qed.

Lemma msub32_eq0': forall x y, x < 2^32 -> y < 2^32 -> msub 32 x y = 0 -> x = y.
Proof. intros x y X Y H. unfold msub in H. change (2^32) with 4294967296 in *. lia. Qed.

(* ---- strncmp's result and envmatch ---- *)

Section Cmp.
  Variables (M m:memory) (name e l Ln Le:N).
  Hypothesis AN: forall i, i <= Ln -> M Ⓑ[name ⊕ i] = m Ⓑ[name ⊕ i].
  Hypothesis AE: forall i, i <= Le -> M Ⓑ[e ⊕ i] = m Ⓑ[e ⊕ i].
  Hypothesis ZE: m Ⓑ[e ⊕ Le] = 0.
  Hypothesis LLn: l <= Ln.
  Hypothesis NZ: forall i, i < l -> m Ⓑ[name ⊕ i] <> 0.

  Lemma stop_le: forall K, K < l -> nsame_prefix M name e K -> K <= Le.
  Proof.
    intros K KL SP. destruct (N.le_gt_cases K Le) as [H|H]. exact H. exfalso.
    destruct (SP Le H) as [EQ NZ']. rewrite (AE Le (N.le_refl _)), ZE in EQ.
    apply NZ'. exact EQ.
  Qed.

  Lemma res_zero: forall v, 1 <= l -> strncmp_result M name e l v -> v = 0 ->
    (forall i, i < l -> m Ⓑ[e ⊕ i] = m Ⓑ[name ⊕ i]) /\ l <= Le.
  Proof using AN AE ZE LLn NZ.
    intros v L1 [[L0 _]|[K [[KL [SP ST]] V]]] V0. lia.
    pose proof (stop_le K KL SP) as KLe.
    subst v. apply msub32_eq0' in V0; try apply byte_lt.
    rewrite (AN K) in V0 by lia. rewrite (AE K KLe) in V0.
    destruct ST as [ST|[ST|ST]].
    - exfalso. rewrite (AN K) in ST by lia. exact (NZ K KL ST).
    - exfalso. rewrite (AN K), (AE K KLe) in ST by lia. exact (ST V0).
    - assert (PM: forall i, i < l -> m Ⓑ[e ⊕ i] = m Ⓑ[name ⊕ i]).
      { intros i I. destruct (N.lt_ge_cases i K) as [IK|IK].
        - destruct (SP i IK) as [EQ _]. rewrite (AN i), (AE i) in EQ by lia. symmetry. exact EQ.
        - replace i with K by lia. symmetry. exact V0. }
      split. exact PM.
      destruct (N.le_gt_cases l Le) as [H|H]. exact H. exfalso.
      apply (NZ Le H). rewrite <- (PM Le H). exact ZE.
  Qed.

  Lemma res_nonzero: forall v, 1 <= l -> strncmp_result M name e l v -> v <> 0 ->
    ~ (forall i, i < l -> m Ⓑ[e ⊕ i] = m Ⓑ[name ⊕ i]).
  Proof using AN AE ZE LLn NZ.
    intros v L1 [[L0 _]|[K [[KL [SP ST]] V]]] V0 PM. lia.
    pose proof (stop_le K KL SP) as KLe.
    apply V0. rewrite V, (AN K), (AE K KLe), (PM K KL) by lia. apply msub_diag.
  Qed.
End Cmp.

Theorem getenv_correct:
  forall prog s t s' x' m name
         (GETENV: prog_subset getenv_amd64 prog) (STRCHRNUL: prog_subset strchrnul_amd64 prog)
         (STRLEN: prog_subset strlen_amd64 prog) (STRNCMP: prog_subset strncmp_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x14228d, s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (Nm: s R_RDI = name)
         (OK: getenv_ok m name (s R_RSP)),
  satisfies_all prog (getenv_invs s m name) getenv_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m name GETENV STRCHRNUL STRLEN STRNCMP ENTRY MDL MEM Nm OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (RBXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  assert (RBPB: s0 R_RBP < 2^64) by (apply (MDL R_RBP 64); reflexivity).
  assert (R12B: s0 R_R12 < 2^64) by (apply (MDL R_R12 64); reflexivity).
  assert (NB: name < 2^64) by (rewrite <- Nm; apply (MDL R_RDI 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=getenv_program).
    unfold getenv_program, strchrnul_program. repeat apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold getenv_invs.
    unfold getenv_program, strchrnul_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m name MDL MEM Nm OK RB RBXB RBPB R12B NB START.
  rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply getenv_program_welltyped. intro MDL1.
  clear - PRE MDL1 OK RB RBXB RBPB R12B NB. rename t1 into t.
  destruct OK as ((Ln & NL & ZL & OVn) & OVg & OVe & ENV).
  pose proof (frm64_init s0 m R12B RBPB RBXB) as FR0.
  assert (LB: Ln < 2^64) by exact (nilfree_bound m name Ln NL ZL).
  destruct_inv 64 PRE.
  - destruct PRE as [MEM [Nd [RSP CS]]].
    pose proof CS as (B0 & B1 & B2 & B3 & B4 & B5).
    repeat x64_step.
    all: rewrite ?B0, ?B1, ?B2 in *; fold (mpush3 s0 m) in *.
    conj_tac. unfold cs3; repeat split; reg; sassumption.
  - (* call strchrnul(name, '=') *)
    destruct PRE as [MEM [RDI [RSI [RBP [RSP CS]]]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps getenv_program _ _ _ _ s2 nil _ s1 t MDL1 getenv_program_welltyped).
    intro MDL2.
    pose proof (frm64_ra _ _ _ 0x14229e FR0) as FR2.
    eapply (call_leaf_ni getenv_program strchrnul_program _ _
              (strchrnul_invs s2 (s2 V_MEM64) name 0x3d) strchrnul_exit).
    + exact strchrnul_in_ge.
    + intros a s t' EXIT NOCODE. unfold strchrnul_invs.
      unfold strchrnul_program, updateall2, updateall in NOCODE.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s''] START. apply strchrnul_correct_self; first
        [ assumption | reflexivity
        | (unfold s2; reg; assumption)
        | (let H := fresh in intro H; vm_compute in H; discriminate H) ].
    + intros a s t' NC. unfold getenv_invs, getenv_exit.
      unfold strchrnul_program, updateall2, updateall in NC.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|i] s] t'; reflexivity.
    + intros [[a|i] s] t'; reflexivity.
    + intros a s t' X. unfold strchrnul_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (strchrnul_exit _) eqn:EX; [|destruct PRE].
      unfold strchrnul_exit in EX. addr_cases EX.
      all: simpl in PRE.
      all: apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 getenv_program_welltyped).
      all: intro MDL3.
      all: destruct PRE as [[k [RAX [CF ZC]]] [SF [RSP' CS']]].
      all: assert (S2M: s2 V_MEM64 = mpush3 s0 m [Ⓠs0 R_RSP ⊖ 32 := 0x14229e]) by (unfold s2; reg; sreflexivity).
      all: rewrite S2M in CF, ZC, SF.
      all: change (61 mod 2^8) with 61 in CF, ZC.
      all: assert (RSP2: s2 R_RSP = s0 R_RSP ⊖ 32) by (unfold s2; reg; reflexivity).
      all: rewrite RSP2 in SF, RSP'.
      all: pose proof (frm64_after _ _ _ _ FR2 SF) as FR3.
      all: pose proof (ra_after64 _ _ _ _ SF ltac:(rewrite getmem_setmem by discriminate; reflexivity)) as RA.
      all: destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
      all: unfold s2 in D0, D1, D2, D3, D4, D5.
      all: rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
      all: assert (KL: k <= Ln) by
             (destruct (N.le_gt_cases k Ln) as [H|H]; [exact H|]; exfalso;
              apply (proj1 (CF Ln H)); rewrite (frm64_byte _ _ _ _ (Ln + 1) _ FR2 OVn) by (clear; lia); exact ZL).
      all: assert (CFm: cfree m name 61 k) by
             (intros i I; rewrite <- (frm64_byte _ _ _ _ (Ln + 1) i FR2 OVn) by (clear - I KL; lia); apply CF, I).
      all: rewrite (frm64_byte _ _ _ _ (Ln + 1) k FR2 OVn) in ZC by (clear - KL; lia).
      all: assert (BK: s' V_MEM64 Ⓑ[name ⊕ k] = m Ⓑ[name ⊕ k]) by (apply (frm64_byte _ _ _ _ (Ln + 1) k FR3 OVn); clear - KL; lia).
      all: assert (GQ: s' V_MEM64 Ⓠ[0x1a3fa8] = m Ⓠ[0x1a3fa8]) by exact (frm64_q _ _ _ _ FR3 OVg).
      all: assert (EQ: s' V_MEM64 Ⓠ[m Ⓠ[0x1a3fa8]] = envp m) by exact (frm64_q _ _ _ _ FR3 OVe).
      all: assert (KE: msub 64 (name ⊕ k) name = k) by (apply sub_off; [exact NB | clear - KL LB; lia]).
      all: change (1319582 mod 2^(8*8)) with 1319582 in RA.
      all: x64_step; try rewrite RA; repeat x64_step.
      all: assert (BK': s' V_MEM64 Ⓑ[name + k] = m Ⓑ[name ⊕ k]) by (rewrite <- BK; symmetry; apply getmem_mod_l).
      all: rewrite ?RBP in *; rewrite ?BK, ?BK', ?GQ in *; rewrite ?EQ in *.
      all: try rewrite (off_eq name k NB ltac:(clear - KL LB; lia)) in *.
      all: rewrite ?(sub_off' name k NB ltac:(clear - KL LB; lia)) in *.
      all: num_bc.
      all: pose proof FR3 as [_ [T8 [T16 T24]]].
      all: pose proof CS as (B3 & B4 & B5).
      all: first
      [ split; [exists k; split; [exact CFm|]; split; [exact ZC|]; left;
                split; [match goal with
                        | H: ?a = 0 |- _ => constr_eq a k; left; exact H
                        | H: ?a <> 0 |- _ => constr_eq a (m Ⓑ[name ⊕ k]); right; left; exact H
                        | H: ?a = 0 |- _ => constr_eq a (envp m); right; right; exact H end | reflexivity] |];
        split; [exact (frame64 _ _ _ FR3)|]; split; [apply N.mod_small, RB|];
        unfold callee_saved_eq; split; [exact T24|]; split; [exact T16|]; split; [exact T8|];
        reg; rewrite D3, D4, D5; split; [exact B3|]; split; [exact B4 | exact B5]
      | match goal with H1: ?a1 <> 0, H2: ?a2 = 0, H3: ?a3 <> 0 |- _ =>
        constr_eq a1 k; constr_eq a2 (m Ⓑ[name ⊕ k]); constr_eq a3 (envp m);
        exists k, 0; split; [split; [exact H1 | split; [exact CFm | exact H2]]|];
        split; [exact H3|]; split; [intros j J; exfalso; clear - J; lia|]; split; [exact FR3|] end;
        split; [rewrite N.mul_0_r, N.add_0_r; symmetry; apply N.mod_small, (getmem_bound 64 LittleE 8)|];
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
        unfold cs3; reg; rewrite D3, D4, D5; split; [exact B3|]; split; [exact B4 | exact B5] ].
  - (* loop head: load *e *)
    destruct PRE as [l [J [[L0 [CFl ZNl]] [EN [NY [FR [RBX [RBP [R12 [RSP CS]]]]]]]]]].
    destruct (ENV EN) as [Ne [ZN [NZN [OVs OVstr]]]].
    assert (JN: J <= Ne) by exact (notyet_len m name l J Ne NY ZN).
    assert (SQ: s1 V_MEM64 Ⓠ[envp m ⊕ 8 * J] = slot m J) by exact (frm64_q _ _ _ _ FR (OVs J JN)).
    pose proof FR as [_ [T8 [T16 T24]]]. pose proof CS as (B3 & B4 & B5).
    repeat x64_step.
    all: assert (SQ': s1 V_MEM64 Ⓠ[envp m + 8 * J] = slot m J) by (rewrite <- SQ; symmetry; apply getmem_mod_l).
    all: rewrite ?SQ, ?SQ' in *; num_bc.
    + split. exists l. split. exact CFl. split. left; exact ZNl. right.
        split. exact L0. split. exact ZNl. split. exact EN. exists J. split. exact NY. left. split. exact BC. reflexivity.
      split. exact (frame64 _ _ _ FR). split. apply N.mod_small, RB.
      unfold callee_saved_eq; split; [exact T24|]; split; [exact T16|]; split; [exact T8|].
      reg. split; [exact B3|]; split; [exact B4 | exact B5].
    + exists l, J. split. split; [exact L0 | split; [exact CFl | exact ZNl]].
      split. exact EN. split. exact NY. split. exact BC. split. exact FR.
      do 6 (split; [reflexivity|]). split. exact RSP.
      unfold cs3; reg. split; [exact B3|]; split; [exact B4 | exact B5].
  - (* call strncmp(name, e, l) *)
    destruct PRE as [l [J [[L0 [CFl ZNl]] [EN [NY [SJ [FR [RDI [RSI [RDX [RBX [RBP [R12 [RSP CS]]]]]]]]]]]]]].
    destruct (ENV EN) as [Ne [ZN [NZN [OVs OVstr]]]].
    assert (JN: J < Ne).
    { destruct (N.lt_ge_cases J Ne) as [H|H]. exact H. exfalso.
      pose proof (notyet_len m name l J Ne NY ZN). replace J with Ne in SJ by (clear - H H0; lia). exact (SJ ZN). }
    destruct (OVstr J JN) as [Lj [NLj [ZLj OVj]]].
    assert (LE: l = Ln).
    { apply (nilfree_unique' m name l Ln); try assumption. intros i I. exact (proj1 (CFl i I)). }
    subst Ln.
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps getenv_program _ _ _ _ s2 nil _ s1 t MDL1 getenv_program_welltyped).
    intro MDL2.
    pose proof (frm64_ra _ _ _ 0x1422d8 FR) as FR2.
    assert (S2M: s2 V_MEM64 = s1 V_MEM64 [Ⓠs0 R_RSP ⊖ 32 := 0x1422d8]) by (unfold s2; reg; sreflexivity).
    assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 32) by (unfold s2; reg; reflexivity).
    eapply (call_leaf_ni getenv_program strncmp_amd64 _ _
              (strncmp_invs s2 (s2 V_MEM64) name (slot m J) l) strncmp_exit).
    + exact strncmp_in_ge.
    + intros a s t' EXIT NOCODE. unfold strncmp_invs.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s''] START.
      apply strncmp_correct; [apply prog_subset_refl | exact START | exact MDL2 | reflexivity
                             | unfold s2; reg; exact RDI | unfold s2; reg; exact RSI | unfold s2; reg; exact RDX].
    + intros a s t' NC. unfold getenv_invs, getenv_exit.
      repeat first
      [ split | reflexivity | (exfalso; apply NC; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|i'] s] t'; reflexivity.
    + intros [[a|i'] s] t'; reflexivity.
    + intros a s t' X. unfold strncmp_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (strncmp_exit _) eqn:EX; [|destruct PRE].
      unfold strncmp_exit in EX. addr_cases EX.
      simpl in PRE.
      apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 getenv_program_welltyped).
      intro MDL3.
      destruct PRE as [RES [MEM' [RSP' CS']]].
      rewrite S2M in RES, MEM'. rewrite S2R in RSP'.
      destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
      unfold s2 in D0, D1, D2, D3, D4, D5.
      rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
      assert (RA: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 32] = 0x1422d8) by (rewrite MEM', getmem_setmem by discriminate; reflexivity).
      assert (FR3: frm64 s0 m (s' V_MEM64)) by (rewrite MEM'; exact FR2).
      pose proof (fun i (I: i <= l) => frm64_byte _ _ _ name (l + 1) i FR2 OVn ltac:(clear - I; lia)) as AN.
      pose proof (fun i (I: i <= Lj) => frm64_byte _ _ _ (slot m J) (Lj + 1) i FR2 OVj ltac:(clear - I; lia)) as AE.
      assert (NZ: forall i, i < l -> m Ⓑ[name ⊕ i] <> 0) by (intros i I; exact (proj1 (CFl i I))).
      assert (L1: 1 <= l) by (clear - L0; lia).
      assert (V32: s' R_RAX < 2^32).
      { destruct RES as [[_ V]|[K [_ V]]]; rewrite V. reflexivity. apply msub_lt. }
      assert (SQ: s' V_MEM64 Ⓠ[envp m ⊕ 8 * J] = slot m J) by exact (frm64_q _ _ _ _ FR3 (OVs J (N.lt_le_incl _ _ JN))).
      assert (SQ': s' V_MEM64 Ⓠ[envp m + 8 * J] = slot m J) by (rewrite <- SQ; symmetry; apply getmem_mod_l).
      pose proof FR3 as [_ [T8 [T16 T24]]]. pose proof CS as (B3 & B4 & B5).
      assert (SQ2: (s1 V_MEM64 [Ⓠs0 R_RSP ⊖ 32 := 0x1422d8]) Ⓠ[envp m ⊕ 8 * J] = slot m J)
        by exact (frm64_q _ _ _ _ FR2 (OVs J (N.lt_le_incl _ _ JN))).
      repeat x64_step.
      all: rewrite ?D0, ?D1, ?D2 in *; rewrite ?RBX, ?RBP, ?R12 in *; rewrite ?SQ, ?SQ', ?SQ2 in *.
      all: num_bc.
      all: pose proof FR as [_ [U8 [U16 U24]]].
      * (* match: return *e + l + 1 *)
        destruct (res_zero _ m name (slot m J) l l Lj AN AE ZLj (N.le_refl _) NZ _ L1 RES BC) as [PM LLj].
        assert (BE: m Ⓑ[slot m J ⊕ l] = 61).
        { rewrite <- (AE l LLj), getmem_mod_l. assumption. }
        split. exists l. split. exact CFl. split. left; exact ZNl. right.
          split. exact L0. split. exact ZNl. split. exact EN. exists J. split. exact NY. right.
          split. exact SJ. split. split; [exact PM | exact BE]. apply add_ret.
        split. exact (frame64 _ _ _ FR2). split. apply N.mod_small, RB.
        unfold callee_saved_eq; split; [exact U24|]; split; [exact U16|]; split; [exact U8|].
        reg. rewrite D3, D4, D5. split; [exact B3|]; split; [exact B4 | exact B5].
      * (* *e matches name but byte l is not '=' *)
        destruct (res_zero _ m name (slot m J) l l Lj AN AE ZLj (N.le_refl _) NZ _ L1 RES BC) as [PM LLj].
        assert (NM: ~ envmatch m name l (slot m J)).
        { intros [_ BE]. match goal with H: _ Ⓑ[_] <> 61 |- _ => apply H end.
          rewrite <- getmem_mod_l, (AE l LLj). exact BE. }
        exists l, (J + 1). split. split; [exact L0 | split; [exact CFl | exact ZNl]].
        split. exact EN. split. exact (notyet_succ _ _ _ _ NY SJ NM). split. exact FR2.
        split. exact (add_next _ _). do 3 (split; [reflexivity|]).
        unfold cs3; reg. rewrite D3, D4, D5. split; [exact B3|]; split; [exact B4 | exact B5].
      * (* strncmp <> 0 *)
        assert (NM: ~ envmatch m name l (slot m J)).
        { intros [PM _]. exact (res_nonzero _ m name (slot m J) l l Lj AN AE ZLj (N.le_refl _) NZ _ L1 RES BC PM). }
        exists l, (J + 1). split. split; [exact L0 | split; [exact CFl | exact ZNl]].
        split. exact EN. split. exact (notyet_succ _ _ _ _ NY SJ NM). split. exact FR2.
        split. exact (add_next _ _). do 3 (split; [reflexivity|]).
        unfold cs3; reg. rewrite D3, D4, D5. split; [exact B3|]; split; [exact B4 | exact B5].
Qed.
