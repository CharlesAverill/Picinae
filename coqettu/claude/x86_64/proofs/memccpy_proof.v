(* memccpy -- copy memory until a byte is found (musl x86_64, C)

   SEMANTICS
   ---------
   musl src/string/memccpy.c:

       void *memccpy(void *restrict dest, const void *restrict src, int c, size_t n)
       {
           unsigned char *d = dest;
           const unsigned char *s = src;
           c = (unsigned char)c;
           if (((uintptr_t)s & ALIGN) == ((uintptr_t)d & ALIGN)) {
               for (; ((uintptr_t)s & ALIGN) && n && ( *d=*s)!=c; n--, s++, d++);
               if ((uintptr_t)s & ALIGN) goto tail;
               k = ONES * c;
               wd=(void * )d; ws=(const void * )s;
               for (; n>=sizeof(size_t) && !HASZERO( *ws^k);
                      n-=sizeof(size_t), ws++, wd++) *wd = *ws;
               d=(void * )wd; s=(const void * )ws;
           }
           for (; n && ( *d=*s)!=c; n--, s++, d++);
       tail:
           if (n) return d+1;
           return 0;
       }

   The word loop's path saves R12, RBP and RBX on the stack.

   SPECIFICATION (man 3 memccpy, Linux man-pages 6.9.1)
   ----------------------------------------------------
     The memccpy() function copies no more than n bytes from memory area src
     to memory area dest, stopping when the character c is found.  If the
     memory areas overlap, the results are undefined.
     RETURN VALUE: a pointer to the next character in dest after c, or NULL
     if c was not found in the first n characters of src.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            memccpy at 0x23800 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/memccpy_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = d, RSI = s, RDX = c (its low byte c0 is used), RCX = n;
            RSP = rsp; m = memory.  Precondition (memccpy_ok): n < 2^63; the n
            bytes at d, the n bytes at s and the 24 bytes below rsp are
            pairwise disjoint.
   Output:  At a RET (0x1238e2, 0x12391e, 0x123921) there is K <= n (the number
            of bytes copied) with d[i] = (old) s[i] for i < K, every byte
            outside d[0..K) and the 24 bytes below rsp unchanged, and either
            K >= 1, s[K-1] = c0 is the first c0 in s, and RAX = d + K; or
            K = n, c0 is not in s[0..n), and RAX = 0.  RSP = rsp; RBX, RBP,
            R12-R15 are unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.memccpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_haszero CoqEtTu.lib.x64_memcpy_sets.
Require Import CoqEtTu.proofs.memcpy_inv CoqEtTu.proofs.memcpy_proof.
Require CoqEtTu.proofs.stpncpy_proof.
Open Scope N.

Notation ONES := 0x0101010101010101.

Definition nc (m s c k:N) := forall i, i < k -> m Ⓑ[s ⊕ i] <> c.

Definition memccpy_ok (d s n rsp:N) :=
  nov d s n /\ ~ overlap 64 d n (rsp ⊖ 24) 24 /\ ~ overlap 64 s n (rsp ⊖ 24) 24 /\ n < 2^63.

Definition memccpy_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x1238e2 | 0x12391e | 0x123921 => true
  | _ => false end | _ => false end.

Definition memccpy_post (s0:store) (m d s c n:N) (st:store) :=
  (exists K, K <= n /\ (forall i, i < K -> st V_MEM64 Ⓑ[d ⊕ i] = m Ⓑ[s ⊕ i]) /\
     (forall b, ~ (msub 64 b d < K) -> 24 <= msub 64 b (s0 R_RSP ⊖ 24) -> st V_MEM64 Ⓑ[b] = m Ⓑ[b]) /\
     ((1 <= K /\ nc m s c (K - 1) /\ m Ⓑ[s ⊕ (K - 1)] = c /\ st R_RAX = d ⊕ K) \/
      (K = n /\ nc m s c n /\ st R_RAX = 0))) /\
  st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

Definition pushed3 (s0:store) (m:N) :=
  m [Ⓠs0 R_RSP ⊖ 8 := s0 R_R12] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBP] [Ⓠs0 R_RSP ⊖ 24 := s0 R_RBX].

(* a byte loop before the pushes *)
Definition bl0 (s0:store) (m d s c n k:N) (st:store) :=
  k <= n /\ cp m (st V_MEM64) d s k /\ nc m s c k /\ st R_RAX = d ⊕ k /\ st R_RSI = s ⊕ k /\ st R_RCX = n - k /\
  st R_RDI = c /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

Definition st3 (s0:store) (m d s c n k:N) (st:store) :=
  k <= n /\ cp (pushed3 s0 m) (st V_MEM64) d s k /\ nc m s c k /\ st R_RAX = d ⊕ k /\ st R_RSI = s ⊕ k /\
  st R_RDI = c /\ st R_RSP = s0 R_RSP ⊖ 24 /\
  st R_R13 = s0 R_R13 /\ st R_R14 = s0 R_R14 /\ st R_R15 = s0 R_R15.

Definition memccpy_invs (s0:store) (m d s c n:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x123800 => Some (st V_MEM64 = m /\ st R_RDI = d /\ st R_RSI = s /\ st R_RDX mod 2^8 = c /\ st R_RCX = n /\
                      st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  | 0x123822 | 0x12390c => Some (exists k, bl0 s0 m d s c n k st)
  (* word loop *)
  | 0x12388b => Some (exists k q, st3 s0 m d s c n k st /\ k <= q /\ q <= n /\ (q - k) mod 8 = 0 /\
                      st R_R10 = s ⊕ q /\ st R_RBX = s ⊕ n /\ st R_R11 = c * ONES /\
                      st R_R12 = 0xfefefefefefefeff /\ st R_RBP = 0x8080808080808080)
  (* byte loop with the stack frame *)
  | 0x1238cc => Some (exists k, st3 s0 m d s c n k st /\ st R_RCX = n - k)
  | 0x1238e2 | 0x12391e | 0x123921 => Some (memccpy_post s0 m d s c n st)
  | _ => None
  end | _ => None end.

(* ---- facts ---- *)

Lemma nc_succ: forall m s c k, nc m s c k -> m Ⓑ[s ⊕ k] <> c -> nc m s c (k + 1).
Proof. intros m s c k NC B i I. destruct (N.eq_dec i k) as [->|NE]. exact B. apply NC. lia. Qed.

(* a word whose xor with the broadcast byte has no zero byte *)
Lemma nc_add8: forall (m:memory) s c k, c < 256 -> nc m s c k ->
  N.lnot (m Ⓠ[s + k] .^ c * ONES) 64 .& ((m Ⓠ[s + k] .^ c * ONES) ⊖ ONES) .& 0x8080808080808080 = 0 ->
  nc m s c (k + 8).
Proof.
  intros m s c k CB NC H i I. destruct (N.lt_ge_cases i k) as [IK|IK]. apply NC, IK.
  assert (X: m Ⓠ[s + k] .^ c * ONES < 2^64).
  { apply lxor_bound. apply (getmem_bound 64 LittleE 8). change (2^64) with 18446744073709551616. lia. }
  pose proof (haszero_bytes_msub _ X H (i - k) ltac:(lia)) as B.
  rewrite byte_of_lxor, byte_of_bcast, byte_of_load in B by (assumption || lia).
  apply lxor_neq0 in B. rewrite !getmem_mod_l in *. replace (s + k + (i - k)) with (s + i) in B by lia. exact B.
Qed.

Lemma out_slot24: forall x n rsp i k, ~ overlap 64 x n (rsp ⊖ 24) 24 -> i < n -> (k = 8 \/ k = 16 \/ k = 24) ->
  8 <= msub 64 (x ⊕ i) (rsp ⊖ k).
Proof.
  intros x n rsp i k NOV I K. destruct (N.le_gt_cases 8 (msub 64 (x ⊕ i) (rsp ⊖ k))) as [H|H]. exact H.
  exfalso. apply NOV. exists i, (24 - k + msub 64 (x ⊕ i) (rsp ⊖ k)). split. exact I. split. lia.
  clear NOV. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma cp_pushed3: forall s0 m M d s k n, cp m M d s k -> k <= n ->
  ~ overlap 64 d n (s0 R_RSP ⊖ 24) 24 -> ~ overlap 64 s n (s0 R_RSP ⊖ 24) 24 ->
  cp (pushed3 s0 m) (M [Ⓠs0 R_RSP ⊖ 8 := s0 R_R12] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBP] [Ⓠs0 R_RSP ⊖ 24 := s0 R_RBX]) d s k.
Proof.
  intros s0 m M d s k n CP KN ND NS. unfold pushed3.
  repeat (apply cp_push with (n:=n); [ | exact KN | intros i I; apply out_slot24 with (n:=n); auto
                                     | intros i I; apply out_slot24 with (n:=n); auto ]).
  exact CP.
Qed.

Lemma far24: forall b rsp k, 24 <= msub 64 b (rsp ⊖ 24) -> (k = 8 \/ k = 16 \/ k = 24) -> ~ overlap 64 b 1 (rsp ⊖ k) 8.
Proof.
  intros b rsp k B K [x [y [X [Y E]]]]. unfold msub in *. change (2^64) with 18446744073709551616 in *.
  destruct K as [K|[K|K]]; subst k; lia.
Qed.

Lemma src24: forall s0 m s n i, ~ overlap 64 s n (s0 R_RSP ⊖ 24) 24 -> i < n -> pushed3 s0 m Ⓑ[s ⊕ i] = m Ⓑ[s ⊕ i].
Proof.
  intros s0 m s n i NSS I. unfold pushed3. rewrite !byte_setmem_cases by (discriminate || reflexivity).
  rewrite !(proj2 (N.ltb_ge _ _)) by (apply (out_slot24 s n); auto). reflexivity.
Qed.

Lemma post3: forall s0 m d s n k M, cp (pushed3 s0 m) M d s k -> k <= n -> ~ overlap 64 s n (s0 R_RSP ⊖ 24) 24 ->
  (forall i, i < k -> M Ⓑ[d ⊕ i] = m Ⓑ[s ⊕ i]) /\
  (forall b, ~ (msub 64 b d < k) -> 24 <= msub 64 b (s0 R_RSP ⊖ 24) -> M Ⓑ[b] = m Ⓑ[b]).
Proof.
  intros s0 m d s n k M [C F] KN NSS. split.
  - intros i I. rewrite (C i I). apply (src24 s0 m s n); [exact NSS | lia].
  - intros b B1 B2. rewrite (F b B1). unfold pushed3. rewrite !getmem_noverlap by (apply far24; auto). reflexivity.
Qed.

Lemma slot3: forall s0 m d s n k M, cp (pushed3 s0 m) M d s k -> k <= n -> ~ overlap 64 d n (s0 R_RSP ⊖ 24) 24 ->
  s0 R_RSP < 2^64 -> s0 R_RBX < 2^64 -> s0 R_RBP < 2^64 -> s0 R_R12 < 2^64 ->
  M Ⓠ[s0 R_RSP ⊖ 24] = s0 R_RBX /\ M Ⓠ[s0 R_RSP ⊖ 16] = s0 R_RBP /\ M Ⓠ[s0 R_RSP ⊖ 8] = s0 R_R12.
Proof.
  intros s0 m d s n k M [C F] KN ND RB BX BP R12.
  assert (FR: forall j, (j = 8 \/ j = 16 \/ j = 24) -> M Ⓠ[s0 R_RSP ⊖ j] = pushed3 s0 m Ⓠ[s0 R_RSP ⊖ j]).
  { intros j J. apply getmem_frame_mem. intros a A. rewrite <- !getmem_1 with (e:=LittleE). apply F. intro H.
    apply ND. exists (msub 64 a d), (24 - j + msub 64 a (s0 R_RSP ⊖ j)). split. lia. split. lia.
    clear - A J. unfold msub in *. change (2^64) with 18446744073709551616 in *. destruct J as [J|[J|J]]; subst j; lia. }
  rewrite !FR by auto. unfold pushed3.
  assert (SEP: forall i j, i < 64 -> j < 64 -> i <> j -> (i mod 8 = 0) -> (j mod 8 = 0) -> ~ overlap 64 (s0 R_RSP ⊖ i) 8 (s0 R_RSP ⊖ j) 8).
  { intros i j I J NE I8 J8 [x [y [X [Y E]]]]. clear - I J NE I8 J8 X Y E RB. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia. }
  split; [|split].
  - rewrite getmem_setmem by discriminate. apply N.mod_small, BX.
  - rewrite getmem_noverlap, getmem_setmem by (discriminate || (apply SEP; (reflexivity || discriminate))). apply N.mod_small, BP.
  - rewrite !getmem_noverlap, getmem_setmem by (discriminate || (apply SEP; (reflexivity || discriminate))). apply N.mod_small, R12.
Qed.

(* results of the byte loops without a frame *)
Lemma post_found: forall s0 m d s c n k M, cp m M d s (k + 1) -> k < n -> nc m s c k -> m Ⓑ[s ⊕ k] = c ->
  exists K, K <= n /\ (forall i, i < K -> M Ⓑ[d ⊕ i] = m Ⓑ[s ⊕ i]) /\
     (forall b, ~ (msub 64 b d < K) -> 24 <= msub 64 b (s0 R_RSP ⊖ 24) -> M Ⓑ[b] = m Ⓑ[b]) /\
     ((1 <= K /\ nc m s c (K - 1) /\ m Ⓑ[s ⊕ (K - 1)] = c /\ 1 + d ⊕ k = d ⊕ K) \/
      (K = n /\ nc m s c n /\ 1 + d ⊕ k = 0)).
Proof.
  intros s0 m d s c n k M [C F] KN NC E. exists (k + 1). split. lia. split. exact C.
  split. intros b B _. apply F, B. left. split. lia. rewrite N.add_sub. split. exact NC. split. exact E.
  f_equal. lia.
Qed.

Lemma post_none: forall s0 m d s c n M x, cp m M d s n -> nc m s c n ->
  exists K, K <= n /\ (forall i, i < K -> M Ⓑ[d ⊕ i] = m Ⓑ[s ⊕ i]) /\
     (forall b, ~ (msub 64 b d < K) -> 24 <= msub 64 b (s0 R_RSP ⊖ 24) -> M Ⓑ[b] = m Ⓑ[b]) /\
     ((1 <= K /\ nc m s c (K - 1) /\ m Ⓑ[s ⊕ (K - 1)] = c /\ x = d ⊕ K) \/ (K = n /\ nc m s c n /\ 0 = 0)).
Proof.
  intros s0 m d s c n M x [C F] NC. exists n. split. lia. split. exact C. split. intros b B _. apply F, B.
  right. split. reflexivity. split. exact NC. reflexivity.
Qed.

(* ... and with the frame *)
Lemma post_found3: forall s0 m d s c n k M, cp (pushed3 s0 m) M d s (k + 1) -> k < n -> nc m s c k -> m Ⓑ[s ⊕ k] = c ->
  ~ overlap 64 s n (s0 R_RSP ⊖ 24) 24 ->
  exists K, K <= n /\ (forall i, i < K -> M Ⓑ[d ⊕ i] = m Ⓑ[s ⊕ i]) /\
     (forall b, ~ (msub 64 b d < K) -> 24 <= msub 64 b (s0 R_RSP ⊖ 24) -> M Ⓑ[b] = m Ⓑ[b]) /\
     ((1 <= K /\ nc m s c (K - 1) /\ m Ⓑ[s ⊕ (K - 1)] = c /\ 1 + d ⊕ k = d ⊕ K) \/
      (K = n /\ nc m s c n /\ 1 + d ⊕ k = 0)).
Proof.
  intros s0 m d s c n k M CP KN NC E NSS.
  destruct (post3 s0 m d s n (k + 1) M CP ltac:(lia) NSS) as [P1 P2].
  exists (k + 1). split. lia. split. exact P1. split. exact P2.
  left. split. lia. rewrite N.add_sub. split. exact NC. split. exact E. f_equal. lia.
Qed.

Lemma post_none3: forall s0 m d s c n M x, cp (pushed3 s0 m) M d s n -> nc m s c n ->
  ~ overlap 64 s n (s0 R_RSP ⊖ 24) 24 ->
  exists K, K <= n /\ (forall i, i < K -> M Ⓑ[d ⊕ i] = m Ⓑ[s ⊕ i]) /\
     (forall b, ~ (msub 64 b d < K) -> 24 <= msub 64 b (s0 R_RSP ⊖ 24) -> M Ⓑ[b] = m Ⓑ[b]) /\
     ((1 <= K /\ nc m s c (K - 1) /\ m Ⓑ[s ⊕ (K - 1)] = c /\ x = d ⊕ K) \/ (K = n /\ nc m s c n /\ 0 = 0)).
Proof.
  intros s0 m d s c n M x CP NC NSS.
  destruct (post3 s0 m d s n n M CP ltac:(lia) NSS) as [P1 P2].
  exists n. split. lia. split. exact P1. split. exact P2. right. split. reflexivity. split. exact NC. reflexivity.
Qed.

Ltac nbc := repeat match goal with
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H
  | H: (_ =? _) = false |- _ => apply N.eqb_neq in H end.
Ltac addr_kn KN := match goal with |- ?a mod ?p = ?b mod ?q => apply (f_equal (fun x => x mod p)); clear - KN; lia end.
Ltac rg := reg; first [reflexivity | sexact].
Ltac rs := first [sreflexivity | sexact].
Ltac bl_tac := unfold bl0; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))); [ | reg | | reg; try rs | reg; try rs | reg; try rs | rg | rg | callee_saved_tac ].
Ltac st3_tac := unfold st3; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))); [ | reg | | reg; try rs | reg; try rs | rg | rg | rg | rg | rg ].

Theorem memccpy_correct:
  forall prog s0 t s' x' m d s c n
         (MEMCCPY: prog_subset memccpy_amd64 prog)
         (ENTRY: startof t (x',s') = (Addr 0x123800, s0))
         (MDL: models x64typctx s0)
         (MEM: s0 V_MEM64 = m) (D: s0 R_RDI = d) (S: s0 R_RSI = s) (C: s0 R_RDX mod 2^8 = c) (Nn: s0 R_RCX = n)
         (OK: memccpy_ok d s n (s0 R_RSP)),
  satisfies_all prog (memccpy_invs s0 m d s c n) memccpy_exit ((x',s')::t).
Proof.
  intros prog s0 t s' x' m d s c n MEMCCPY ENTRY MDL MEM D S C Nn OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (BXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  assert (BPB: s0 R_RBP < 2^64) by (apply (MDL R_RBP 64); reflexivity).
  assert (R12B: s0 R_R12 < 2^64) by (apply (MDL R_R12 64); reflexivity).
  assert (DB: d < 2^64) by (rewrite <- D; apply (MDL R_RDI 64); reflexivity).
  assert (SB: s < 2^64) by (rewrite <- S; apply (MDL R_RSI 64); reflexivity).
  assert (CB: c < 256) by (rewrite <- C; apply N.mod_lt; discriminate).
  eapply satisfies_all_pmono with (p1:=memccpy_amd64); [exact MEMCCPY| |].
    intros a s1 t1 EXIT NOCODE. unfold memccpy_invs.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m d s c n MDL MEM D S C Nn OK RB BXB BPB R12B DB SB CB START.
  rename t1 into t. rename s1 into s'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply memccpy_amd64.welltyped. intro MDL1.
  clear - PRE MDL1 OK RB BXB BPB R12B DB SB CB. rename t1 into t.
  pose proof OK as (NOV & NDS & NSS & NB).
  assert (NL: n < 9223372036854775808) by exact NB.
  destruct_inv 64 PRE.
  - destruct PRE as (MEM & D & S & C & Nn & RSP & CS).
    repeat x64_step.
    all: exists 0; bl_tac.
    all: try (clear; lia).
    all: try (rewrite <- MEM at 1; apply cp_0).
    all: try (intros i I; exfalso; clear - I; lia).
    all: rewrite ?N.add_0_r, ?N.sub_0_r.
    all: first [symmetry; apply N.mod_small; assumption | sexact | reflexivity | idtac].
  - (* A *)
    destruct PRE as (k & KN & CP & NC & RAX & RSI & RCX & RDI & RSP & CS).
    assert (SK: k < n -> s1 V_MEM64 Ⓑ[s + k] = m Ⓑ[s ⊕ k])
      by (intro H; rewrite (cp_load _ _ _ _ _ n 1 (s + k) k CP KN NOV) by (first [reflexivity | clear - H; lia]);
          symmetry; apply getmem_mod_l).
    pose proof CS as (B0 & B1 & B2 & B3 & B4 & B5).
    repeat x64_step.
    + (* the word loop *)
      rewrite (stpncpy_proof.land_align8_ (n - k)) by (clear - NL; change (2^64) with 18446744073709551616; lia).
      exists k, (k + (n - k - (n - k) mod 8)).
      split. st3_tac. exact KN. exact (cp_pushed3 s0 m _ d s k n CP KN NDS NSS). exact NC.
      split. clear; lia. split. clear - KN; lia. split. clear; lia. split. addr_kn KN. split. addr_kn KN.
      split; [|split; reflexivity].
      rewrite N.shiftr_0_r, (N.mod_small c) by (clear - CB; change (2^32) with 4294967296; lia).
      rewrite (scast_32_64_small c) by (clear - CB; change (2^31) with 2147483648; lia).
      apply N.mod_small. clear - CB. change (2^64) with 18446744073709551616. lia.
    + nbc. assert (KE: k = n) by (clear - KN BC0; lia). subst k.
      split. exact (post_none s0 m d s c n _ 0 CP NC). split. exact RSP. conj_tac.
    + nbc. assert (KL: k < n) by (clear - KN BC0; lia). rewrite (SK KL) in BC1.
      split. apply post_found. piece CP KN NOV NB k 1. clear - KL; lia. exact KL. exact NC. exact BC1. split. exact RSP. conj_tac.
    + nbc. assert (KL: k < n) by (clear - KN BC0; lia). rewrite (SK KL) in BC1.
      exists (k + 1). bl_tac. clear - KL; lia. piece CP KN NOV NB k 1. clear - KL; lia.
      apply nc_succ. exact NC. exact BC1. addr. addr.
      clear - KL NL. unfold msub. change (2^64) with 18446744073709551616. lia.
  - (* W *)
    destruct PRE as (k & q & (KN & CP & NC & RAX & RSI & RDI & RSP & C3 & C4 & C5) & KQ & QN & K8 & R10 & RBX & R11 & R12 & RBP).
    assert (NK: n ⊖ k = n - k) by (clear - KN NL; unfold msub; change (2^64) with 18446744073709551616; lia).
    repeat x64_step.
    all: rewrite !(N.mod_small k), !(N.mod_small q) in BC by (clear - KQ QN NL; change (2^64) with 18446744073709551616; lia).
    + exists k. split. st3_tac. exact KN. exact CP. exact NC. exact NK.
    + apply N.eqb_neq in BC. assert (KL: k + 8 <= q) by (clear - KQ K8 BC; lia).
      assert (WE: s1 V_MEM64 Ⓠ[s + k] = m Ⓠ[s + k]).
      { rewrite (cp_load _ _ _ _ _ n 8 (s + k) k CP KN NOV) by (first [reflexivity | clear - KL QN; lia]).
        apply getmem_frame_mem. intros a A. rewrite <- !getmem_1 with (e:=LittleE).
        rewrite <- (getmem_mod_l _ _ _ (pushed3 s0 m) a), <- (getmem_mod_l _ _ _ m a).
        replace (a mod 2^64) with (s ⊕ (k + msub 64 a (s + k)))
          by (clear; unfold msub; change (2^64) with 18446744073709551616; lia).
        apply (src24 s0 m s n); [exact NSS | clear - A KL QN; lia]. }
      exists (k + 8), q. split. st3_tac. clear - KL QN; lia. piece CP KN NOV NB k 8. clear - KL QN; lia.
      { apply nc_add8. exact CB. exact NC. rewrite <- WE.
        match goal with H: _ .& 9259542123273814144 =? 0 = _ |- _ => nbc; exact H | H: _ .& 9259542123273814144 = 0 |- _ => exact H end. }
      addr. addr.
      split. exact KL. split. exact QN. split. clear - K8 KL; lia. split. reflexivity. repeat split; reflexivity.
    + exists k. split. st3_tac. exact KN. exact CP. exact NC. exact NK.
  - (* B *)
    destruct PRE as (k & (KN & CP & NC & RAX & RSI & RDI & RSP & C3 & C4 & C5) & RCX).
    destruct (slot3 _ _ _ _ _ _ _ CP KN NDS RB BXB BPB R12B) as (SL1 & SL2 & SL3).
    assert (SK: k < n -> s1 V_MEM64 Ⓑ[s + k] = m Ⓑ[s ⊕ k])
      by (intro H; rewrite (cp_load _ _ _ _ _ n 1 (s + k) k CP KN NOV) by (first [reflexivity | clear - H; lia]);
          rewrite <- getmem_mod_l; apply (src24 s0 m s n); [exact NSS | exact H]).
    repeat x64_step.
    + nbc. assert (KE: k = n) by (clear - KN BC; lia). subst k.
      split. exact (post_none3 s0 m d s c n _ 0 CP NC NSS). split. apply N.mod_small, RB.
      unfold callee_saved_eq. reg. rewrite SL1, SL2, SL3. repeat split; assumption.
    + nbc. assert (KL: k < n) by (clear - KN BC; lia). rewrite (SK KL) in BC0.
      assert (CP': cp (pushed3 s0 m) (s1 V_MEM64 [Ⓑd + k := s1 V_MEM64 Ⓑ[s + k]]) d s (k + 1))
        by (piece CP KN NOV NB k 1; clear - KL; lia).
      assert (K1: k + 1 <= n) by (clear - KL; lia).
      destruct (slot3 _ _ _ _ _ _ _ CP' K1 NDS RB BXB BPB R12B) as (SL1' & SL2' & SL3').
      split. exact (post_found3 s0 m d s c n k _ CP' KL NC BC0 NSS). split. apply N.mod_small, RB.
      unfold callee_saved_eq. reg. rewrite SL1', SL2', SL3'. repeat split; assumption.
    + nbc. assert (KL: k < n) by (clear - KN BC; lia). rewrite (SK KL) in BC0.
      exists (k + 1). split. st3_tac. clear - KL; lia. piece CP KN NOV NB k 1. clear - KL; lia.
      apply nc_succ. exact NC. exact BC0. addr. addr.
      clear - KL NL. unfold msub. change (2^64) with 18446744073709551616. lia.
  - (* C *)
    destruct PRE as (k & KN & CP & NC & RAX & RSI & RCX & RDI & RSP & CS).
    assert (SK: k < n -> s1 V_MEM64 Ⓑ[s + k] = m Ⓑ[s ⊕ k])
      by (intro H; rewrite (cp_load _ _ _ _ _ n 1 (s + k) k CP KN NOV) by (first [reflexivity | clear - H; lia]);
          symmetry; apply getmem_mod_l).
    repeat x64_step.
    + nbc. assert (KE: k = n) by (clear - KN BC; lia). subst k.
      split. exact (post_none s0 m d s c n _ 0 CP NC). split. exact RSP. conj_tac.
    + nbc. assert (KL: k < n) by (clear - KN BC; lia). rewrite (SK KL) in BC0.
      split. apply post_found. piece CP KN NOV NB k 1. clear - KL; lia. exact KL. exact NC. exact BC0. split. exact RSP. conj_tac.
    + nbc. assert (KL: k < n) by (clear - KN BC; lia). rewrite (SK KL) in BC0.
      exists (k + 1). bl_tac. clear - KL; lia. piece CP KN NOV NB k 1. clear - KL; lia.
      apply nc_succ. exact NC. exact BC0. addr. addr.
      clear - KL NL. unfold msub. change (2^64) with 18446744073709551616. lia.
Qed.
