(* strcspn -- length of the initial segment not containing any byte of a set
   (musl x86_64, C), composed with strchrnul, strlen and memset

   SEMANTICS
   ---------
   musl src/string/strcspn.c:

       #define BITOP(a,b,op) \
        ((a)[(size_t)(b)/(8*sizeof *(a))] op (size_t)1<<((size_t)(b)%(8*sizeof *(a))))

       size_t strcspn(const char *s, const char *c)
       {
           const char *a = s;
           size_t byteset[32/sizeof(size_t)];

           if (!c[0] || !c[1]) return __strchrnul(s, *c) - a;

           memset(byteset, 0, sizeof byteset);
           for (; *c && BITOP(byteset, *(unsigned char * )c, |=); c++);
           for (; *s && !BITOP(byteset, *(unsigned char * )s, &); s++);
           return s-a;
       }

   The binary keeps s in RBX, the 256-bit byteset at rsp-40 (four qwords,
   rsp the caller's RSP) and c at rsp-48 across the CALL to memset.  The
   contracts of strchrnul (strchrnul_proof.v, itself proved with strlen's)
   and memset (memset_proof.v) are used through call_leaf_ni; neither callee
   is re-verified here.  The bitmap invariant (bm) says bit b mod 64 of
   qword b/64 is set iff b belongs to the bytes of c scanned so far.

   SPECIFICATION (man 3 strcspn, Linux man-pages 6.9.1)
   ---------------------------------------------------
     The strcspn() function calculates the length of the initial segment of
     s which consists entirely of bytes not in reject.
     RETURN VALUE: the number of bytes in the initial segment of s which
     are not in the string reject.

   PROVENANCE
   ----------
   Binary:  alpine_musl/x86_64/lib/libc.musl-x86_64.so.1, Alpine musl-1.2.6-r6
            sha256 cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
            strcspn at 0x24240, strchrnul at 0x24140, strlen at 0x348c0,
            memset at 0x66095 (Ghidra image base 0x100000)
   Lifter:  Ghidra 12.0 (headless) + pcode2coq (tools/ghidra-lifter) with
            --globalAddressing; see programs/strcspn_amd64.v etc.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked
            by Rocq 9.1.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = s, RSI = c; RSP = rsp; DF = 0; m = memory.  Precondition
            (cspn_ok): s and c are strings and, through their terminators,
            lie outside the 96 bytes below rsp (which strcspn and its callees
            may write).
   Output:  At the RET (0x12426a): RAX = k where every byte s[i], i < k, is
            nonzero and not in c (inset: equal to a byte of c before its
            terminator), and s[k] is 0 or in c (seg).  Nothing outside the 96
            bytes below rsp changes; RSP = rsp; RBX, RBP, R12-R15 unchanged.
 *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.strcspn_amd64 CoqEtTu.programs.strchrnul_amd64
               CoqEtTu.programs.strlen_amd64 CoqEtTu.programs.memset_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_fill_sets.
Require Import CoqEtTu.proofs.strlen_proof CoqEtTu.proofs.strchrnul_proof CoqEtTu.proofs.memset_proof.
Open Scope N.

Definition strcspn_program : program :=
  updateall2 strcspn_amd64 (updateall2 memset_amd64 strchrnul_program).

Lemma strcspn_program_welltyped: welltyped_prog x64typctx strcspn_program.
Proof.
  intros s a. unfold strcspn_program, updateall2 at 1, updateall.
  destruct (updateall2 memset_amd64 strchrnul_program s a) as [[sz q]|] eqn:SL.
  - unfold updateall2, updateall in SL. destruct (strchrnul_program s a) as [[sz' q']|] eqn:SL2.
    + inversion SL; subst. pose proof (strchrnul_program_welltyped s a) as WT. rewrite SL2 in WT. exact WT.
    + pose proof (memset_welltyped s a) as WT. rewrite SL in WT. exact WT.
  - apply strcspn_amd64.welltyped.
Qed.

Lemma strchrnul_in_cs: prog_subset strchrnul_program strcspn_program.
Proof.
  eapply prog_subset_trans; [apply (prog_subset_updateall2 _ memset_amd64)|].
  apply prog_subset_updateall2.
Qed.

Lemma memset_in_cs: prog_subset memset_amd64 strcspn_program.
Proof.
  intros s a insn SC. unfold strcspn_program. apply prog_subset_updateall2.
  unfold strchrnul_program, updateall2, updateall.
  destruct (strlen_amd64 s a) eqn:T.
  - exfalso. revert SC T. unfold memset_amd64, strlen_amd64.
    repeat first
    [ discriminate
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  - destruct (strchrnul_amd64 s a) eqn:T2; [|exact SC].
    exfalso. revert SC T2. unfold memset_amd64, strchrnul_amd64.
    repeat first
    [ discriminate
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

(* ---- the specification ---- *)

(* b is one of the bytes of the string c (before its terminator) *)
Definition inset (m:memory) (c b:N) :=
  exists j, (forall i, i <= j -> m Ⓑ[c ⊕ i] <> 0) /\ m Ⓑ[c ⊕ j] = b.

(* s[0..k-1] are nonzero and not in c *)
Definition seg (m:memory) (s c k:N) := forall i, i < k -> m Ⓑ[s ⊕ i] <> 0 /\ ~ inset m c (m Ⓑ[s ⊕ i]).

Definition cspn_ok (m s c rsp:N) :=
  exists Ls Lc, nilfree m s Ls /\ m Ⓑ[s ⊕ Ls] = 0 /\ nilfree m c Lc /\ m Ⓑ[c ⊕ Lc] = 0 /\
    ~ overlap 64 s (Ls + 1) (rsp ⊖ 96) 96 /\ ~ overlap 64 c (Lc + 1) (rsp ⊖ 96) 96.

Definition strcspn_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x12426a => true
  | _ => false end | _ => false end.

Definition strcspn_post (s0:store) (m s c:N) (st:store) :=
  (exists k, st R_RAX = k /\ seg m s c k /\ (m Ⓑ[s ⊕ k] = 0 \/ inset m c (m Ⓑ[s ⊕ k]))) /\
  stack_frame m (st V_MEM64) (s0 R_RSP) 96 /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

(* ---- the bitmap ---- *)

Definition bm (M:memory) (B:N) (P:N -> Prop) :=
  forall b, b < 256 -> (N.testbit (M Ⓠ[B ⊕ 8 * (b / 64)]) (b mod 64) = true <-> P b).

Lemma getmem_zero_mem: forall n a, getmem 64 LittleE n 0 a = 0.
Proof.
  induction n using N.peano_ind; intros. reflexivity.
  rewrite getmem_succ, IHn. unfold cbits, getbyte, xbits. rewrite N.shiftr_0_l, N.mod_0_l by (apply N.pow_nonzero; discriminate).
  reflexivity.
Qed.

Lemma qw_zero: forall (M:memory) a, (forall i, i < 8 -> M Ⓑ[a ⊕ i] = 0) -> M Ⓠ[a] = 0.
Proof.
  intros M a Z. rewrite <- (getmem_zero_mem 8 a). apply getmem_frame_mem. intros a' A.
  replace (getbyte 0 a' 64) with 0 by (unfold getbyte, xbits; rewrite N.shiftr_0_l, N.mod_0_l by (apply N.pow_nonzero; discriminate); reflexivity).
  rewrite <- (getmem_1 64 LittleE). rewrite <- getmem_mod_l.
  replace (a' mod 2^64) with (a ⊕ msub 64 a' a) by mlia. apply Z, A.
Qed.

Lemma bm_init: forall (M:memory) B, (forall q, q < 4 -> M Ⓠ[B ⊕ 8 * q] = 0) -> bm M B (fun _ => False).
Proof.
  intros M B Z b Bb. rewrite Z by (apply N.div_lt_upper_bound; [discriminate | exact Bb]).
  rewrite N.bits_0. split; [discriminate | intros []].
Qed.

Lemma qw_sep: forall B q q', q < 4 -> q' < 4 -> q <> q' -> ~ overlap 64 (B ⊕ 8 * q) 8 (B ⊕ 8 * q') 8.
Proof. intros B q q' Q Q' NE [i [j [I [J E]]]]. apply NE. mlia. Qed.

Lemma lor_pow2_bound: forall w j, w < 2^64 -> j < 64 -> w .| 2^j < 2^64.
Proof. intros w j W J. apply lor_bound. exact W. apply N.pow_lt_mono_r; [reflexivity | exact J]. Qed.

Lemma bm_set: forall (M:memory) B P b, b < 256 -> bm M B P ->
  bm (M [Ⓠ B ⊕ 8 * (b / 64) := M Ⓠ[B ⊕ 8 * (b / 64)] .| 2^(b mod 64)]) B (fun x => P x \/ x = b).
Proof.
  intros M B P b Bb BM x X.
  assert (QB: b / 64 < 4) by (apply N.div_lt_upper_bound; [discriminate | exact Bb]).
  assert (QX: x / 64 < 4) by (apply N.div_lt_upper_bound; [discriminate | exact X]).
  destruct (N.eq_dec (x / 64) (b / 64)) as [E|NE].
  - rewrite E, getmem_setmem by discriminate.
    rewrite N.mod_small by (apply lor_pow2_bound; [apply (getmem_bound 64 LittleE 8) | apply N.mod_lt; discriminate]).
    assert (XB: (b mod 64 =? x mod 64) = true <-> x = b).
    { rewrite N.eqb_eq. pose proof (N.div_mod x 64 ltac:(discriminate)). pose proof (N.div_mod b 64 ltac:(discriminate)).
      split; intro H1. lia. subst x. reflexivity. }
    rewrite N.lor_spec, N.pow2_bits_eqb, Bool.orb_true_iff, XB, <- E, (BM x X). reflexivity.
  - rewrite getmem_noverlap by (apply qw_sep; assumption).
    rewrite (BM x X). split; [left; assumption|]. intros [H|H]; [exact H|]. subst x. contradiction.
Qed.

Lemma bm_equiv: forall M B (P Q:N -> Prop), bm M B P -> (forall b, b < 256 -> (P b <-> Q b)) -> bm M B Q.
Proof. intros M B P Q BM E b Bb. rewrite (BM b Bb). apply E, Bb. Qed.

(* the bytes of c scanned so far *)
Definition scanned (m:memory) (c i b:N) := exists j, j < i /\ m Ⓑ[c ⊕ j] = b.

Lemma scanned_done: forall m c i b, (forall j, j < i -> m Ⓑ[c ⊕ j] <> 0) -> m Ⓑ[c ⊕ i] = 0 ->
  (scanned m c i b <-> inset m c b).
Proof.
  intros m c i b NZ Z. split.
  - intros [j [J E]]. exists j. split; [|exact E]. intros k K. apply NZ. lia.
  - intros [j [NZj E]]. exists j. split; [|exact E].
    destruct (N.lt_ge_cases j i) as [H|H]. exact H. exfalso. exact (NZj i H Z).
Qed.

Lemma scanned_succ: forall m c i b, scanned m c (i + 1) b <-> scanned m c i b \/ b = m Ⓑ[c ⊕ i].
Proof.
  intros m c i b. split.
  - intros [j [J E]]. destruct (N.eq_dec j i) as [->|NE]. right. symmetry. exact E. left. exists j. split. lia. exact E.
  - intros [[j [J E]]|E]. exists j. split. lia. exact E. exists i. split. lia. symmetry. exact E.
Qed.

Lemma inset_nz: forall m c b, inset m c b -> b <> 0.
Proof. intros m c b [j [NZ E]]. rewrite <- E. apply NZ, N.le_refl. Qed.

Lemma inset_empty: forall m c b, m Ⓑ[c ⊕ 0] = 0 -> ~ inset m c b.
Proof. intros m c b Z [j [NZ _]]. exact (NZ 0 ltac:(lia) Z). Qed.

Lemma inset_one: forall m c b, m Ⓑ[c ⊕ 0] <> 0 -> m Ⓑ[c ⊕ 1] = 0 -> (inset m c b <-> b = m Ⓑ[c ⊕ 0]).
Proof.
  intros m c b NZ0 Z1. split.
  - intros [j [NZ E]]. destruct (N.eq_dec j 0) as [->|NE]. symmetry. exact E.
    exfalso. exact (NZ 1 ltac:(lia) Z1).
  - intros ->. exists 0. split. intros i I. replace i with 0 by lia. exact NZ0. reflexivity.
Qed.

Lemma byte_lt256: forall (m:memory) a, m Ⓑ[a] < 256.
Proof. intros. apply (getmem_bound 64 LittleE 1). Qed.

Lemma scast8_mod: forall b, b < 256 -> scast 8 32 b mod 2^8 = b.
Proof. intros b B. rewrite scast_low by discriminate. apply N.mod_small, B. Qed.

(* ---- the stack frame ---- *)

(* nothing outside the 96 bytes below rsp has changed; the saved RBX is intact *)
Definition frm96 (s0:store) (m M:memory) :=
  (forall b, 96 <= msub 64 b (s0 R_RSP ⊖ 96) -> M Ⓑ[b] = m Ⓑ[b]) /\ M Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBX.

Definition cs5 (s0 s:store) :=
  s R_RBP = s0 R_RBP /\ s R_R12 = s0 R_R12 /\ s R_R13 = s0 R_R13 /\ s R_R14 = s0 R_R14 /\ s R_R15 = s0 R_R15.

Definition strcspn_invs (s0:store) (m s c:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x124240 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSI = c /\ st R_RSP = s0 R_RSP /\
                      st R_DF = 0 /\ callee_saved_eq s0 st)
  (* CALL strchrnul(s, c[0]) when c has at most one byte *)
  | 0x12425d => Some (st V_MEM64 = m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX] /\ st R_RDI = s /\
                      st R_RSI mod 2^8 = m Ⓑ[c ⊕ 0] /\ st R_RBX = s /\ st R_RSP = s0 R_RSP ⊖ 56 /\
                      (m Ⓑ[c ⊕ 0] = 0 \/ (m Ⓑ[c ⊕ 0] <> 0 /\ m Ⓑ[c ⊕ 1] = 0)) /\ cs5 s0 st)
  (* CALL memset(byteset, 0, 32) *)
  | 0x12427c => Some (st V_MEM64 = m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX] [Ⓠs0 R_RSP ⊖ 48 := c] /\
                      st R_RDI = s0 R_RSP ⊖ 40 /\ st R_RSI = 0 /\ st R_RDX = 32 /\ st R_RBX = s /\
                      st R_RSP = s0 R_RSP ⊖ 56 /\ st R_DF = 0 /\ cs5 s0 st)
  (* building the byteset from c *)
  | 0x1242c0 => Some (exists i, (forall j, j < i -> m Ⓑ[c ⊕ j] <> 0) /\
                      bm (st V_MEM64) (s0 R_RSP ⊖ 40) (scanned m c i) /\ frm96 s0 m (st V_MEM64) /\
                      st R_R8 = c ⊕ i /\ st R_RBX = s /\ st R_RSP = s0 R_RSP ⊖ 56 /\ cs5 s0 st)
  (* scanning s *)
  | 0x124304 => Some (exists k, st R_RAX = s ⊕ k /\ seg m s c k /\
                      bm (st V_MEM64) (s0 R_RSP ⊖ 40) (inset m c) /\ frm96 s0 m (st V_MEM64) /\
                      st R_RBX = s /\ st R_RSP = s0 R_RSP ⊖ 56 /\ cs5 s0 st)
  | 0x12426a => Some (strcspn_post s0 m s c st)
  | _ => None
  end | _ => None end.

Lemma st_byte: forall (m:memory) a L rsp j v x i,
  ~ overlap 64 a (L + 1) (rsp ⊖ 96) 96 -> 8 <= j <= 96 -> i <= L -> x mod 2^64 = a ⊕ i ->
  (m [Ⓠrsp ⊖ j := v]) Ⓑ[x] = m Ⓑ[x].
Proof.
  intros m a L rsp j v x i NOV J I X. apply getmem_noverlap.
  intros [p [q [P [Q E]]]]. apply NOV. exists i, (96 - j + q). split. lia. split. lia. mlia.
Qed.

Lemma num_nz: forall (m:memory) c L, m Ⓑ[c ⊕ L] = 0 -> c < 2^64 -> m Ⓑ[c] <> 0 -> 1 <= L.
Proof.
  intros m c L Z CB NZ. destruct (N.eq_dec L 0) as [->|H]. exfalso. apply NZ.
  rewrite N.add_0_r, N.mod_small in Z by exact CB. exact Z. lia.
Qed.

Lemma nov96_32: forall a n rsp, ~ overlap 64 a n (rsp ⊖ 96) 96 -> ~ overlap 64 a n (rsp ⊖ 64 ⊖ 32) 32.
Proof.
  intros a n rsp NOV [i [j [I [J E]]]]. apply NOV. exists i, j. split. exact I. split. lia.
  rewrite E. f_equal. f_equal. mlia.
Qed.

Lemma ra64: forall (M M':memory) rsp v, stack_frame M M' (rsp ⊖ 64) 32 -> M Ⓠ[rsp ⊖ 64] = v -> M' Ⓠ[rsp ⊖ 64] = v.
Proof.
  intros M M' rsp v SF V. rewrite <- V. apply getmem_frame_mem. intros a A.
  rewrite <- !getmem_1 with (e:=LittleE). apply SF. mlia.
Qed.

Lemma rbx64: forall (M M':memory) rsp v, stack_frame M M' (rsp ⊖ 64) 32 -> M Ⓠ[rsp ⊖ 8] = v -> M' Ⓠ[rsp ⊖ 8] = v.
Proof.
  intros M M' rsp v SF V. rewrite <- V. apply getmem_frame_mem. intros a A.
  rewrite <- !getmem_1 with (e:=LittleE). apply SF. mlia.
Qed.

Lemma frame96_after64: forall (m M M':memory) rsp, stack_frame m M rsp 96 -> stack_frame M M' (rsp ⊖ 64) 32 ->
  stack_frame m M' rsp 96.
Proof. intros m M M' rsp F1 F2 b B. rewrite F2 by mlia. apply F1, B. Qed.

Lemma frame96_2: forall (m:memory) rsp v1 v2, rsp < 2^64 ->
  stack_frame m (m [Ⓠrsp ⊖ 8 := v1] [Ⓠrsp ⊖ 64 := v2]) rsp 96.
Proof.
  intros m rsp v1 v2 RB. apply stack_frame_store. lia. reflexivity.
  apply stack_frame_store. lia. reflexivity. apply stack_frame_refl.
Qed.

Lemma sub_off: forall p k, p < 2^64 -> k < 2^64 -> msub 64 (p ⊕ k) p = k.
Proof. intros. mlia. Qed.

Lemma c0_eq: forall (m:memory) c, c < 2^64 -> m Ⓑ[c ⊕ 0] = m Ⓑ[c].
Proof. intros. rewrite N.add_0_r, N.mod_small by assumption. reflexivity. Qed.

Lemma c1_eq: forall (m:memory) c, m Ⓑ[c ⊕ 1] = m Ⓑ[1 + c].
Proof. intros. rewrite getmem_mod_l, N.add_comm. reflexivity. Qed.

Lemma inset_empty': forall m c b, c < 2^64 -> m Ⓑ[c] = 0 -> ~ inset m c b.
Proof. intros m c b CB Z. apply inset_empty. rewrite c0_eq; assumption. Qed.

Lemma inset_one': forall m c b, c < 2^64 -> m Ⓑ[c] <> 0 -> m Ⓑ[1 + c] = 0 -> (inset m c b <-> b = m Ⓑ[c]).
Proof. intros m c b CB NZ Z. rewrite <- (c0_eq m c CB). apply inset_one; rewrite ?c0_eq, ?c1_eq; assumption. Qed.

Lemma sub_off': forall p k, p < 2^64 -> k < 2^64 -> msub 64 (p + k) p = k.
Proof. intros. mlia. Qed.

Lemma filled_q: forall (M M':memory) d v n a, filled M M' d v n ->
  (forall a', msub 64 a' a < 8 -> ~ msub 64 a' d < n) -> M' Ⓠ[a] = M Ⓠ[a].
Proof.
  intros M M' d v n a [_ F] H. apply getmem_frame_mem. intros a' A.
  rewrite <- !getmem_1 with (e:=LittleE). apply F, H, A.
Qed.

Lemma add_mod_assoc: forall h i k, (h ⊕ i) ⊕ k = h ⊕ (i + k).
Proof. intros. rewrite N.add_mod_idemp_l by discriminate. f_equal. lia. Qed.

Lemma bm_zero: forall (M M':memory) B, filled M M' B 0 32 -> bm M' B (fun _ => False).
Proof.
  intros M M' B [F _]. apply bm_init. intros q Q. apply qw_zero. intros i I.
  rewrite add_mod_assoc. apply F. lia.
Qed.

Lemma frm96_byte:
  forall s0 m M x n i, frm96 s0 m M -> ~ overlap 64 x n (s0 R_RSP ⊖ 96) 96 -> i < n ->
  M Ⓑ[x ⊕ i] = m Ⓑ[x ⊕ i].
Proof.
  intros s0 m M x n i [F _] NOV I. apply F.
  destruct (N.le_gt_cases 96 (msub 64 (x ⊕ i) (s0 R_RSP ⊖ 96))) as [H|H]. exact H. exfalso.
  apply NOV. exists i, (msub 64 (x ⊕ i) (s0 R_RSP ⊖ 96)). split. exact I. split. exact H. mlia.
Qed.

Lemma prefix_le: forall (m:memory) c i L, (forall j, j < i -> m Ⓑ[c ⊕ j] <> 0) -> m Ⓑ[c ⊕ L] = 0 -> i <= L.
Proof.
  intros m c i L NZ Z. destruct (N.le_gt_cases i L) as [H|H]. exact H. exfalso. exact (NZ L H Z).
Qed.

Lemma or_store: forall (M:memory) B b,
  M [Ⓠ B + (b >> 6) * 8 := M Ⓠ[B + (b >> 6) * 8] .| 1 << b mod 64] =
  M [Ⓠ B ⊕ 8 * (b / 64) := M Ⓠ[B ⊕ 8 * (b / 64)] .| 2^(b mod 64)].
Proof.
  intros. rewrite N.shiftr_div_pow2, N.shiftl_1_l. change (2^6) with 64.
  rewrite <- (getmem_mod_l _ _ _ _ (B + _)), <- (setmem_mod_l _ _ _ _ (B + _)).
  rewrite (N.mul_comm (b / 64) 8). reflexivity.
Qed.

Lemma frm96_bm: forall s0 m M q v, frm96 s0 m M -> q < 4 -> s0 R_RSP < 2^64 ->
  frm96 s0 m (M [Ⓠ (s0 R_RSP ⊖ 40) ⊕ 8 * q := v]).
Proof.
  intros s0 m M q v [F X] Q RB. split.
  - intros b Bb. rewrite getmem_noverlap. apply F, Bb. intros [i [j [I [J E]]]]. mlia.
  - rewrite getmem_noverlap. exact X. intros [i [j [I [J E]]]]. mlia.
Qed.

Lemma next_i: forall c i, 1 + c ⊕ i = c ⊕ (i + 1).
Proof. intros. f_equal. lia. Qed.

Lemma bt_bit: forall (M:memory) B b,
  ((M Ⓠ[B + (b >> 6) * 8] >> (b .& 63)) .& 1 =? 0) = negb (N.testbit (M Ⓠ[B ⊕ 8 * (b / 64)]) (b mod 64)).
Proof.
  intros. rewrite shiftr_land1. change 63 with (N.ones 6). rewrite N.land_ones, N.shiftr_div_pow2.
  change (2^6) with 64. rewrite <- (getmem_mod_l _ _ _ _ (B + _)), (N.mul_comm (b / 64) 8).
  destruct (N.testbit _ _); reflexivity.
Qed.

Lemma frm96_frame: forall s0 m M, frm96 s0 m M -> stack_frame m M (s0 R_RSP) 96.
Proof. intros s0 m M [F _] b B. apply F, B. Qed.

Ltac num_bc :=
  repeat match goal with
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H
  | H: (_ =? _) = false |- _ => apply N.eqb_neq in H
  end.

Ltac reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].
Ltac sexact := match goal with H: ?T |- ?G => constr_eq T G; exact H end.

Theorem strcspn_correct:
  forall prog st t st' x' m s c
         (STRCSPN: prog_subset strcspn_amd64 prog) (STRCHRNUL: prog_subset strchrnul_amd64 prog)
         (STRLEN: prog_subset strlen_amd64 prog) (MEMSET: prog_subset memset_amd64 prog)
         (ENTRY: startof t (x',st') = (Addr 0x124240, st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (C: st R_RSI = c) (DF: st R_DF = 0)
         (OK: cspn_ok m s c (st R_RSP)),
  satisfies_all prog (strcspn_invs st m s c) strcspn_exit ((x',st')::t).
Proof.
  intros prog s0 t st' x' m s c STRCSPN STRCHRNUL STRLEN MEMSET ENTRY MDL MEM S C DF OK.
  assert (RB: s0 R_RSP < 2^64) by (apply (MDL R_RSP 64); reflexivity).
  assert (RBXB: s0 R_RBX < 2^64) by (apply (MDL R_RBX 64); reflexivity).
  assert (SB: s < 2^64) by (rewrite <- S; apply (MDL R_RDI 64); reflexivity).
  assert (CB: c < 2^64) by (rewrite <- C; apply (MDL R_RSI 64); reflexivity).
  eapply satisfies_all_pmono with (p1:=strcspn_program).
    unfold strcspn_program, strchrnul_program. repeat apply updateall2_lub; assumption.
    intros a s1 t1 EXIT NOCODE. unfold strcspn_invs.
    unfold strcspn_program, strchrnul_program, updateall2, updateall in NOCODE.
    repeat first
    [ reflexivity | discriminate EXIT | discriminate NOCODE
    | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
  intros [x1 s1] t1 START. rewrite ENTRY in START.
  clear - s0 m s c MDL MEM S C DF OK RB RBXB SB CB START.
  rename t1 into t. rename s1 into st'. rename x1 into x'. rename START into ENTRY.
  apply prove_invs.
  simpl. rewrite ENTRY. x64_step. conj_tac. apply callee_saved_eq_refl.
  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply strcspn_program_welltyped. intro MDL1.
  clear - PRE MDL1 OK RB RBXB SB CB. rename t1 into t.
  destruct OK as (Ls & Lc & NS & ZS & NC & ZC & OVs & OVc).
  assert (LsB: Ls < 2^64) by exact (nilfree_bound m s Ls NS ZS).
  assert (LcB: Lc < 2^64) by exact (nilfree_bound m c Lc NC ZC).
  destruct_inv 64 PRE.
  - destruct PRE as [MEM [Sd [Cd [RSP [DF CS]]]]].
    pose proof CS as (B0 & B1 & B2 & B3 & B4 & B5).
    repeat x64_step.
    all: assert (E0: (m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX]) Ⓑ[c] = m Ⓑ[c])
           by (apply (st_byte _ c Lc _ _ _ _ 0); [exact OVc | clear; lia | clear; lia | rewrite N.add_0_r; reflexivity]).
    all: rewrite E0 in *; rewrite (scast_low 8 64) in * by discriminate.
    all: rewrite (N.mod_small (m Ⓑ[c]) (2^8)) in * by apply byte_lt256.
    all: num_bc.
    + split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
      split. left. sexact.
      unfold cs5; reg. split; [exact B1|]; split; [exact B2|]; split; [exact B3|]; split; [exact B4 | exact B5].
    + assert (L1: 1 <= Lc) by (apply (num_nz m c Lc ZC CB); sexact).
      assert (E1: (m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX]) Ⓑ[c ⊕ 1] = m Ⓑ[c ⊕ 1])
        by (apply (st_byte _ c Lc _ _ _ _ 1); [exact OVc | clear; lia | exact L1 | apply N.mod_mod; discriminate]).
      assert (E1': (m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX]) Ⓑ[1 + c] = m Ⓑ[1 + c])
        by (apply (st_byte _ c Lc _ _ _ _ 1); [exact OVc | clear; lia | exact L1 | rewrite N.add_comm; reflexivity]).
      rewrite ?E1, ?E1' in *.
      split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
      split. right. split; sexact.
      unfold cs5; reg. split; [exact B1|]; split; [exact B2|]; split; [exact B3|]; split; [exact B4 | exact B5].
    + split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
      split. reflexivity. split. exact DF.
      unfold cs5; reg. split; [exact B1|]; split; [exact B2|]; split; [exact B3|]; split; [exact B4 | exact B5].
  - (* call strchrnul(s, c[0]) *)
    destruct PRE as [MEM [RDI [RSI [RBX [RSP [CC CS]]]]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps strcspn_program _ _ _ _ s2 nil _ s1 t MDL1 strcspn_program_welltyped).
    intro MDL2.
    assert (S2M: s2 V_MEM64 = m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX] [Ⓠs0 R_RSP ⊖ 64 := 0x124262]) by (unfold s2; reg; sreflexivity).
    assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 64) by (unfold s2; reg; reflexivity).
    assert (SBY: forall i, i <= Ls -> s2 V_MEM64 Ⓑ[s ⊕ i] = m Ⓑ[s ⊕ i]).
    { intros i I. rewrite S2M.
      rewrite (st_byte _ s Ls _ 64 _ _ i) by (exact OVs || (clear; lia) || exact I || (apply N.mod_mod; discriminate)).
      rewrite (st_byte _ s Ls _ 8 _ _ i) by (exact OVs || (clear; lia) || exact I || (apply N.mod_mod; discriminate)).
      reflexivity. }
    eapply (call_leaf_ni strcspn_program strchrnul_program _ _
              (strchrnul_invs s2 (s2 V_MEM64) s (s1 R_RSI)) strchrnul_exit).
    + exact strchrnul_in_cs.
    + intros a st t' EXIT NOCODE. unfold strchrnul_invs.
      unfold strchrnul_program, updateall2, updateall in NOCODE.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s''] START.
      apply strchrnul_correct_self; [exact START | exact MDL2 | reflexivity
                                    | unfold s2; reg; exact RDI | unfold s2; reg; reflexivity |].
      intros _. exists Ls. split; [|split].
      * intros i I. rewrite SBY by (clear - I; lia). apply NS, I.
      * rewrite SBY by (clear; lia). exact ZS.
      * rewrite S2R. apply nov96_32, OVs.
    + intros a st t' NCD. unfold strcspn_invs, strcspn_exit.
      unfold strchrnul_program, updateall2, updateall in NCD.
      repeat first
      [ split | reflexivity | (exfalso; apply NCD; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|i] st] t'; reflexivity.
    + intros [[a|i] st] t'; reflexivity.
    + intros a st t' X. unfold strchrnul_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (strchrnul_exit _) eqn:EX; [|destruct PRE].
      unfold strchrnul_exit in EX. addr_cases EX.
      all: simpl in PRE.
      all: apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 strcspn_program_welltyped).
      all: intro MDL3.
      all: destruct PRE as [[k [RAX [CF ZK]]] [SF [RSP' CS']]].
      all: rewrite S2R in SF, RSP'.
      all: rewrite RSI, (c0_eq m c CB) in CF, ZK.
      all: assert (KL: k <= Ls) by
             (destruct (N.le_gt_cases k Ls) as [H|H]; [exact H|]; exfalso;
              apply (proj1 (CF Ls H)); rewrite SBY by (clear; lia); exact ZS).
      all: assert (CFm: cfree m s (m Ⓑ[c]) k) by
             (intros i I; rewrite <- (SBY i) by (clear - I KL; lia); apply CF, I).
      all: rewrite (SBY k KL) in ZK.
      all: assert (RA: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 64] = 0x124262)
             by (apply (ra64 (s2 V_MEM64)); [exact SF | rewrite S2M, getmem_setmem by discriminate; reflexivity]).
      all: assert (RX: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBX)
             by (apply (rbx64 (s2 V_MEM64)); [exact SF | rewrite S2M, getmem_noverlap, getmem_setmem by
                   (discriminate || (intros [i [j [I [J E]]]]; mlia)); apply N.mod_small, RBXB]).
      all: destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
      all: unfold s2 in D0, D1, D2, D3, D4, D5.
      all: rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
      all: pose proof CS as (B1 & B2 & B3 & B4 & B5).
      all: x64_step; try rewrite RA; repeat x64_step.
      all: rewrite ?(c0_eq m c CB), ?(c1_eq m c) in CC.
      all: rewrite RBX.
      all: split; [exists k; split; [apply sub_off'; [exact SB | clear - KL LsB; lia] |]; split |].
      all: try (intros i I; destruct (CFm i I) as [NZ NE]; split; [exact NZ|];
                destruct CC as [C0|[C0 C1]];
                [ apply (inset_empty' _ _ _ CB C0) | rewrite (inset_one' _ _ _ CB C0 C1); exact NE ]).
      all: try (destruct ZK as [Z|Z]; [left; exact Z|]; destruct CC as [C0|[C0 C1]];
                [ left; rewrite Z; exact C0 | right; apply (inset_one' _ _ _ CB C0 C1); exact Z ]).
      all: assert (F2: stack_frame m (s2 V_MEM64) (s0 R_RSP) 96) by (rewrite S2M; apply frame96_2, RB).
      all: split; [exact (frame96_after64 m (s2 V_MEM64) _ _ F2 SF) |].
      all: split; [apply N.mod_small, RB |].
      all: unfold callee_saved_eq; reg; split; [exact RX|].
      all: rewrite D1, D2, D3, D4, D5; split; [exact B1|]; split; [exact B2|]; split; [exact B3|]; split; [exact B4 | exact B5].
  - (* call memset(byteset, 0, 32) *)
    destruct PRE as [MEM [RDI [RSI [RDX [RBX [RSP [DF CS]]]]]]].
    x64_step.
    match goal with |- nextinv _ _ _ _ ((Addr _, ?S)::_) => set (s2 := S) end.
    apply (models_after_steps strcspn_program _ _ _ _ s2 nil _ s1 t MDL1 strcspn_program_welltyped).
    intro MDL2.
    assert (S2M: s2 V_MEM64 = m [Ⓠs0 R_RSP ⊖ 8 := s0 R_RBX] [Ⓠs0 R_RSP ⊖ 48 := c] [Ⓠs0 R_RSP ⊖ 64 := 0x124281])
      by (unfold s2; reg; sreflexivity).
    assert (S2R: s2 R_RSP = s0 R_RSP ⊖ 64) by (unfold s2; reg; reflexivity).
    eapply (call_leaf_ni strcspn_program memset_amd64 _ _
              (memset_invs s2 (s2 V_MEM64) (s0 R_RSP ⊖ 40) 0 32) memset_exit).
    + exact memset_in_cs.
    + intros a st t' EXIT NOCODE. unfold memset_invs.
      repeat first
      [ reflexivity | discriminate EXIT | discriminate NOCODE
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros t' [x' s''] START.
      apply memset_correct; [apply prog_subset_refl | exact START | exact MDL2 | reflexivity
                            | unfold s2; reg; exact RDI | unfold s2; reg; exact RSI
                            | unfold s2; reg; exact RDX | unfold s2; reg; exact DF].
    + intros a st t' NCD. unfold strcspn_invs, strcspn_exit.
      repeat first
      [ split | reflexivity | (exfalso; apply NCD; reflexivity)
      | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
    + intros [[a|i] st] t'; reflexivity.
    + intros [[a|i] st] t'; reflexivity.
    + intros a st t' X. unfold memset_exit in X. addr_cases X; discriminate.
    + split; reflexivity.
    + intros. split; reflexivity.
    + intros a' s' t2 ENTRY' UT PRE.
      unfold get_postcondition in PRE.
      destruct (memset_exit _) eqn:EX; [|destruct PRE].
      unfold memset_exit in EX. addr_cases EX.
      all: simpl in PRE.
      all: apply (models_after_steps _ _ _ _ _ s' t2 _ s1 t MDL1 strcspn_program_welltyped).
      all: intro MDL3.
      all: destruct PRE as [RAX [RSP' [CS' FL]]].
      all: rewrite S2R in RSP'.
      all: change (0 mod 2^8) with 0 in FL.
      all: assert (RA: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 64] = 0x124281)
             by (rewrite (filled_q _ _ _ _ _ _ FL) by (intros a A H; mlia);
                 rewrite S2M, getmem_setmem by discriminate; reflexivity).
      all: assert (RC: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 48] = c)
             by (rewrite (filled_q _ _ _ _ _ _ FL) by (intros a A H; mlia);
                 rewrite S2M, getmem_noverlap, getmem_setmem by (discriminate || (intros [i [j [I [J E]]]]; mlia));
                 apply N.mod_small, CB).
      all: assert (RX: s' V_MEM64 Ⓠ[s0 R_RSP ⊖ 8] = s0 R_RBX)
             by (rewrite (filled_q _ _ _ _ _ _ FL) by (intros a A H; mlia);
                 rewrite S2M, !getmem_noverlap, getmem_setmem by (discriminate || (intros [i [j [I [J E]]]]; mlia));
                 apply N.mod_small, RBXB).
      all: destruct CS' as (D0 & D1 & D2 & D3 & D4 & D5).
      all: unfold s2 in D0, D1, D2, D3, D4, D5.
      all: rewrite !update_frame in D0, D1, D2, D3, D4, D5 by discriminate.
      all: pose proof CS as (B1 & B2 & B3 & B4 & B5).
      all: x64_step; try rewrite RA; repeat x64_step.
      all: exists 0.
      all: split; [intros j J; exfalso; clear - J; lia |].
      all: split; [eapply bm_equiv; [exact (bm_zero _ _ _ FL) | intros b _; split; [intros [] | intros [j [J _]]; exfalso; clear - J; lia]] |].
      all: split; [split; [intros b Bb; rewrite (proj2 FL b) by (clear - Bb; intro H; mlia); rewrite S2M;
                           rewrite (stack_store_frame _ (s0 R_RSP) 64 _ b 96) by (exact RB || (clear; lia) || exact Bb);
                           rewrite (stack_store_frame _ (s0 R_RSP) 48 _ b 96) by (exact RB || (clear; lia) || exact Bb);
                           rewrite (stack_store_frame _ (s0 R_RSP) 8 _ b 96) by (exact RB || (clear; lia) || exact Bb);
                           reflexivity
                         | exact RX] |].
      all: split; [rewrite RC, N.add_0_r; symmetry; apply N.mod_small, CB |].
      all: split; [rewrite D0; exact RBX |].
      all: split; [reflexivity |].
      all: unfold cs5; reg; rewrite D1, D2, D3, D4, D5.
      all: split; [exact B1|]; split; [exact B2|]; split; [exact B3|]; split; [exact B4 | exact B5].
  - (* building the byteset *)
    destruct PRE as [i [NZ [BM [FR [R8 [RBX [RSP CS]]]]]]].
    assert (IL: i <= Lc) by exact (prefix_le m c i Lc NZ ZC).
    assert (CI: s1 V_MEM64 Ⓑ[c ⊕ i] = m Ⓑ[c ⊕ i]) by (apply (frm96_byte _ _ _ _ (Lc + 1) _ FR OVc); clear - IL; lia).
    pose proof CS as (B1 & B2 & B3 & B4 & B5).
    repeat x64_step.
    all: assert (CI': s1 V_MEM64 Ⓑ[c + i] = m Ⓑ[c ⊕ i]) by (rewrite <- CI; symmetry; apply getmem_mod_l).
    all: rewrite CI' in *; num_bc.
    + exists 0. split. rewrite N.add_0_r. symmetry. apply N.mod_small, SB.
      split. intros j J. exfalso. clear - J. lia.
      split. eapply bm_equiv. exact BM. intros b _. apply scanned_done. exact NZ. sexact.
      split. exact FR. split. reflexivity. split. exact RSP.
      unfold cs5; reg. split; [exact B1|]; split; [exact B2|]; split; [exact B3|]; split; [exact B4 | exact B5].
    + rewrite or_store.
      exists (i + 1). split.
      { intros j J. destruct (N.eq_dec j i) as [->|NE]. sexact. apply NZ. clear - J NE. lia. }
      split.
      { eapply bm_equiv. apply bm_set. apply byte_lt256. exact BM.
        intros b _. rewrite scanned_succ. reflexivity. }
      split.
      { apply frm96_bm. exact FR. apply N.div_lt_upper_bound. discriminate. apply byte_lt256. exact RB. }
      split. apply next_i. split. exact RBX. split. reflexivity.
      unfold cs5; reg. split; [exact B1|]; split; [exact B2|]; split; [exact B3|]; split; [exact B4 | exact B5].
  - (* scanning s *)
    destruct PRE as [k [RAX [SG [BM [FR [RBX [RSP CS]]]]]]].
    assert (KL: k <= Ls).
    { destruct (N.le_gt_cases k Ls) as [H|H]. exact H. exfalso. exact (proj1 (SG Ls H) ZS). }
    assert (SK: s1 V_MEM64 Ⓑ[s ⊕ k] = m Ⓑ[s ⊕ k]) by (apply (frm96_byte _ _ _ _ (Ls + 1) _ FR OVs); clear - KL; lia).
    pose proof CS as (B1 & B2 & B3 & B4 & B5).
    pose proof FR as [_ RX].
    repeat x64_step.
    all: assert (SK': s1 V_MEM64 Ⓑ[s + k] = m Ⓑ[s ⊕ k]) by (rewrite <- SK; symmetry; apply getmem_mod_l).
    all: rewrite SK' in *.
    all: try rewrite bt_bit in BC0.
    all: num_bc.
    + split. exists k. split. apply N.mod_small. clear - KL LsB. lia. split. exact SG. left. sexact.
      split. exact (frm96_frame _ _ _ FR). split. apply N.mod_small, RB.
      unfold callee_saved_eq; reg. split; [exact RX|].
      split; [exact B1|]; split; [exact B2|]; split; [exact B3|]; split; [exact B4 | exact B5].
    + rewrite Bool.negb_involutive in BC0.
      split. exists k. split. apply N.mod_small. clear - KL LsB. lia. split. exact SG. right.
        apply (proj1 (BM _ (byte_lt256 _ _))). exact BC0.
      split. exact (frm96_frame _ _ _ FR). split. apply N.mod_small, RB.
      unfold callee_saved_eq; reg. split; [exact RX|].
      split; [exact B1|]; split; [exact B2|]; split; [exact B3|]; split; [exact B4 | exact B5].
    + rewrite Bool.negb_involutive in BC0.
      exists (k + 1). split. apply next_i.
      split.
      { intros i I. destruct (N.eq_dec i k) as [->|NE].
        - split. sexact. intro IN. apply (proj2 (BM _ (byte_lt256 _ _))) in IN. rewrite IN in BC0. discriminate BC0.
        - apply SG. clear - I NE. lia. }
      split. exact BM. split. exact FR. split. exact RBX. split. reflexivity.
      unfold cs5; reg. split; [exact B1|]; split; [exact B2|]; split; [exact B3|]; split; [exact B4 | exact B5].
Qed.

Lemma strcspn_in_program: prog_subset strcspn_amd64 strcspn_program.
Proof.
  intros s a insn SC. unfold strcspn_program, updateall2 at 1, updateall.
  destruct (updateall2 memset_amd64 strchrnul_program s a) eqn:T; [|exact SC].
  exfalso. revert SC T. unfold updateall2, updateall, strchrnul_program.
  unfold strcspn_amd64, memset_amd64, strchrnul_amd64, strlen_amd64.
  repeat first
  [ discriminate
  | match goal with |- context [match ?n with _ => _ end] => destruct n end ].
Qed.

(* strcspn's contract with its callees bundled, for callers *)
Corollary strcspn_correct_self:
  forall st t st' x' m s c
         (ENTRY: startof t (x',st') = (Addr 0x124240, st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (C: st R_RSI = c) (DF: st R_DF = 0)
         (OK: cspn_ok m s c (st R_RSP)),
  satisfies_all strcspn_program (strcspn_invs st m s c) strcspn_exit ((x',st')::t).
Proof.
  intros. apply strcspn_correct; try assumption.
  - apply strcspn_in_program.
  - eapply prog_subset_trans. apply strchrnul_in_program. apply strchrnul_in_cs.
  - eapply prog_subset_trans. apply prog_subset_updateall2. apply strchrnul_in_cs.
  - apply memset_in_cs.
Qed.
