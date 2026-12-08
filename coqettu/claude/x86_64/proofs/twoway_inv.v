(* twoway_strstr -- invariants and helper lemmas for twoway_proof.v (musl
   x86_64 static function at 0x245c0, called by strstr for needles of five or
   more bytes; see twoway_proof.v for semantics, specification, provenance
   and the input/output specification).  The combinatorics are in
   lib/twoway_words.v.  Written by Claude Opus 5.5 (claude-opus-5-5) and
   checked by Rocq. *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.twoway_strstr_amd64 CoqEtTu.programs.memcmp_amd64 CoqEtTu.programs.memchr_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_compose CoqEtTu.lib.x64_callback CoqEtTu.lib.twoway_words.
Require Import CoqEtTu.proofs.strlen_proof.
Open Scope N.

(* stack: six pushes and SUB RSP,0x848 put RSP at rsp - 0x878; the CALLs to
   memcmp and memchr push a return address below that and memchr saves RBX
   below it, so 0x888 bytes are used *)
Definition FR := 0x888.
Definition BASE (rsp:N) := rsp ⊖ 0x878.

(* the needle and haystack letters *)
Definition X (m:memory) (n:N) := fun j => m Ⓑ[n ⊕ j].
Definition Y (m:memory) (h:N) := fun j => m Ⓑ[h ⊕ j].

Definition occ_at (m:memory) (h n Ln a:N) := forall j, j < Ln -> Y m h (a + j) = X m n j.

Definition tw_ok (m:memory) (h n Lh Ln rsp:N) :=
  nilfree m h Lh /\ m Ⓑ[h ⊕ Lh] = 0 /\ nilfree m n Ln /\ m Ⓑ[n ⊕ Ln] = 0 /\ 0 < Ln /\
  Lh + (Ln .| 63) < 2^62 /\ Ln < 2^62 /\
  ~ overlap 64 h (Lh + 1 + (Ln .| 63)) (rsp ⊖ FR) FR /\ ~ overlap 64 n (Ln + 1) (rsp ⊖ FR) FR.

(* the first occurrence inside the haystack string, or NULL if there is none *)
Definition tw_result (m:memory) (h n Lh Ln r:N) :=
  (exists a, a + Ln <= Lh /\ occ_at m h n Ln a /\ (forall a', a' < a -> ~ occ_at m h n Ln a') /\ r = h ⊕ a) \/
  (r = 0 /\ forall a, a + Ln <= Lh -> ~ occ_at m h n Ln a).

Definition tw_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x124645 => true
  | _ => false end | _ => false end.

Definition tw_post (s0:store) (m:memory) (h n Lh Ln:N) (st:store) :=
  tw_result m h n Lh Ln (st R_RAX) /\ stack_frame m (st V_MEM64) (s0 R_RSP) FR /\
  st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

(* the six saved registers *)
Definition slots (s0:store) (M:memory) :=
  M Ⓠ[s0 R_RSP ⊖ 8] = s0 R_R15 /\ M Ⓠ[s0 R_RSP ⊖ 16] = s0 R_R14 /\ M Ⓠ[s0 R_RSP ⊖ 24] = s0 R_R13 /\
  M Ⓠ[s0 R_RSP ⊖ 32] = s0 R_R12 /\ M Ⓠ[s0 R_RSP ⊖ 40] = s0 R_RBP /\ M Ⓠ[s0 R_RSP ⊖ 48] = s0 R_RBX.

(* byteset (4 words at B+0x20) and shift table (256 words at B+0x40) for the
   needle prefix of length L *)
Definition tbl (m M:memory) (n B L:N) :=
  (forall c, c < 256 -> (N.testbit (M Ⓠ[B ⊕ (32 + 8 * (c / 64))]) (c mod 64) = true <->
                          exists j, j < L /\ X m n j = c)) /\
  (forall j, j < L -> exists s, M Ⓠ[B ⊕ (64 + 8 * X m n j)] = s /\ 0 < s /\ s <= L /\
                       X m n (s - 1) = X m n j /\ forall j', s <= j' -> j' < L -> X m n j' <> X m n j).

(* the common frame of every invariant after the prologue *)
Definition twf (s0:store) (m:memory) (h n Lh Ln:N) (st:store) :=
  stack_frame m (st V_MEM64) (s0 R_RSP) FR /\ slots s0 (st V_MEM64) /\
  st R_RSP = BASE (s0 R_RSP) /\ tw_ok m h n Lh Ln (s0 R_RSP).

(* facts fixed once the factorization and the shift are known *)
Definition tw_static (m:memory) (n Ln i p mem0:N) :=
  i < Ln /\ critical (X m n) Ln i /\ 0 < p /\ p <= Ln /\
  ((period (X m n) Ln p /\ p + i <= Ln /\ (forall d, 0 < d -> d < p -> ~ periodic_on (X m n) d i Ln) /\
    mem0 = Ln - p) \/
   (exists p0, 0 < p0 /\ periodic_on (X m n) p0 i Ln /\
    (forall d, 0 < d -> d < p0 -> ~ periodic_on (X m n) d i Ln) /\ ~ prefix_per (X m n) Ln i p0 /\
    1 <= i /\ p = N.max (i - 1) (Ln - i) + 1 /\ mem0 = 0)).

(* the remembered prefix after a periodic shift *)
Definition memok (m:memory) (h n Ln i p mem0 a mem:N) :=
  mem = 0 \/ (mem = mem0 /\ 0 < mem /\ p <= a /\ rmatch (X m n) Ln (Y m h) i (a - p) /\
              period (X m n) Ln p).

(* state of the search loop, window at offset a, z at offset zo *)
Definition srch (s0:store) (m:memory) (h n Lh Ln i p mem0 a zo mem:N) (st:store) :=
  twf s0 m h n Lh Ln st /\ tw_static m n Ln i p mem0 /\
  a <= zo /\ zo <= Lh /\ (forall a', a' < a -> ~ occ_at m h n Ln a') /\ memok m h n Ln i p mem0 a mem /\
  tbl m (st V_MEM64) n (BASE (s0 R_RSP)) Ln /\ Ln <= Lh /\
  st V_MEM64 Ⓠ[BASE (s0 R_RSP)] = i ⊖ 1 /\ st V_MEM64 Ⓠ[BASE (s0 R_RSP) ⊕ 8] = Ln .| 63 /\
  st V_MEM64 Ⓠ[BASE (s0 R_RSP) ⊕ 16] = p /\ st V_MEM64 Ⓠ[BASE (s0 R_RSP) ⊕ 24] = mem0 /\
  st R_R12 = h ⊕ zo /\ st R_R14 = h ⊕ a /\ st R_R13 = mem /\ st R_RBX = n /\ st R_RBP = i /\ st R_R15 = Ln.

Definition tw_invs (s0:store) (m:memory) (h n Lh Ln:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x1245c0 => Some (st V_MEM64 = m /\ st R_RDI = h /\ st R_RSI = n /\ st R_RSP = s0 R_RSP /\
                      callee_saved_eq s0 st /\ tw_ok m h n Lh Ln (s0 R_RSP))
  (* scan the needle, filling the tables *)
  | 0x12461e => Some (exists L, L <= Ln /\ L <= Lh /\ st R_R15 = L /\ st R_RSI = n /\ st R_R12 = h /\
                      twf s0 m h n Lh Ln st /\ tbl m (st V_MEM64) n (BASE (s0 R_RSP)) L)
  (* maximal suffix for < *)
  | 0x12465b => Some (exists I jp k p, msinv (X m n) Ln ltN I jp k p /\
                      st V_MEM64 Ⓠ[BASE (s0 R_RSP)] = I ⊖ 1 /\ st V_MEM64 Ⓠ[BASE (s0 R_RSP) ⊕ 16] = p /\
                      st R_RDX = k /\ st R_R9 = jp /\ st R_R15 = Ln /\ st R_RSI = n /\ st R_R12 = h /\
                      twf s0 m h n Lh Ln st /\ tbl m (st V_MEM64) n (BASE (s0 R_RSP)) Ln /\ Ln <= Lh)
  (* maximal suffix for > *)
  | 0x1246e7 => Some (exists I jp k p I1 p1, msinv (X m n) Ln gtN I jp k p /\
                      st R_RDI = I ⊖ 1 /\ st R_RCX = jp /\ st R_RDX = k /\ st R_R10 = p /\
                      maxsuf (X m n) Ln ltN I1 /\ periodic_on (X m n) p1 I1 Ln /\ 0 < p1 /\
                      (forall d, 0 < d -> d < p1 -> ~ periodic_on (X m n) d I1 Ln) /\
                      st V_MEM64 Ⓠ[BASE (s0 R_RSP)] = I1 ⊖ 1 /\ st V_MEM64 Ⓠ[BASE (s0 R_RSP) ⊕ 16] = p1 /\
                      st R_R15 = Ln /\ st R_RSI = n /\ st R_R12 = h /\
                      twf s0 m h n Lh Ln st /\ tbl m (st V_MEM64) n (BASE (s0 R_RSP)) Ln /\ Ln <= Lh)
  (* memcmp(n, n + p, ms + 1) *)
  | 0x124755 => Some (exists i p, i < Ln /\ critical (X m n) Ln i /\ 0 < p /\ periodic_on (X m n) p i Ln /\
                      (forall d, 0 < d -> d < p -> ~ periodic_on (X m n) d i Ln) /\
                      st R_RDI = n /\ st R_RBX = n /\ st R_RSI = n ⊕ p /\ st R_RDX = i /\ st R_RBP = i /\
                      st R_R13 = i ⊖ 1 /\ st R_R14 = p /\
                      st V_MEM64 Ⓠ[BASE (s0 R_RSP)] = i ⊖ 1 /\ st V_MEM64 Ⓠ[BASE (s0 R_RSP) ⊕ 16] = p /\
                      st R_R15 = Ln /\ st R_R12 = h /\
                      twf s0 m h n Lh Ln st /\ tbl m (st V_MEM64) n (BASE (s0 R_RSP)) Ln /\ Ln <= Lh)
  | 0x124806 => Some (exists i p mem0 a zo mem, srch s0 m h n Lh Ln i p mem0 a zo mem st)
  (* the window [a, a + l) lies in the haystack string: test its last letter *)
  | 0x124811 => Some (exists i p mem0 a zo mem, srch s0 m h n Lh Ln i p mem0 a zo mem st /\ a + Ln <= zo)
  (* memchr(z, 0, l | 63) *)
  | 0x1247a7 => Some (exists i p mem0 a zo mem, srch s0 m h n Lh Ln i p mem0 a zo mem st /\
                      zo - a < Ln /\ st R_RDI = h ⊕ zo /\ st R_RSI = 0 /\ st R_RDX = Ln .| 63)
  (* compare the right half *)
  | 0x124864 => Some (exists i p mem0 a zo mem k, srch s0 m h n Lh Ln i p mem0 a zo mem st /\
                      a + Ln <= zo /\ i <= k /\ mem <= k /\ k <= Ln /\ st R_RAX = k /\
                      forall j, i <= j -> j < k -> Y m h (a + j) = X m n j)
  (* compare the left half *)
  | 0x1248a0 => Some (exists i p mem0 a zo mem k, srch s0 m h n Lh Ln i p mem0 a zo mem st /\
                      a + Ln <= zo /\ k <= i /\ st R_RAX = k /\ rmatch (X m n) Ln (Y m h) i a /\
                      forall j, k <= j -> j < i -> Y m h (a + j) = X m n j)
  | 0x124645 => Some (tw_post s0 m h n Lh Ln st)
  | _ => None
  end | _ => None end.

Definition twoway_code : program := updateall2 twoway_strstr_amd64 (updateall2 memcmp_amd64 memchr_amd64).

(* ---- memory facts ---- *)

Lemma frame_byte: forall m M rsp a len j, stack_frame m M rsp FR -> rsp < 2^64 ->
  ~ overlap 64 a len (rsp ⊖ FR) FR -> j < len -> M Ⓑ[a + j] = m Ⓑ[a ⊕ j].
Proof.
  intros m M rsp a len j SF RB NOV J. rewrite <- getmem_mod_l. apply SF.
  destruct (N.le_gt_cases FR (msub 64 (a ⊕ j) (msub 64 rsp FR))) as [H|H]. exact H. exfalso.
  apply NOV. exists j, (msub 64 (a ⊕ j) (rsp ⊖ FR)). split. exact J. split. exact H.
  unfold FR in *. mlia.
Qed.

Lemma testbit_or_shift: forall v c c', c < 64 -> c' < 64 ->
  N.testbit ((v .| 1 << c) mod 2^64) c' = N.testbit v c' || (c' =? c).
Proof.
  intros v c c' C C'. rewrite N.mod_pow2_bits_low by lia. rewrite N.lor_spec, N.shiftl_1_l, N.pow2_bits_eqb.
  rewrite N.eqb_sym. reflexivity.
Qed.

Lemma slot_ne: forall B o1 o2, B < 2^64 -> o1 + 8 <= o2 \/ o2 + 8 <= o1 -> o1 + 8 <= 2^63 -> o2 + 8 <= 2^63 ->
  ~ overlap 64 (B + o1) 8 (B + o2) 8.
Proof. intros B o1 o2 BB H H1 H2 [i [j [I [J E]]]]. mlia. Qed.

Lemma tbl_store: forall m M n B L a v,
  (forall o, 32 <= o -> o + 8 <= 2112 -> ~ overlap 64 (B ⊕ o) 8 a 8) -> tbl m M n B L ->
  tbl m (M [Ⓠa := v]) n B L.
Proof.
  intros m M n B L a v NO [T1 T2]. split.
  - intros c C. rewrite getmem_noverlap. apply T1, C.
    apply NO. lia. assert (c / 64 < 4) by (apply N.div_lt_upper_bound; lia). lia.
  - intros j J. rewrite getmem_noverlap. apply T2, J.
    apply NO. lia. assert (X m n j < 256) by apply getmem_bound. lia.
Qed.

Lemma zero16: forall M a i, i = 0 \/ i = 8 -> (setmem 64 LittleE 16 M a 0) Ⓠ[a ⊕ i] = 0.
Proof.
  intros M a i I. rewrite getmem_mod_l.
  destruct I as [-> | ->].
  - refine (eq_trans (getmem_setmem_xbits 64 LittleE 8 0 8 M a 0 _) _); [lia | reflexivity].
  - refine (eq_trans (getmem_setmem_xbits 64 LittleE 8 8 0 M a 0 _) _); [lia | reflexivity].
Qed.

Lemma tbl0: forall m M n rsp, rsp < 2^64 ->
  tbl m (M [Ⓧ rsp ⊖ 2136 := 0] [Ⓧ rsp ⊖ 2120 := 0]) n (BASE rsp) 0.
Proof.
  intros m M n rsp RB. split; [|intros j J; lia].
  intros c C. split; [|intros [j [J _]]; lia]. intro TB. exfalso.
  assert (W: c / 64 < 4) by (apply N.div_lt_upper_bound; lia).
  assert (Z: (M [Ⓧ rsp ⊖ 2136 := 0] [Ⓧ rsp ⊖ 2120 := 0]) Ⓠ[BASE rsp ⊕ (32 + 8 * (c / 64))] = 0).
  { unfold BASE.
    destruct (N.lt_ge_cases (c / 64) 2) as [W2|W2].
    - rewrite getmem_noverlap by (intros [i [j [I [J E]]]]; mlia).
      replace (rsp ⊖ 2168 ⊕ (32 + 8 * (c / 64))) with (rsp ⊖ 2136 ⊕ 8 * (c / 64)) by mlia.
      apply zero16. lia.
    - replace (rsp ⊖ 2168 ⊕ (32 + 8 * (c / 64))) with (rsp ⊖ 2120 ⊕ 8 * (c / 64 - 2)) by mlia.
      apply zero16. lia. }
  rewrite Z in TB. rewrite N.bits_0 in TB. discriminate.
Qed.

Lemma tbl_step: forall m M n B L, B < 2^64 -> L < 2^62 -> tbl m M n B L ->
  tbl m (M [Ⓠ64 + B + X m n L * 8 := 1 + L]
           [Ⓠ32 + B + (X m n L >> 6) * 8 := M Ⓠ[32 + B + (X m n L >> 6) * 8] .| 1 << X m n L mod 64])
      n B (L + 1).
Proof.
  intros m M n B L BB LB [T1 T2].
  set (c := X m n L) in *.
  assert (CB: c < 256) by apply getmem_bound.
  assert (SH: c >> 6 = c / 64) by (rewrite N.shiftr_div_pow2; reflexivity). rewrite SH.
  assert (CW: c / 64 < 4) by (apply N.div_lt_upper_bound; lia).
  assert (CM: c = 64 * (c / 64) + c mod 64) by (apply N.div_mod; discriminate).
  assert (CMB: c mod 64 < 64) by (apply N.mod_lt; discriminate).
  split.
  - intros c' C'.
    assert (W': c' / 64 < 4) by (apply N.div_lt_upper_bound; lia).
    assert (CM': c' = 64 * (c' / 64) + c' mod 64) by (apply N.div_mod; discriminate).
    assert (CMB': c' mod 64 < 64) by (apply N.mod_lt; discriminate).
    destruct (N.eq_dec (c' / 64) (c / 64)) as [EW|NW].
    + rewrite EW.
      replace (B ⊕ (32 + 8 * (c / 64))) with ((32 + B + c / 64 * 8) mod 2^64) by (f_equal; lia).
      rewrite getmem_mod_l, getmem_setmem by lia.
      change (8 * 8) with 64. rewrite testbit_or_shift by assumption.
      replace (M Ⓠ[32 + B + c / 64 * 8]) with (M Ⓠ[B ⊕ (32 + 8 * (c' / 64))]);
        [| rewrite EW; rewrite <- (getmem_mod_l 64 LittleE 8 M (32 + B + c / 64 * 8)); f_equal; f_equal; lia].
      rewrite Bool.orb_true_iff, (T1 c' C'), N.eqb_eq. split.
      * intros [[j [J XJ]]|E]. exists j. split. lia. exact XJ. exists L. split. lia. unfold c in CM. lia.
      * intros [j [J XJ]]. destruct (N.eq_dec j L) as [->|NE]. right. fold c in XJ. lia.
        left. exists j. split. lia. exact XJ.
    + rewrite !getmem_noverlap by (intros [i0 [j0 [I0 [J0 E0]]]]; mlia).
      rewrite (T1 c' C'). split.
      * intros [j [J XJ]]. exists j. split. lia. exact XJ.
      * intros [j [J XJ]]. exists j. split; [|exact XJ].
        destruct (N.eq_dec j L) as [->|NE]; [|lia]. fold c in XJ. exfalso. apply NW. rewrite XJ. reflexivity.
  - intros j J.
    assert (CJ: X m n j < 256) by apply getmem_bound.
    rewrite getmem_noverlap by (intros [i0 [j0 [I0 [J0 E0]]]]; mlia).
    destruct (N.eq_dec (X m n j) c) as [EC|NC].
    + exists (1 + L). split.
      * rewrite EC. replace (B ⊕ (64 + 8 * c)) with ((64 + B + c * 8) mod 2^64) by (f_equal; lia).
        rewrite getmem_mod_l, getmem_setmem by lia. apply N.mod_small. change (2^(8*8)) with (2^64). lia.
      * split. lia. split. lia. split. replace (1 + L - 1) with L by lia. fold c. symmetry. exact EC.
        intros j' J1 J2. lia.
    + rewrite getmem_noverlap by (intros [i0 [j0 [I0 [J0 E0]]]]; mlia).
      assert (JL: j < L) by (destruct (N.eq_dec j L) as [->|NE]; [fold c in NC; contradiction | lia]).
      destruct (T2 j JL) as [s0 (S1 & S2 & S3 & S4 & S5)]. exists s0. split. exact S1.
      split. exact S2. split. lia. split. exact S4.
      intros j' J1 J2. destruct (N.eq_dec j' L) as [->|NE]. fold c. intro E. apply NC. rewrite <- E. reflexivity.
      apply S5; lia.
Qed.

(* a store into the locals (below the saved registers) keeps the frame and the slots *)
Lemma frame_local_store: forall s0 m M a len v, s0 R_RSP < 2^64 -> 0 < len -> len <= 16 ->
  msub 64 a (BASE (s0 R_RSP)) + len <= 0x848 ->
  stack_frame m M (s0 R_RSP) FR -> slots s0 M ->
  stack_frame m (setmem 64 LittleE len M a v) (s0 R_RSP) FR /\ slots s0 (setmem 64 LittleE len M a v).
Proof.
  intros s0 m M a len v RB L0 L16 A SF SL. unfold BASE, FR in *. split.
  - intros b B. rewrite byte_setmem_cases by lia.
    destruct (N.ltb_spec (msub 64 b a) len) as [H|H]. exfalso. unfold msub in *. mlia.
    apply SF, B.
  - destruct SL as (S1 & S2 & S3 & S4 & S5 & S6).
    unfold slots. rewrite !getmem_noverlap by (intros [i0 [j0 [I0 [J0 E0]]]]; unfold msub in *; mlia).
    repeat split; assumption.
Qed.

(* the epilogue's six pops read the slots *)
Lemma slot_pop: forall (M:memory) rsp o k, rsp < 2^64 -> o + k = 2168 -> M Ⓠ[o + BASE rsp] = M Ⓠ[rsp ⊖ k].
Proof.
  intros M rsp o k RB E. unfold BASE. rewrite <- getmem_mod_l. symmetry. rewrite <- getmem_mod_l. f_equal. mlia.
Qed.

Lemma epi_rsp: forall rsp, rsp < 2^64 -> 2168 ⊕ BASE rsp = rsp.
Proof. intros rsp RB. unfold BASE. mlia. Qed.

(* a minimal period of x[i..l) is at most l - i *)
Lemma minper_le: forall x l i p, i < l -> (forall d, 0 < d -> d < p -> ~ periodic_on x d i l) -> p + i <= l.
Proof.
  intros x l i p IL MIN. destruct (N.le_gt_cases (p + i) l) as [H|H]. exact H. exfalso.
  apply (MIN (l - i)). lia. lia. intros t T1 T2. lia.
Qed.

Ltac epi_cs RB SL :=
  let S1 := fresh "S" in let S2 := fresh "S" in let S3 := fresh "S" in
  let S4 := fresh "S" in let S5 := fresh "S" in let S6 := fresh "S" in
  destruct SL as (S1 & S2 & S3 & S4 & S5 & S6);
  unfold callee_saved_eq; cb_reg;
  rewrite (slot_pop _ _ 2120 48 RB eq_refl), (slot_pop _ _ 2128 40 RB eq_refl), (slot_pop _ _ 2136 32 RB eq_refl),
          (slot_pop _ _ 2144 24 RB eq_refl), (slot_pop _ _ 2152 16 RB eq_refl), (slot_pop _ _ 2160 8 RB eq_refl);
  repeat split; assumption.

Ltac novl := intros [?i0 [?j0 [?I0 [?J0 ?E0]]]]; unfold BASE, FR in *; mlia.

Ltac pr := idtac "=================="; repeat match goal with H: ?T |- _ => idtac H ":" T; revert H end; match goal with |- ?G => idtac G end.


Definition PRE_AT (s0:store) (m:memory) (h n Lh Ln a:N) (s:store) :=
  match tw_invs s0 m h n Lh Ln ((Addr a, s)::nil) with Some P => P | None => False end.

