(* memcpy -- invariants and copy lemmas for memcpy_proof.v (musl x86_64; see there for the semantics,
   specification, provenance and input/output specification).  Written by Claude Opus 5.5
   (claude-opus-5-5) and checked by Rocq. *)

Require Import Picinae_amd64.
Require Import CoqEtTu.lib.x64_prog_subset.
Require Import CoqEtTu.programs.memcpy_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
Require Import CoqEtTu.lib.x64_common CoqEtTu.lib.x64_abi CoqEtTu.lib.x64_memcpy_sets
               CoqEtTu.lib.x64_bitrefl.
Open Scope N.

Definition cp (m M d s k:N) := cpy m M d s (fun i => i < k).

Definition memcpy_ok (d s n rsp:N) :=
  nov d s n /\ ~ overlap 64 d n (rsp ⊖ 16) 16 /\ ~ overlap 64 s n (rsp ⊖ 16) 16 /\ n < 2^63.

Definition memcpy_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x123baa | 0x123c6e => true
  | _ => false end | _ => false end.

Definition memcpy_post (s0:store) (m d s n:N) (st:store) :=
  st R_RAX = d /\ (forall i, i < n -> st V_MEM64 Ⓑ[d ⊕ i] = m Ⓑ[s ⊕ i]) /\
  (forall b, ~ (msub 64 b d < n) -> 16 <= msub 64 b (s0 R_RSP ⊖ 16) -> st V_MEM64 Ⓑ[b] = m Ⓑ[b]) /\
  st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

(* before any push *)
Definition st0 (s0:store) (m d s n k:N) (st:store) :=
  k <= n /\ cp m (st V_MEM64) d s k /\ st R_R8 = d /\ st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st.

(* after PUSH R14; PUSH RBX *)
Definition pushed (s0:store) (m:N) := m [Ⓠs0 R_RSP ⊖ 8 := s0 R_R14] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBX].
Definition st2 (s0:store) (m d s n k:N) (st:store) :=
  k <= n /\ cp (pushed s0 m) (st V_MEM64) d s k /\ st R_R8 = d /\ st R_RSP = s0 R_RSP ⊖ 16 /\
  st R_RBP = s0 R_RBP /\ st R_R12 = s0 R_R12 /\ st R_R13 = s0 R_R13 /\ st R_R15 = s0 R_R15.

(* loop that copies at offset o from the 4-aligned source position k0 *)
Definition shloop (o:N) (s0:store) (m d s n:N) (st:store) :=
  exists k0 q j, st2 s0 m d s n (k0 + o + j) st /\ j <= q /\ k0 + q + 4 <= n /\ n < k0 + q + 20 /\
    q mod 16 = 0 /\ j mod 16 = 0 /\
    st R_RAX = s ⊕ (k0 + o + j) /\ st R_RDX = d ⊕ (k0 + o + j) /\ st R_RCX = s ⊕ (k0 + o + q) /\
    st R_R10 = q /\ st R_RBX = s ⊕ (k0 + o) /\ st R_R11 = d ⊕ (k0 + o) /\ st R_R14 = n - k0 - o /\
    st R_YMM1 mod 2^32 = (pushed s0 m) Ⓓ[s ⊕ (k0 + j)].

(* in the middle of a shift-merge iteration, after the shuffles: XMM0 and XMM2 hold the 16 source bytes
   at k0+j and at k0+j+4 *)
Definition shmid (o:N) (s0:store) (m d s n:N) (st:store) :=
  exists k0 q j, st2 s0 m d s n (k0 + o + j) st /\ j + 16 <= q /\ k0 + q + 4 <= n /\ n < k0 + q + 20 /\
    q mod 16 = 0 /\ j mod 16 = 0 /\
    st R_RAX = s ⊕ (k0 + o + j + 16) /\ st R_RDX = d ⊕ (k0 + o + j + 16) /\ st R_RCX = s ⊕ (k0 + o + q) /\
    st R_R10 = q /\ st R_RBX = s ⊕ (k0 + o) /\ st R_R11 = d ⊕ (k0 + o) /\ st R_R14 = n - k0 - o /\
    st R_YMM1 mod 2^32 = (pushed s0 m) Ⓓ[s ⊕ (k0 + j + 16)] /\
    st R_YMM0 mod 2^128 = (pushed s0 m) Ⓧ[s ⊕ (k0 + j)] /\ st R_YMM2 mod 2^128 = (pushed s0 m) Ⓧ[s ⊕ (k0 + j + 4)].

Definition memcpy_invs (s0:store) (m d s n:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0x123a40 => Some (st V_MEM64 = m /\ st R_RDI = d /\ st R_RSI = s /\ st R_RDX = n /\ st R_DF = 0 /\
                      st R_RSP = s0 R_RSP /\ callee_saved_eq s0 st)
  (* byte loop until s is aligned *)
  | 0x123a65 => Some (exists k, st0 s0 m d s n k st /\ st R_RDI = d ⊕ k /\ st R_RSI = s ⊕ k /\ st R_R9 = n - k /\
                      st R_DF = 0)
  (* 16-byte loop *)
  | 0x123b50 => Some (exists k0 q j, st0 s0 m d s n (k0 + j) st /\ j <= q /\ k0 + q <= n /\ n < k0 + q + 16 /\
                      q mod 16 = 0 /\ j mod 16 = 0 /\
                      st R_RDI = d ⊕ (k0 + j) /\ st R_RSI = s ⊕ (k0 + j) /\ st R_RAX = s ⊕ k0 /\ st R_RCX = d ⊕ k0 /\
                      st R_R10 = q /\ st R_RDX = s ⊕ (k0 + q) /\ st R_R9 = n - k0)
  (* its 8/4/2/1 tail *)
  | 0x123b77 => Some (exists k r, st0 s0 m d s n k st /\ st R_RAX = s ⊕ k /\ st R_RDX = d ⊕ k /\ st R_RCX = r /\
                      r < 16 /\ n - k = r mod 8)
  | 0x123b89 => Some (exists k r, st0 s0 m d s n k st /\ st R_RAX = s ⊕ k /\ st R_RDX = d ⊕ k /\ st R_RCX = r /\
                      r < 16 /\ n - k = r mod 4)
  | 0x123b9d => Some (exists k r, st0 s0 m d s n k st /\ st R_RAX = s ⊕ k /\ st R_RDX = d ⊕ k /\ st R_RCX = r /\
                      r < 16 /\ n - k = r mod 2)
  | 0x123ba7 => Some (st0 s0 m d s n n st)
  (* shift-merge loops *)
  | 0x123bf1 => Some (shloop 3 s0 m d s n st)
  | 0x123cf1 => Some (shloop 2 s0 m d s n st)
  | 0x123d71 => Some (shloop 1 s0 m d s n st)
  | 0x123bdf => Some (shmid 3 s0 m d s n st)
  | 0x123cdf => Some (shmid 2 s0 m d s n st)
  | 0x123d5f => Some (shmid 1 s0 m d s n st)
  (* 16/8/4/2/1 tail with the stack frame *)
  | 0x123c04 => Some (exists k, st2 s0 m d s n k st /\ st R_RSI = s ⊕ k /\ st R_RDI = d ⊕ k /\ st R_R9 = n - k /\ n - k < 32)
  | 0x123c1d => Some (exists k r, st2 s0 m d s n k st /\ st R_RSI = s ⊕ k /\ st R_RAX = d ⊕ k /\ st R_R9 = r /\
                      r < 32 /\ n - k = r mod 16)
  | 0x123c35 => Some (exists k r, st2 s0 m d s n k st /\ st R_RSI = s ⊕ k /\ st R_RDI = d ⊕ k /\ st R_R9 = r /\
                      r < 32 /\ n - k = r mod 8)
  | 0x123c48 => Some (exists k r, st2 s0 m d s n k st /\ st R_RSI = s ⊕ k /\ st R_RDI = d ⊕ k /\ st R_R9 = r /\
                      r < 32 /\ n - k = r mod 4)
  | 0x123c5d => Some (exists k r, st2 s0 m d s n k st /\ st R_RSI = s ⊕ k /\ st R_RDI = d ⊕ k /\ st R_R9 = r /\
                      r < 32 /\ n - k = r mod 2)
  | 0x123c68 => Some (st2 s0 m d s n n st)
  | 0x123baa | 0x123c6e => Some (memcpy_post s0 m d s n st)
  | _ => None
  end | _ => None end.

(* ---- facts ---- *)

Lemma cp_load: forall m1 M d s k n L a o, cp m1 M d s k -> k <= n -> nov d s n -> o + L <= n ->
  a mod 2^64 = (s + o) mod 2^64 -> getmem 64 LittleE L M a = getmem 64 LittleE L m1 a.
Proof.
  intros m1 M d s k n L a o CP KN NOV OL A.
  apply (cpy_load m1 M d s (fun i => i < k) n o L a CP); [intros i I; lia | exact NOV | exact OL | exact A].
Qed.

(* a store of L source bytes, loaded from an earlier copy state M0 *)
Lemma cp_step: forall m1 M0 M d s k0 k k' n L a sa v,
  cp m1 M0 d s k0 -> k0 <= n -> cp m1 M d s k -> nov d s n -> n < 2^63 -> 0 < L -> k' = k + L -> k' <= n ->
  a mod 2^64 = (d + k) mod 2^64 -> sa mod 2^64 = (s + k) mod 2^64 -> v = getmem 64 LittleE L M0 sa ->
  cp m1 (setmem 64 LittleE L M a v) d s k'.
Proof.
  intros m1 M0 M d s k0 k k' n L a sa v CP0 K0 CP NOV NB L0 -> KN A SA ->.
  rewrite (cp_load m1 M0 d s k0 n L sa k CP0 K0 NOV KN SA).
  apply (cpy_equiv _ _ _ _ (fun i => i < k \/ k <= i < k + L)). intro i. lia.
  change (2^63) with 9223372036854775808 in NB.
  apply cpy_store; [exact CP | | exact L0 | | exact A | exact SA];
    change (2^64) with 18446744073709551616; intros; lia.
Qed.

Lemma cp_0: forall m d s, cp m m d s 0.
Proof. intros. split. intros i I. lia. reflexivity. Qed.

(* identical stores on both sides, away from the two areas *)
Lemma cp_push: forall m M d s k n a v, cp m M d s k -> k <= n ->
  (forall i, i < n -> 8 <= msub 64 (d ⊕ i) a) -> (forall i, i < n -> 8 <= msub 64 (s ⊕ i) a) ->
  cp (m [Ⓠa := v]) (M [Ⓠa := v]) d s k.
Proof.
  intros m M d s k n a v [C F] KN ND NS. split.
  - intros i I. rewrite !byte_setmem_cases by (discriminate || reflexivity).
    rewrite (proj2 (N.ltb_ge _ _) (ND i ltac:(lia))), (proj2 (N.ltb_ge _ _) (NS i ltac:(lia))). apply C, I.
  - intros b B. rewrite !byte_setmem_cases by (discriminate || reflexivity).
    destruct (msub 64 b a <? 8). reflexivity. apply F, B.
Qed.

Lemma out_slot: forall x n rsp i k, ~ overlap 64 x n (rsp ⊖ 16) 16 -> i < n -> (k = 8 \/ k = 16) ->
  8 <= msub 64 (x ⊕ i) (rsp ⊖ k).
Proof.
  intros x n rsp i k NOV I K. destruct (N.le_gt_cases 8 (msub 64 (x ⊕ i) (rsp ⊖ k))) as [H|H]. exact H.
  exfalso. apply NOV. exists i, (16 - k + msub 64 (x ⊕ i) (rsp ⊖ k)). split. exact I. split. lia.
  clear NOV. unfold msub in *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

Lemma cp_pushed: forall s0 m M d s k n, cp m M d s k -> k <= n ->
  ~ overlap 64 d n (s0 R_RSP ⊖ 16) 16 -> ~ overlap 64 s n (s0 R_RSP ⊖ 16) 16 ->
  cp (pushed s0 m) (M [Ⓠs0 R_RSP ⊖ 8 := s0 R_R14] [Ⓠs0 R_RSP ⊖ 16 := s0 R_RBX]) d s k.
Proof.
  intros s0 m M d s k n CP KN ND NS. unfold pushed.
  apply cp_push with (n:=n); [apply cp_push with (n:=n); [exact CP | exact KN | |] | exact KN | |];
    intros i I; apply out_slot with (n:=n); auto.
Qed.

(* pieces of a 20-byte block *)
Lemma block20: forall (M:memory) a i L, i + L <= 20 ->
  getmem 64 LittleE L M (a + i) = (getmem 64 LittleE 20 M a >> (8 * i)) mod 2^(8 * L).
Proof.
  intros M a i L IL. apply N.bits_inj. intro b.
  destruct (N.lt_ge_cases b (8 * L)) as [B|B].
  - rewrite N.mod_pow2_bits_low, N.shiftr_spec' by exact B. rewrite !getmem_spec.
    replace (b <? L * 8) with true by (symmetry; apply N.ltb_lt; lia).
    replace (b + 8 * i <? 20 * 8) with true by (symmetry; apply N.ltb_lt; lia).
    cbn [andb]. f_equal. change (2^64*8) with 147573952589676412928. lia.
  - rewrite N.mod_pow2_bits_high by exact B. rewrite getmem_spec.
    replace (b <? L * 8) with false by (symmetry; apply N.ltb_ge; lia). reflexivity.
Qed.

Lemma split_low: forall y p w, y mod 2^w = p -> y = (y >> w << w) .| p mod 2^w.
Proof.
  intros y p w E. rewrite <- E, N.mod_mod by (apply N.pow_nonzero; discriminate).
  rewrite <- N.land_ones, <- N.ldiff_ones_r. symmetry. apply N.lor_ldiff_and.
Qed.

Lemma setmem16: forall (M:memory) a v v', v mod 2^128 = v' mod 2^128 -> M [Ⓧa := v] = M [Ⓧa := v'].
Proof. intros. rewrite <- (setmem_mod_r 64 LittleE 16 M a v), <- (setmem_mod_r 64 LittleE 16 M a v'). f_equal. assumption. Qed.

(* rewrite every load from a0 + k into a slice of the 20-byte block at a0 *)
Ltac shblock M a0 :=
  repeat match goal with |- context [getmem 64 LittleE ?L M (a0 + ?k)] =>
    rewrite (block20 M a0 k L) by (clear; lia) end;
  cbn [N.mul Pos.mul Pos.add Pos.succ].
Ltac reg := repeat first [rewrite update_updated | rewrite update_frame by discriminate].
Ltac sexact := match goal with H: ?T |- ?G => constr_eq T G; exact H end.
Ltac addr := try match goal with H: ?r = _ |- ?r = _ => rewrite H end; rewrite ?N.mod_mod by discriminate;
  match goal with |- ?a mod ?p = ?b mod ?q => apply (f_equal (fun x => x mod p)); clear; lia end.

