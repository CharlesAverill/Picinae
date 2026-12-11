(* crc32c -- Compute the CRC-32C (Castagnoli) of a buffer with the generic table method
   (Linux 6.18.67, lib/crc/crc32-main.c, x86_64)

   SEMANTICS
   ---------
   Compute the CRC-32C (Castagnoli) of a buffer with the generic table method. crc32c(crc,
   p, len) folds crc = (crc >> 8) ^ crc32ctable_le[(crc & 255) ^ byte] over the len bytes
   (crc32c_base, lib/crc/crc32-main.c:51, reached from crc32c at :84; kdoc
   include/linux/crc32.h:62). On x86 crc32c_arch (lib/crc/x86/crc32.h:39) first tests the
   have_crc32 static key. In the linked vmlinux, before boot-time patching, that jump goes
   to the table loop, so the SSE4.2 crc32 instruction paths are unreachable in the analysed
   image and the lifter drops them.

   SPECIFICATION (see ../POSTCONDITIONS.md, "crc32c")
   --------------------------------------------
   RAX = crcc m c p len at the RET, where c = crc mod 2^32 and crcc is the byte-wise fold
   above (32-bit) with the table read from memory at crc32ctable_le = 0xffffffff8205a380
   (u32 entries). The table contents are not fixed by the spec.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol crc32c at 0xffffffff81627a80 (272 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_crc32c_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: EDI = crc, RSI = p, RDX = len, RSP = rsp, R13/R12/RBP = a/b/d, memory m.
   Preconditions: neither [p, p+len) nor the 1024-byte table overlaps the 24-byte push area
   [rsp-24, rsp). Output: RAX as above and RSP = rsp at the RET 0xffffffff81627b1a. Only the
   24 bytes below rsp are written.
   Proof:
     Invariant at the loop 0xffffffff81627aee: memory = M3 m rsp a b d (the three pushes),
     RSP = rsp - 32, RCX = p + len, R12 = p + k, k < len, RBP = crcc .. k, c < 2^32.
   crc32c_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_crc32c_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan.
Open Scope N.

Theorem crc32c_nwc: forall s2 s1, lk_crc32c_amd64 s1 = lk_crc32c_amd64 s2.
Proof. reflexivity. Qed.

Theorem crc32c_welltyped: welltyped_prog x64typctx lk_crc32c_amd64.
Proof. exact welltyped. Qed.

Definition c_tab := 0xffffffff8205a380.

(* crc = (crc >> 8) ^ crc32table_le[(crc ^ byte) & 0xff] over the first k bytes at p *)
Fixpoint crcc (m:memory) (c p:N) (k:nat) : N :=
  match k with
  | O => c
  | S k' => let c' := crcc m c p k' in
            N.lxor (c' >> 8) (m Ⓓ[c_tab + 4 * (N.lxor c' (m Ⓑ[p + N.of_nat k']) .& 255)])
  end.

(* the three callee-saved pushes *)
Definition M3 (m:memory) rsp a b d := m [Ⓠ rsp ⊖ 8 := a] [Ⓠ rsp ⊖ 16 := b] [Ⓠ rsp ⊖ 24 := d].

Lemma crcc_succ: forall m c p k, crcc m c p (N.to_nat (k+1)) =
  N.lxor (crcc m c p (N.to_nat k) >> 8)
         (m Ⓓ[c_tab + 4 * (N.lxor (crcc m c p (N.to_nat k)) (m Ⓑ[p + k]) .& 255)]).
Proof. intros. rewrite N.add_1_r, N2Nat.inj_succ. cbn [crcc]. rewrite N2Nat.id. reflexivity. Qed.

Lemma crcc_lt: forall m c p k, c < 2^32 -> crcc m c p k < 2^32.
Proof.
  intros m c p k C. induction k as [|k IH]. exact C. cbn [crcc].
  apply lxor_bound; [|apply getmem_bound].
  rewrite N.shiftr_div_pow2. apply (N.le_lt_trans _ (crcc m c p k)); [apply N.div_le_upper_bound; lia|exact IH].
Qed.

Lemma nov3: forall p n A k L o len x, ~ overlap 64 p n A 24 -> k + L <= n -> o + len <= 24 ->
  x mod 2^64 = (A + o) mod 2^64 -> ~ overlap 64 (p + k) L x len.
Proof.
  intros p n A k L o len x NO KL OL X [i [j [I [J E]]]]. apply NO. exists (k+i), (o+j). split. lia. split. lia.
  rewrite N.add_assoc, E, <- N.add_mod_idemp_l, X, N.add_mod_idemp_l by discriminate. f_equal. lia.
Qed.

Lemma stk_mod: forall rsp o j, o <= 24 -> j = 24 - o -> (rsp ⊖ j) mod 2^64 = (rsp ⊖ 24 + o) mod 2^64.
Proof.
  intros rsp o j O ->. unfold msub. rewrite (N.mod_small (24-o)), (N.mod_small 24) by (change (2^64) with 18446744073709551616; lia).
  rewrite N.mod_mod, N.add_mod_idemp_l by discriminate. f_equal. change (2^64) with 18446744073709551616. lia.
Qed.

Lemma M3_read: forall m rsp a b d q n k L, ~ overlap 64 q n (rsp ⊖ 24) 24 -> k + L <= n ->
  getmem 64 LittleE L (M3 m rsp a b d) (q + k) = getmem 64 LittleE L m (q + k).
Proof.
  intros. unfold M3. rewrite !getmem_noverlap. reflexivity.
  all: first [ solve [apply (nov3 q n (rsp ⊖ 24) k L 0 8); try assumption; try lia; apply stk_mod; lia]
             | solve [apply (nov3 q n (rsp ⊖ 24) k L 8 8); try assumption; try lia; apply stk_mod; lia]
             | solve [apply (nov3 q n (rsp ⊖ 24) k L 16 8); try assumption; try lia; apply stk_mod; lia] ].
Qed.

Lemma c_addr: forall m rsp a b d y, ~ overlap 64 c_tab 1024 (rsp ⊖ 24) 24 -> y < 2^8 ->
  M3 m rsp a b d Ⓓ[y * 4 ⊖ 2113559680] = m Ⓓ[c_tab + 4 * y].
Proof.
  intros m rsp a b d y NO Y.
  rewrite <- getmem_mod_l, <- (getmem_mod_l _ _ _ _ (c_tab + 4*y)).
  replace ((y * 4 ⊖ 2113559680) mod 2^64) with ((c_tab + 4*y) mod 2^64).
  rewrite !getmem_mod_l. apply (M3_read m rsp a b d c_tab 1024 (4*y) 4). exact NO.
  change (2^8) with 256 in Y. lia.
  unfold msub, c_tab. change (2113559680 mod 2^64) with 2113559680. rewrite N.mod_mod by discriminate.
  f_equal. change (2^64) with 18446744073709551616. change (2^8) with 256 in Y. lia.
Qed.

Lemma land255: forall x, x .& 255 = x mod 2^8.
Proof. intro. change 255 with (N.ones 8). apply N.land_ones. Qed.


Definition crc32c_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81627b1a => true
  | _ => false
  end | _ => false end.

Definition crc32c_invs (m c p n rsp a b d:N) (t:trace) :=
  match t with (Addr x,s)::_ => match x with
  | 0xffffffff81627a80 => Some (s V_MEM64 = m /\ s R_RDI mod 2^32 = c /\ s R_RSI = p /\ s R_RDX = n /\ s R_RSP = rsp /\
       s R_R13 = a /\ s R_R12 = b /\ s R_RBP = d)
  | 0xffffffff81627aee => Some (s V_MEM64 = M3 m rsp a b d /\ s R_RSP = rsp ⊖ 32 /\ s R_RCX = p ⊕ n /\ n < 2^64 /\
       rsp < 2^64 /\ c < 2^32 /\
       exists k, k < n /\ s R_R12 = p ⊕ k /\ s R_RBP = crcc m c p (N.to_nat k))
  | 0xffffffff81627b1a => Some (s R_RAX = crcc m c p (N.to_nat n) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.


Theorem crc32c_correct_lift:
  forall s t s' x' m c p n rsp a b d
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627a80,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (C: s R_RDI mod 2^32 = c) (P: s R_RSI = p) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp)
         (R13: s R_R13 = a) (R12: s R_R12 = b) (RBP: s R_RBP = d)
         (NOP: ~ overlap 64 p n (rsp ⊖ 24) 24) (NOT: ~ overlap 64 c_tab 1024 (rsp ⊖ 24) 24),
  satisfies_all lk_crc32c_amd64 (crc32c_invs m c p n rsp a b d) crc32c_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 NOP NOT. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [C [P [Hn [RSP [R13 [R12 RBP]]]]]]].
    assert (NB: n < 2^64) by (rewrite <- Hn; apply MDL1 with (v:=R_RDX); reflexivity).
    assert (PB: p < 2^64) by (rewrite <- P; apply MDL1 with (v:=R_RSI); reflexivity).
    assert (RB: rsp < 2^64) by (rewrite <- RSP; apply MDL1 with (v:=R_RSP); reflexivity).
    assert (CB: c < 2^32) by (rewrite <- C; apply N.mod_lt; discriminate).
    repeat x64_step; scan_subst.
    all: try (split; [|reflexivity]; apply N.eqb_eq in BC; subst n; cbn [crcc N.to_nat]; exact C).
    all: split; [unfold M3; reflexivity|]. all: scan_refl. all: try (split; [assumption|]). all: try (split; [assumption|]). all: try (split; [assumption|]).
    all: exists 0; split; [apply N.eqb_neq in BC; lia|]. all: split; [apply scan_add0; assumption|]. all: exact C. }
  { destruct PRE as [MEM [RSP [DX [NB [RB [CB [k [KN [BP R12]]]]]]]]].
    repeat x64_step; scan_subst.
    all: rewrite (N.mod_small (crcc _ _ _ _)) by (apply crcc_lt; exact CB).
    all: rewrite (M3_read m rsp a b d p n k 1) by (assumption || lia).
    all: rewrite (N.lxor_comm (m Ⓑ[p + k])).
    all: rewrite c_addr by (assumption || (apply N.mod_lt; discriminate)).
    - assert (K1: k + 1 = n) by (rewrite N.add_comm, N.mod_small in BC by lia; apply N.eqb_eq in BC; lia).
      rewrite <- K1, crcc_succ, land255. split. reflexivity. first [reflexivity | apply N.mod_small, RB].
    - assert (K1: k + 1 <> n) by (intro E; apply N.eqb_neq in BC; apply BC; rewrite N.mod_small by lia; lia).
      scan_refl. try (split; [assumption|]). try (split; [assumption|]). try (split; [assumption|]).
      exists (k+1). split. lia. split. apply scan_addr1.
      rewrite crcc_succ, land255. reflexivity. }
Qed.


Theorem crc32c_correct:
  forall prog (SUB: lk_crc32c_amd64 ⊆2 prog)
         s t s' x' m c p n rsp a b d
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627a80,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (C: s R_RDI mod 2^32 = c) (P: s R_RSI = p) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp)
         (R13: s R_R13 = a) (R12: s R_R12 = b) (RBP: s R_RBP = d)
         (NOP: ~ overlap 64 p n (rsp ⊖ 24) 24) (NOT: ~ overlap 64 c_tab 1024 (rsp ⊖ 24) 24),
  satisfies_all prog (crc32c_invs m c p n rsp a b d) crc32c_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_crc32c_amd64 crc32c_invs crc32c_correct_lift. Qed.
