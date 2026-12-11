(* crc32_le -- Compute the little-endian (LSB-first) IEEE CRC-32 of a buffer with the generic table method
   (Linux 6.18.67, lib/crc/crc32-main.c, x86_64)

   SEMANTICS
   ---------
   Compute the little-endian (LSB-first) IEEE CRC-32 of a buffer with the generic table
   method. crc32_le(crc, p, len) folds crc = (crc >> 8) ^ crc32table_le[(crc & 255) ^ byte]
   over the len bytes (crc32_le_base, lib/crc/crc32-main.c:35, reached from crc32_le at :72;
   kdoc include/linux/crc32.h:9). On x86 the function first tests the have_pclmulqdq static
   key (lib/crc/x86/crc32.h:18). In the linked vmlinux, before boot-time patching, that jump
   goes to the table loop for every len, so the PCLMULQDQ path is unreachable in the
   analysed image and the lifter drops it.

   SPECIFICATION (see ../POSTCONDITIONS.md, "crc32_le")
   ----------------------------------------------
   RAX = crcle m c p len at the RET, where c = crc mod 2^32 and crcle is the byte-wise fold
   above (32-bit) with the table read from memory at crc32table_le = 0xffffffff8205ab80 (u32
   entries). The table contents are not fixed by the spec. (crc ^ b) & 255 is used for the
   index, which equals (crc & 255) ^ b.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol crc32_le at 0xffffffff816279f0 (142 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_crc32_le_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: EDI = crc, RSI = p, RDX = len, RSP = rsp, R13/R12/RBP = a/b/d, memory m.
   Preconditions: neither [p, p+len) nor the 1024-byte table overlaps the 24-byte push area
   [rsp-24, rsp). Output: RAX as above and RSP = rsp at both RETs (0xffffffff81627a3e for
   len = 0, 0xffffffff81627a77). Only the 24 bytes below rsp are written.
   Proof:
     Invariant at the loop 0xffffffff81627a4d: memory = M3 m rsp a b d (the three pushes),
     RSP = rsp - 24, RDX = p + len, RBP = p + k, k < len, R12 = crcle .. k, c < 2^32.
   crc32_le_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_crc32_le_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_scan.
Open Scope N.

Theorem crc32_le_nwc: forall s2 s1, lk_crc32_le_amd64 s1 = lk_crc32_le_amd64 s2.
Proof. reflexivity. Qed.

Theorem crc32_le_welltyped: welltyped_prog x64typctx lk_crc32_le_amd64.
Proof. exact welltyped. Qed.

Definition le_tab := 0xffffffff8205ab80.

(* crc = (crc >> 8) ^ crc32table_le[(crc ^ byte) & 0xff] over the first k bytes at p *)
Fixpoint crcle (m:memory) (c p:N) (k:nat) : N :=
  match k with
  | O => c
  | S k' => let c' := crcle m c p k' in
            N.lxor (c' >> 8) (m Ⓓ[le_tab + 4 * (N.lxor c' (m Ⓑ[p + N.of_nat k']) .& 255)])
  end.

(* the three callee-saved pushes *)
Definition M3 (m:memory) rsp a b d := m [Ⓠ rsp ⊖ 8 := a] [Ⓠ rsp ⊖ 16 := b] [Ⓠ rsp ⊖ 24 := d].

Lemma crcle_succ: forall m c p k, crcle m c p (N.to_nat (k+1)) =
  N.lxor (crcle m c p (N.to_nat k) >> 8)
         (m Ⓓ[le_tab + 4 * (N.lxor (crcle m c p (N.to_nat k)) (m Ⓑ[p + k]) .& 255)]).
Proof. intros. rewrite N.add_1_r, N2Nat.inj_succ. cbn [crcle]. rewrite N2Nat.id. reflexivity. Qed.

Lemma crcle_lt: forall m c p k, c < 2^32 -> crcle m c p k < 2^32.
Proof.
  intros m c p k C. induction k as [|k IH]. exact C. cbn [crcle].
  apply lxor_bound; [|apply getmem_bound].
  rewrite N.shiftr_div_pow2. apply (N.le_lt_trans _ (crcle m c p k)); [apply N.div_le_upper_bound; lia|exact IH].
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

Lemma le_addr: forall m rsp a b d y, ~ overlap 64 le_tab 1024 (rsp ⊖ 24) 24 -> y < 2^8 ->
  M3 m rsp a b d Ⓓ[y * 4 ⊖ 2113557632] = m Ⓓ[le_tab + 4 * y].
Proof.
  intros m rsp a b d y NO Y.
  rewrite <- getmem_mod_l, <- (getmem_mod_l _ _ _ _ (le_tab + 4*y)).
  replace ((y * 4 ⊖ 2113557632) mod 2^64) with ((le_tab + 4*y) mod 2^64).
  rewrite !getmem_mod_l. apply (M3_read m rsp a b d le_tab 1024 (4*y) 4). exact NO.
  change (2^8) with 256 in Y. lia.
  unfold msub, le_tab. change (2113557632 mod 2^64) with 2113557632. rewrite N.mod_mod by discriminate.
  f_equal. change (2^64) with 18446744073709551616. change (2^8) with 256 in Y. lia.
Qed.

Lemma land255: forall x, x .& 255 = x mod 2^8.
Proof. intro. change 255 with (N.ones 8). apply N.land_ones. Qed.

Definition crc32_le_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81627a3e | 0xffffffff81627a77 => true
  | _ => false
  end | _ => false end.

Definition crc32_le_invs (m c p n rsp a b d:N) (t:trace) :=
  match t with (Addr x,s)::_ => match x with
  | 0xffffffff816279f0 => Some (s V_MEM64 = m /\ s R_RDI mod 2^32 = c /\ s R_RSI = p /\ s R_RDX = n /\ s R_RSP = rsp /\
       s R_R13 = a /\ s R_R12 = b /\ s R_RBP = d)
  | 0xffffffff81627a4d => Some (s V_MEM64 = M3 m rsp a b d /\ s R_RSP = rsp ⊖ 24 /\ s R_RDX = p ⊕ n /\ n < 2^64 /\
       rsp < 2^64 /\ c < 2^32 /\
       exists k, k < n /\ s R_RBP = p ⊕ k /\ s R_R12 = crcle m c p (N.to_nat k))
  | 0xffffffff81627a3e | 0xffffffff81627a77 => Some (s R_RAX = crcle m c p (N.to_nat n) /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.


Theorem crc32_le_correct_lift:
  forall s t s' x' m c p n rsp a b d
         (ENTRY: startof t (x',s') = (Addr 0xffffffff816279f0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (C: s R_RDI mod 2^32 = c) (P: s R_RSI = p) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp)
         (R13: s R_R13 = a) (R12: s R_R12 = b) (RBP: s R_RBP = d)
         (NOP: ~ overlap 64 p n (rsp ⊖ 24) 24) (NOT: ~ overlap 64 le_tab 1024 (rsp ⊖ 24) 24),
  satisfies_all lk_crc32_le_amd64 (crc32_le_invs m c p n rsp a b d) crc32_le_exit ((x',s')::t).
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
    all: try (split; [|reflexivity]; apply N.eqb_eq in BC0; subst n; cbn [crcle N.to_nat]; exact C).
    all: split; [unfold M3; reflexivity|]. all: scan_refl. all: try (split; [assumption|]). all: try (split; [assumption|]). all: try (split; [assumption|]).
    all: exists 0; split; [apply N.eqb_neq in BC0; lia|]. all: split; [apply scan_add0; assumption|]. all: exact C. }
  { destruct PRE as [MEM [RSP [DX [NB [RB [CB [k [KN [BP R12]]]]]]]]].
    repeat x64_step; scan_subst.
    all: rewrite (N.mod_small (crcle _ _ _ _)) by (apply crcle_lt; exact CB).
    all: rewrite (M3_read m rsp a b d p n k 1) by (assumption || lia).
    all: rewrite le_addr by (assumption || (apply N.mod_lt; discriminate)).
    - assert (K1: k + 1 = n) by (rewrite N.add_comm, N.mod_small in BC by lia; apply N.eqb_eq in BC; lia).
      rewrite <- K1, crcle_succ, land255. split. reflexivity. first [reflexivity | apply N.mod_small, RB].
    - assert (K1: k + 1 <> n) by (intro E; apply N.eqb_neq in BC; apply BC; rewrite N.mod_small by lia; lia).
      scan_refl. try (split; [assumption|]). try (split; [assumption|]). try (split; [assumption|]).
      exists (k+1). split. lia. split. apply scan_addr1.
      rewrite crcle_succ, land255. reflexivity. }
Qed.

Theorem crc32_le_correct:
  forall prog (SUB: lk_crc32_le_amd64 ⊆2 prog)
         s t s' x' m c p n rsp a b d
         (ENTRY: startof t (x',s') = (Addr 0xffffffff816279f0,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (C: s R_RDI mod 2^32 = c) (P: s R_RSI = p) (Hn: s R_RDX = n) (RSP: s R_RSP = rsp)
         (R13: s R_R13 = a) (R12: s R_R12 = b) (RBP: s R_RBP = d)
         (NOP: ~ overlap 64 p n (rsp ⊖ 24) 24) (NOT: ~ overlap 64 le_tab 1024 (rsp ⊖ 24) 24),
  satisfies_all prog (crc32_le_invs m c p n rsp a b d) crc32_le_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_crc32_le_amd64 crc32_le_invs crc32_le_correct_lift. Qed.
