Require Import Picinae_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia.
Require Import amd64_common.
Open Scope N.

(* Shared definitions for the termios speed setters (cfsetospeed,
   cfsetispeed).  Written by Claude Opus 5.5 (claude-opus-5-5) and checked by
   Rocq.

   glibc's struct termios on Linux/x86-64: c_iflag at 0, c_oflag at 4,
   c_cflag at 8, c_lflag at 12, c_line at 16, c_cc[32] at 17, c_ispeed at 52,
   c_ospeed at 56.  CBAUD = 0x100f; ~CBAUD = 0xffffeff0.  IBAUD0 = 2^31 is a
   glibc-private c_iflag bit meaning "input speed follows output speed".

   glibc 2.44 copy (see repair/REPAIRS.md): errno_slot moved from 0x319e10
   to 0x317de8, and the section "glibc 2.44 compat setters" at the end is
   new (the 2.44 cfsetispeed/cfsetospeed compat entry points look the speed
   code up in a table of baud rates and store the rate in c_ispeed/c_ospeed).
   The 2.35 definitions above are kept unchanged. *)

Definition errno_slot := 0x317de8.
Definition einval (m:memory) (fs:N) := m [Ⓓ fs ⊕ m Ⓠ[errno_slot] := 22].

(* A speed the binary accepts: anything inside CBAUD (B0..B38400, and also
   0x1000 = BOTHER), or B57600..B4000000 (0x1001..0x100f). *)
Definition speed_ok (n:N) := n .& 0xffffeff0 = 0 \/ 0x1001 <= n <= 0x100f.

(* The lifted unsigned "speed - 0x1001 <= 14" test (JA not taken). *)
Lemma speed_range: forall b,
  ((msub 32 b 4097 <? 14) || (b mod 2^32 =? 4111)) = (4097 <=? b mod 2^32) && (b mod 2^32 <=? 4111).
Proof.
  intro b. unfold msub. rewrite <- N.add_mod_idemp_l by discriminate.
  pose proof (N.mod_lt b (2^32) ltac:(discriminate)).
  remember (b mod 2^32) as n. clear Heqn. change (2^32) with 4294967296 in *.
  change (4097 mod 4294967296) with 4097.
  destruct (N.ltb_spec n 4097).
  - rewrite N.mod_small by lia. destruct (N.ltb_spec (n + (4294967296 - 4097)) 14); [lia|].
    destruct (N.eqb_spec n 4111); [lia|]. destruct (N.leb_spec 4097 n); [lia|reflexivity].
  - replace (n + (4294967296 - 4097)) with ((n - 4097) + 1 * 4294967296) by lia.
    rewrite N.mod_add, N.mod_small by lia.
    destruct (N.ltb_spec (n - 4097) 14), (N.eqb_spec n 4111), (N.leb_spec n 4111); cbn; lia.
Qed.

Lemma mask_mod: forall b, b .& 0xffffeff0 = (b mod 2^32) .& 0xffffeff0.
Proof. intro. symmetry. apply land_mod32. reflexivity. Qed.

(* The stored c_cflag: (old & ~CBAUD) | speed, truncated to 32 bits. *)
Lemma cflag_mod: forall x b,
  (x .& 0xffffeff0 .| b) mod 2^32 = x .& 0xffffeff0 .| b mod 2^32.
Proof.
  intros x b. apply N.bits_inj. intro i. rewrite N.lor_spec.
  destruct (N.ltb_spec i 32).
  - rewrite !N.mod_pow2_bits_low by lia. apply N.lor_spec.
  - rewrite !N.mod_pow2_bits_high by lia. rewrite N.land_spec.
    rewrite (N.bits_above_log2 0xffffeff0 i), Bool.andb_false_r. reflexivity.
    replace (N.log2 0xffffeff0) with 31 by reflexivity. lia.
Qed.

(* The JA after "CMP speed-0x1001, 14", as lifted (CF | ZF). *)
Lemma ja_speed_not_taken: forall b,
  ((if msub 32 b 4097 <? 14 then 1 else 0) .| (if b mod 2^32 =? 4111 then 1 else 0)) .^ 1 = 0 ->
  4097 <= b mod 2^32 <= 4111.
Proof.
  intros b H. pose proof (speed_range b) as R.
  destruct (msub 32 b 4097 <? 14), (b mod 2^32 =? 4111); try discriminate H;
  symmetry in R; apply Bool.andb_true_iff in R; destruct R as [R1 R2];
  apply N.leb_le in R1, R2; lia.
Qed.

Lemma ja_speed_taken: forall b p,
  ((if msub 32 b 4097 <? 14 then 1 else 0) .| (if b mod 2^32 =? 4111 then 1 else 0)) .^ 1 = N.pos p ->
  ~ (4097 <= b mod 2^32 <= 4111).
Proof.
  intros b p H. pose proof (speed_range b) as R.
  destruct (msub 32 b 4097 <? 14), (b mod 2^32 =? 4111); try discriminate H.
  symmetry in R. apply Bool.andb_false_iff in R.
  destruct R as [R|R]; apply N.leb_gt in R; lia.
Qed.

(* Rewriting a dword store of the raw register into one of its low 32 bits. *)
Lemma setmem_dword: forall (m:memory) p v, m [Ⓓ p := v] = m [Ⓓ p := v mod 2^32].
Proof. intros. symmetry. apply (setmem_mod_r 64 LittleE 4). Qed.

(* ---- glibc 2.44 compat setters ---------------------------------------- *)

(* The 2.44 setters accept a code with no bits outside CBAUD and look it up
   in a 32-entry table of int baud rates at 0x2dde00 (index (code >> 12)*16 +
   (code & 15)); the entry -1 (for BOTHER = 0x1000) means "invalid". *)
Definition code_ok (n:N) := n .& 0xffffeff0 = 0.
Definition baud_index (n:N) := (n >> 12 << 4) .| n mod 16.
Definition baud_table_addr := 0x2dde00.
Definition baud_slot (n:N) := baud_table_addr + baud_index n * 4.

(* The table as it is in the lifted binary (read from the Ghidra project). *)
From Stdlib Require Import List Nnat.
Import ListNotations.
Definition baud_table : list N :=
  [0; 50; 75; 110; 134; 150; 200; 300; 600; 1200; 1800; 2400; 4800; 9600; 19200; 38400;
   0xffffffff; 57600; 115200; 230400; 460800; 500000; 576000; 921600; 1000000;
   1152000; 1500000; 2000000; 2500000; 3000000; 3500000; 4000000].

Definition baud_table_in (m:memory) :=
  forall i, i < 32 -> m Ⓓ[baud_table_addr + i * 4] = List.nth (N.to_nat i) baud_table 0.

(* The lifted "CMP EAX,-1; JZ" test on the table entry. *)
Lemma inc_wrap: forall x, x < 2^32 -> ((1 + x) mod 2^32 =? 0) = (x =? 0xffffffff).
Proof.
  intros x X. change (2^32) with 4294967296 in *.
  destruct (N.eqb_spec x 4294967295) as [E|E]. subst x. reflexivity.
  rewrite N.mod_small by lia. apply N.eqb_neq. lia.
Qed.

Lemma mod16_32: forall x, (x mod 2^32) mod 16 = x mod 16.
Proof.
  intro x. change 16 with (2^4). apply N.bits_inj. intro i.
  destruct (N.lt_ge_cases i 4).
  - rewrite !N.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !N.mod_pow2_bits_high by lia. reflexivity.
Qed.

(* The 2.44 setters' table load, in terms of the speed code n = ESI. *)
Lemma baud_load: forall (m:memory) r n, r mod 2^32 = n ->
  m Ⓓ[baud_table_addr + (r mod 2^32 >> 12 << 4 .| r mod 16) * 4] = m Ⓓ[baud_slot n].
Proof.
  intros m r n R. unfold baud_slot, baud_index.
  rewrite <- (mod16_32 r), R. reflexivity.
Qed.

(* The rate the 2.44 setters store for code n, by the table. *)
Definition baud (n:N) := List.nth (N.to_nat (baud_index n)) baud_table 0.

(* A 32-bit code passing the mask test is below 2^13. *)
Lemma code_ok_small: forall n, n < 2^32 -> code_ok n -> n < 2^13.
Proof.
  intros n N32 OK. unfold code_ok in OK.
  assert (E: n = n .& 0x100f).
  { rewrite <- (N.mod_small n (2^32)) at 1 by exact N32.
    rewrite <- N.land_ones. change (N.ones 32) with (0xffffeff0 .| 0x100f).
    rewrite N.land_lor_distr_r, OK. reflexivity. }
  rewrite E, N.land_comm. apply land_bound. reflexivity.
Qed.

(* Checked for every code below 2^13: a code passing the mask test indexes
   the table, and only BOTHER (0x1000) finds the -1 entry. *)
Definition baud_check (n:N) :=
  implb (n .& 0xffffeff0 =? 0)
        ((baud_index n <? 32) && Bool.eqb (baud n =? 0xffffffff) (n =? 0x1000)).

Lemma baud_check_all: List.forallb baud_check (List.map N.of_nat (List.seq 0 8192)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma baud_spec: forall n, n < 2^32 -> code_ok n ->
  baud_index n < 32 /\ (baud n = 0xffffffff <-> n = 0x1000).
Proof.
  intros n N32 OK. pose proof (code_ok_small n N32 OK) as S.
  assert (IN: List.In n (List.map N.of_nat (List.seq 0 8192))).
  { apply List.in_map_iff. exists (N.to_nat n). split. apply N2Nat.id.
    apply List.in_seq. change (2^13) with 8192 in S.
    pose proof (N2Nat.inj_compare n 8192) as C.
    rewrite (proj2 (N.compare_lt_iff n 8192) S) in C. symmetry in C.
    apply PeanoNat.Nat.compare_lt_iff in C. change (N.to_nat 8192) with 8192%nat in C. lia. }
  pose proof (proj1 (List.forallb_forall _ _) baud_check_all n IN) as C.
  unfold baud_check, code_ok in *. rewrite OK in C. simpl in C.
  apply Bool.andb_true_iff in C. destruct C as [C1 C2]. apply N.ltb_lt in C1.
  split. exact C1.
  destruct (N.eqb_spec (baud n) 0xffffffff), (N.eqb_spec n 0x1000); try discriminate C2;
  split; intro; (assumption || contradiction).
Qed.

(* With the table in memory, the setters' lookup is the baud rate of n, and
   it is -1 (invalid) only for BOTHER. *)
Theorem baud_slot_table: forall m n, baud_table_in m -> n < 2^32 -> code_ok n ->
  m Ⓓ[baud_slot n] = baud n /\ (m Ⓓ[baud_slot n] = 0xffffffff <-> n = 0x1000).
Proof.
  intros m n T N32 OK. destruct (baud_spec n N32 OK) as [I B].
  assert (E: m Ⓓ[baud_slot n] = baud n) by (apply T; exact I).
  rewrite E. split. reflexivity. exact B.
Qed.

(* cfsetispeed stores (c_cflag & ~CIBAUD) | speed << 16 as a dword: only the
   low 32 bits of the speed register matter. *)
Lemma cflag_hi_mod: forall x r,
  (x .& 0xeff0ffff .| r << 16) mod 2^32 = (x .& 0xeff0ffff .| (r mod 2^32) << 16) mod 2^32.
Proof.
  intros x r. apply N.bits_inj. intro i. destruct (N.lt_ge_cases i 32).
  - rewrite !N.mod_pow2_bits_low, !N.lor_spec by lia. f_equal.
    destruct (N.lt_ge_cases i 16).
    + rewrite !N.shiftl_spec_low by lia. reflexivity.
    + rewrite !N.shiftl_spec_high by lia. rewrite N.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !N.mod_pow2_bits_high by lia. reflexivity.
Qed.
