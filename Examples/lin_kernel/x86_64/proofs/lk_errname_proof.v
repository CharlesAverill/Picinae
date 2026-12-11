(* errname -- Map an errno value to its symbolic name
   (Linux 6.18.67, lib/errname.c, x86_64)

   SEMANTICS
   ---------
   Map an errno value to its symbolic name. errname(err) looks up abs(err) in names_0 (134
   entries, err < 134) or names_512 (19 entries, 512 <= err < 531). It returns NULL if the
   slot is NULL or out of range, name + 1 (dropping the leading '-') when err > 0, and name
   itself otherwise. Source lib/errname.c:217, __errname at :201.

   SPECIFICATION (see ../POSTCONDITIONS.md, "errname")
   ---------------------------------------------
   RAX = errname_post m e at the RET, where e = EDI (the int err, as a u32). abs32 e is
   |err| as a u32 (abs(INT_MIN) = 2^31), and ename m a is the 8-byte pointer names_0[a] at
   0xffffffff8205e660 if a < 134, names_512[a-512] at 0xffffffff8205e5c0 if 512 <= a < 531,
   else 0. The result is 0 if ename = 0, otherwise ename + 1 (mod 2^64) if 0 < err < 2^31
   (signed positive), otherwise ename. The table contents (string pointers) are not fixed by
   the spec.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol errname at 0xffffffff81670560 (66 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_errname_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input: EDI = err, RSP = rsp, memory m. No preconditions. Output: RAX as above and RSP =
   rsp at the RET 0xffffffff81670595. Memory and callee-saved registers are unchanged.
   Proof:
     No loop: the proof case-splits on the sign of err (the compiled abs via neg/cmov), the
     two table range checks and the NULL test.
   errname_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_errname_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common.
Open Scope N.


Theorem errname_nwc: forall s2 s1, lk_errname_amd64 s1 = lk_errname_amd64 s2.
Proof. reflexivity. Qed.

Theorem errname_welltyped: welltyped_prog x64typctx lk_errname_amd64.
Proof. Picinae_typecheck. Qed.

Theorem errname_preserves_memory:
  forall_endstates lk_errname_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

(* names_0[] and names_512[] (lib/errname.c), arrays of pointers to "-EPERM"-style strings *)
Definition names_0 := 0xffffffff8205e660.
Definition names_512 := 0xffffffff8205e5c0.

(* abs() of the 32-bit int e *)
Definition abs32 (e:N) := if e <? 2^31 then e else (2^32 - e) mod 2^32.

(* __errname(a) *)
Definition ename (m:memory) (a:N) :=
  if a <? 134 then m Ⓠ[names_0 + 8*a]
  else if (512 <=? a) && (a - 512 <? 19) then m Ⓠ[names_512 + 8*(a - 512)]
  else 0.

(* errname(err): NULL if __errname(abs(err)) is NULL, else the name, past its '-' when err > 0 *)
Definition errname_post (m:memory) (e rax:N) :=
  rax = if ename m (abs32 e) =? 0 then 0
        else if (0 <? e) && (e <? 2^31) then ename m (abs32 e) ⊕ 1 else ename m (abs32 e).

Lemma ms32l: forall r k, msub 32 r k = msub 32 (r mod 2^32) k.
Proof. intros. unfold msub. rewrite N.add_mod_idemp_l by discriminate. reflexivity. Qed.

Lemma ms32r: forall r k, msub 32 k r = msub 32 k (r mod 2^32).
Proof. intros. unfold msub. rewrite N.mod_mod by discriminate. reflexivity. Qed.

Lemma slt_neg: forall e, e < 2^32 -> slt 32 (msub 32 0 e) 0 = (0 <? e) && (e <=? 2^31).
Proof.
  intros e EB. unfold slt, toZ, canonicalZ, msub. rewrite (N.mod_small e) by exact EB.
  change (2^Z.pred (Z.of_N 32))%Z with 2147483648%Z. change (2^Z.of_N 32)%Z with 4294967296%Z.
  change (2^32) with 4294967296 in *. change (2^31) with 2147483648 in *.
  destruct (N.ltb_spec 0 e); destruct (N.leb_spec e 2147483648); simpl.
  - apply Z.ltb_lt. rewrite ?N.add_0_l. rewrite (N.mod_small (4294967296 - e)) by lia.
    rewrite N2Z.inj_sub by lia.
    match goal with |- context [(?x mod 4294967296)%Z] => lazymatch x with context [e] => rewrite <- (Z.mod_unique x 4294967296 1 (x - 4294967296)) by lia end end. lia.
  - apply Z.ltb_ge. rewrite ?N.add_0_l. rewrite (N.mod_small (4294967296 - e)) by lia.
    rewrite N2Z.inj_sub by lia. rewrite Z.mod_small; lia.
  - apply Z.ltb_ge. replace e with 0 by lia. simpl. lia.
  - lia.
Qed.

Lemma rd0: forall (m:memory) x, x < 134 -> m Ⓠ[x * 8 ⊖ 2113542560] = m Ⓠ[names_0 + 8*x].
Proof.
  intros m x X. rewrite <- (getmem_mod_l _ _ _ m (names_0 + 8*x)). f_equal. unfold names_0, msub. mlia.
Qed.

Lemma rd512: forall (m:memory) x, x < 19 -> m Ⓠ[x * 8 ⊖ 2113542720] = m Ⓠ[names_512 + 8*x].
Proof.
  intros m x X. rewrite <- (getmem_mod_l _ _ _ m (names_512 + 8*x)). f_equal. unfold names_512, msub. mlia.
Qed.

Lemma ms0: forall e, 0 < e < 2^32 -> msub 32 0 e = 4294967296 - e.
Proof. intros e H. unfold msub. rewrite (N.mod_small e) by lia. change (2^32) with 4294967296 in *. rewrite N.add_0_l, N.mod_small; lia. Qed.

Lemma msA: forall e, 0 < e < 2^32 -> msub 32 4294966784 e = msub 32 (4294967296 - e) (2^9).
Proof. intros e H. unfold msub. rewrite (N.mod_small e) by lia. change (2^32) with 4294967296 in *. change (2^9) with 512.
  rewrite (N.mod_small 512) by lia. f_equal. lia. Qed.

Lemma msh: forall x, x < 2^32 -> 512 <= x -> msub 32 x (2^9) = x - 512.
Proof. intros x H1 H2. unfold msub. change (2^32) with 4294967296 in *. change (2^9) with 512. rewrite (N.mod_small 512) by lia.
  replace (x + (4294967296 - 512)) with ((x - 512) + 1*4294967296) by lia. rewrite N.mod_add by lia. apply N.mod_small. lia. Qed.

Lemma msl: forall x, x < 512 -> msub 32 x (2^9) = x + 4294966784.
Proof. intros x H. unfold msub. change (2^32) with 4294967296 in *. change (2^9) with 512. rewrite (N.mod_small 512) by lia.
  apply N.mod_small. lia. Qed.

Lemma abs_pos: forall e, 0 < e <= 2^31 -> abs32 e = e.
Proof. intros e H. unfold abs32. destruct (N.ltb_spec e (2^31)). reflexivity. replace e with (2^31) by lia. reflexivity. Qed.

Lemma abs_neg: forall e, 2^31 < e < 2^32 -> abs32 e = 4294967296 - e.
Proof. intros e H. unfold abs32. rewrite (proj2 (N.ltb_ge _ _)) by lia. apply N.mod_small. change (2^32) with 4294967296 in *. lia. Qed.

Lemma ename_lo: forall m a, a < 134 -> ename m a = m Ⓠ[names_0 + 8*a].
Proof. intros m a H. unfold ename. rewrite (proj2 (N.ltb_lt a 134)) by exact H. reflexivity. Qed.

Lemma ename_hi: forall m a, 512 <= a < 531 -> ename m a = m Ⓠ[names_512 + 8*(a-512)].
Proof. intros m a H. unfold ename. rewrite (proj2 (N.ltb_ge a 134)) by lia.
  rewrite (proj2 (N.leb_le 512 a)) by lia. rewrite (proj2 (N.ltb_lt (a-512) 19)) by lia. reflexivity. Qed.

Lemma ename_out: forall m a, 134 <= a -> (a < 512 \/ 531 <= a) -> ename m a = 0.
Proof. intros m a H1 H2. unfold ename. rewrite (proj2 (N.ltb_ge a 134)) by lia.
  destruct (N.leb_spec 512 a); destruct (N.ltb_spec (a-512) 19); cbn [andb]; try reflexivity; lia. Qed.

Lemma ms00: msub 32 0 0 = 0. Proof. reflexivity. Qed.
Lemma msA0: msub 32 4294966784 0 = 4294966784. Proof. reflexivity. Qed.
Lemma p32: 2^32 = 4294967296. Proof. reflexivity. Qed.
Lemma p31: 2^31 = 2147483648. Proof. reflexivity. Qed.
Lemma abs0: abs32 0 = 0. Proof. reflexivity. Qed.

Ltac slia := repeat match goal with H: ?T |- _ => lazymatch T with
   | context [getmem _ _ _ _ _] => clear H | models _ _ => clear H | _ => fail end end; lia.

Lemma slt_e: forall e, e < 2^32 -> slt 32 e 0 = (2147483648 <=? e).
Proof.
  intros e EB. unfold slt, toZ, canonicalZ.
  change (2^Z.pred (Z.of_N 32))%Z with 2147483648%Z. change (2^Z.of_N 32)%Z with 4294967296%Z.
  change (2^32) with 4294967296 in EB.
  destruct (N.leb_spec 2147483648 e).
  - apply Z.ltb_lt. match goal with |- context [(?x mod 4294967296)%Z] => lazymatch x with context [e] =>
      rewrite <- (Z.mod_unique x 4294967296 1 (x - 4294967296)) by lia end end. simpl. lia.
  - apply Z.ltb_ge. rewrite Z.mod_small by lia. simpl. lia.
Qed.

Lemma q_add0: forall (m:memory) a, m Ⓠ[a] ⊕ 0 = m Ⓠ[a].
Proof. intros. rewrite N.add_0_r. apply N.mod_small. apply getmem_bound. Qed.

Ltac dar := repeat match goal with
 | |- context [if ?c then _ else _] => lazymatch c with context [getmem _ _ _ _ _] => fail | _ => destruct c eqn:? end
 | H: context [if ?c then _ else _] |- _ => lazymatch c with context [getmem _ _ _ _ _] => fail | _ => destruct c eqn:? end end.

Ltac bools := repeat match goal with
  | H: (_ <? _) = true |- _ => apply N.ltb_lt in H | H: (_ <? _) = false |- _ => apply N.ltb_ge in H
  | H: (_ <=? _) = true |- _ => apply N.leb_le in H | H: (_ <=? _) = false |- _ => apply N.leb_gt in H
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H | H: (_ =? _) = false |- _ => apply N.eqb_neq in H
  | H: (_ && _) = true |- _ => apply Bool.andb_true_iff in H; destruct H
  | H: (_ && _) = false |- _ => apply Bool.andb_false_iff in H; destruct H end.

Definition errname_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81670595 => true
  | _ => false
  end | _ => false end.

Definition errname_invs (m e rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff81670560 => Some (st V_MEM64 = m /\ st R_RDI mod 2^32 = e /\ st R_RSP = rsp)
  | 0xffffffff81670595 => Some (errname_post m e (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem errname_correct_lift:
  forall st t st' x' m e rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81670560,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (E: st R_RDI mod 2^32 = e) (RSP: st R_RSP = rsp),
  satisfies_all lk_errname_amd64 (errname_invs m e rsp) errname_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply errname_welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  destruct PRE as [MEM [E RSP]].
  assert (EB: e < 2^32) by (rewrite <- E; apply N.mod_lt; discriminate).
  repeat x64_step.
  all: rewrite ?(ms32l (s1 R_RDI)), ?(ms32r (s1 R_RDI)) in *.
  all: rewrite ?E in *.
  all: match goal with H: slt 32 ?X 0 = _ |- _ =>
         replace X with (msub 32 0 e) in H
           by (rewrite (N.shiftr_div_pow2 e 32), (N.div_small e) by exact EB;
               rewrite N.mod_0_l, N.shiftl_0_l, N.lor_0_l, N.shiftr_0_r by discriminate;
               unfold msub; rewrite !N.mod_mod by discriminate; reflexivity);
         rewrite slt_neg in H by exact EB end.
  all: repeat match goal with H: context [if ?c then _ else _] |- _ =>
         lazymatch c with context [getmem _ _ _ _ _] => fail | _ => destruct c eqn:? end end.
  all: try (match goal with H: N.lor ?a ?b = _ |- _ => lazymatch type of H with context [getmem _ _ _ _ _] => fail | _ => solve [vm_compute in H; discriminate H] end end).
  all: try (match goal with H: N.lxor ?a ?b = _ |- _ => lazymatch type of H with context [getmem _ _ _ _ _] => fail | _ => solve [vm_compute in H; discriminate H] end end).
  all: bools.
  all: destruct (N.eq_dec e 0) as [->|E0].
  all: rewrite ?ms00, ?msA0 in *.
  all: try rewrite (ms0 e) in * by slia.
  all: try rewrite (msA e) in * by slia.
  all: try (match goal with H: context [msub 32 ?x (2^9)] |- _ =>
         destruct (N.lt_ge_cases x 512); [rewrite msl in * by slia | rewrite msh in * by slia] end).
  all: rewrite ?p32, ?p31 in *.
  all: try (exfalso; slia).
  all: try rewrite rd0 in * by slia.
  all: try rewrite rd512 in * by slia.
  all: split; [|assumption]; unfold errname_post.
  all: first [ rewrite abs0 | rewrite abs_pos by slia | rewrite abs_neg by slia ].
  all: first [ rewrite ename_lo by slia | rewrite ename_hi by slia | rewrite ename_out by slia ].
  all: rewrite ?N.shiftr_0_r, ?N.land_diag.
  all: try (match goal with H: ?r mod 4294967296 = _ |- context [?r mod 4294967296] => rewrite H end).
  all: rewrite ?slt_e by slia.
  all: repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end.
  all: bools.
  all: rewrite ?p31 in *.
  all: try (exfalso; slia).
  all: rewrite ?q_add0.
  all: try (match goal with |- ?x = ?x => reflexivity end).
  all: try (match goal with H: ?g |- ?g => exact H end).
  all: try (match goal with H: ?x = 0 |- 0 = ?x => symmetry; exact H end).
  all: try (match goal with H: ?x <> ?x |- _ => exfalso; exact (H eq_refl) end).
  all: match goal with H1: ?x = 0, H2: ?x <> 0 |- _ => exfalso; exact (H2 H1) end.
Qed.

Theorem errname_correct:
  forall prog (SUB: lk_errname_amd64 ⊆2 prog)
         st t st' x' m e rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff81670560,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (E: st R_RDI mod 2^32 = e) (RSP: st R_RSP = rsp),
  satisfies_all prog (errname_invs m e rsp) errname_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_errname_amd64 errname_invs errname_correct_lift. Qed.
