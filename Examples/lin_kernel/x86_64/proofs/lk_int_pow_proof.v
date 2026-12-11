(* int_pow -- integer power by repeated squaring  (Linux 6.18.67, lib/math/int_pow.c)

   SEMANTICS
   ---------
   int_pow(base, exp) computes base^exp by square-and-multiply over the bits of exp,
   in u64 arithmetic, so the result is base^exp mod 2^64.  exp = 0 gives 1 (also for
   base = 0).

   SPECIFICATION (see ../POSTCONDITIONS.md, "int_pow")
   -----------------------------------------------
     lib/math/int_pow.c:
         /**
          * int_pow - computes the exponentiation of the given base and exponent
          * @base: base which will be raised to the given power
          * @exp: power to be raised to
          *
          * Computes: pow(base, exp), i.e. @base raised to the @exp power
          */
         u64 int_pow(u64 base, unsigned int exp)
     The doc does not say that the u64 result wraps; the code multiplies in u64
     (source), so the exact result is base^exp mod 2^64.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol int_pow at 0xffffffff81627640 (29 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_int_pow_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   Input:   RDI = base (64 bits), ESI (low 32 bits of RSI) = exp.
   Output:  At either RET, RAX = base^exp mod 2^64.
   Frame:   RSP is unchanged at the RET.  Memory and callee-saved registers are
            not modified.
   Loop invariant (at 0xffffffff81627649, the loop head): with k = ESI,
     k <> 0 and RAX * RDI^k = base^exp (mod 2^64).
   int_pow_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_int_pow_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common.
Open Scope N.

Theorem int_pow_nwc: forall s2 s1, lk_int_pow_amd64 s1 = lk_int_pow_amd64 s2.
Proof. reflexivity. Qed.

Theorem int_pow_welltyped: welltyped_prog x64typctx lk_int_pow_amd64.
Proof. exact welltyped. Qed.

Theorem int_pow_preserves_memory:
  forall_endstates lk_int_pow_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem int_pow_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_int_pow_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition int_pow_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff8162765b | 0xffffffff8162765c => true
  | _ => false
  end | _ => false end.

Definition int_pow_post (b e rsp:N) (s:store) := s R_RAX = b ^ e mod 2^64 /\ s R_RSP = rsp.

Definition int_pow_invs (b e rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81627640 => Some (s R_RDI = b /\ s R_RSI mod 2^32 = e /\ s R_RSP = rsp)
  | 0xffffffff81627649 => Some (exists k, s R_RSI mod 2^32 = k /\ k <> 0 /\
                            (s R_RAX * s R_RDI ^ k) mod 2^64 = b ^ e mod 2^64 /\ s R_RSP = rsp)
  | 0xffffffff8162765b | 0xffffffff8162765c => Some (int_pow_post b e rsp s)
  | _ => None
  end | _ => None end.

Lemma pow_mod_idemp: forall a n m, (a mod m) ^ n mod m = a ^ n mod m.
Proof.
  intros a n m. induction n using N.peano_ind. reflexivity.
  rewrite !N.pow_succ_r', N.Div0.mul_mod_idemp_l, <- N.Div0.mul_mod_idemp_r, IHn,
          N.Div0.mul_mod_idemp_r.
  reflexivity.
Qed.

(* One squaring step: x * (y*y mod m)^j = x * y^(2j)  (mod m). *)
Lemma mpow_square: forall x y j m, (x * ((y * y) mod m) ^ j) mod m = (x * y ^ (2 * j)) mod m.
Proof.
  intros. rewrite <- N.Div0.mul_mod_idemp_r, pow_mod_idemp, N.Div0.mul_mod_idemp_r.
  rewrite N.pow_mul_r, N.pow_2_r. reflexivity.
Qed.

Ltac eqb_to_prop :=
  repeat match goal with
  | H: (_ =? _) = true |- _ => apply N.eqb_eq in H
  | H: (_ =? _) = false |- _ => apply N.eqb_neq in H
  end.

Theorem int_pow_correct_lift:
  forall s t s' x' b e rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627640,s))
         (MDL: models x64typctx s)
         (B: s R_RDI = b) (E: s R_RSI mod 2^32 = e) (RSP: s R_RSP = rsp),
  satisfies_all lk_int_pow_amd64 (int_pow_invs b e rsp) int_pow_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.

  (* entry: exp = 0 returns 1; otherwise enter the loop with RAX = 1 *)
  destruct PRE as [B [E RSP]].
  repeat x64_step; eqb_to_prop; subst e b.
    split; [|assumption]. rewrite BC. reflexivity.
    eexists. split; [reflexivity|]. split; [assumption|].
    split; [|assumption]. rewrite N.mul_1_l. reflexivity.

  (* loop head *)
  destruct PRE as [k [K [K0 [INV RSP]]]].
  subst k.
  assert (P: s1 R_RSI mod 2 = (s1 R_RSI mod 2^32) mod 2) by (change (2^32) with 4294967296; lia).
  repeat x64_step; rewrite ?P, ?N.shiftr_div_pow2 in *; eqb_to_prop; change (2^1) with 2 in *;
    set (k := s1 R_RSI mod 2^32) in *.
    (* even, k/2 = 0: impossible since k <> 0 *)
    exfalso. lia.
    (* even, continue with k/2 *)
    exists (k/2). split; [reflexivity|]. split; [assumption|]. split; [|assumption].
    rewrite mpow_square. replace (2 * (k/2)) with k by lia. exact INV.
    (* odd, k/2 = 0: k = 1, return RAX * RDI *)
    split; [|assumption]. rewrite <- INV. replace k with 1 by lia. rewrite N.pow_1_r. reflexivity.
    (* odd, continue with k/2 *)
    exists (k/2). split; [reflexivity|]. split; [assumption|]. split; [|assumption].
    rewrite N.Div0.mul_mod_idemp_l, mpow_square, <- N.mul_assoc, <- N.pow_succ_r'.
    replace (N.succ (2 * (k/2))) with k by lia. exact INV.
Qed.

Theorem int_pow_correct:
  forall prog (SUB: lk_int_pow_amd64 ⊆2 prog)
         s t s' x' b e rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81627640,s))
         (MDL: models x64typctx s)
         (B: s R_RDI = b) (E: s R_RSI mod 2^32 = e) (RSP: s R_RSP = rsp),
  satisfies_all prog (int_pow_invs b e rsp) int_pow_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_int_pow_amd64 int_pow_invs int_pow_correct_lift. Qed.
