(* uuid_is_valid -- Checks that the 36 characters at s form a UUID string: a dash at positions 8, 13, 18 and 23, and a hex digit (isxdigit, via the kernel's _ctype table) everywhere else
   (Linux 6.18.67, lib/uuid.c, x86_64)

   SEMANTICS
   ---------
   Checks that the 36 characters at s form a UUID string: a dash at positions 8, 13, 18 and
   23, and a hex digit (isxdigit, via the kernel's _ctype table) everywhere else. Returns
   true or false.

   SPECIFICATION (see ../POSTCONDITIONS.md, "uuid_is_valid")
   ---------------------------------------------------
   uuid_good m s i is the check for character i, where kxdigit reads _ctype[c] & 0x44
   (_D|_X) at 0xffffffff82188620. The result is rax = 1 with all 36 characters good, or rax
   = 0 with a first bad index i < 36 whose predecessors are all good. Memory is unchanged;
   only the bytes up to the first bad character are read.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol uuid_is_valid at 0xffffffff8161ad80 (57 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_uuid_is_valid_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = s. Output: rax (bool).
   Proof:
     Loop head 0xffffffff8161ad9c: k < 36 characters checked and good, rcx = k, rsi =
     0x842100 (the dash-position mask).
   uuid_is_valid_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_uuid_is_valid_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common lk_strset lk_scan lk_bitmap.
Open Scope N.

Theorem uuid_is_valid_nwc: forall s2 s1, lk_uuid_is_valid_amd64 s1 = lk_uuid_is_valid_amd64 s2.
Proof. reflexivity. Qed.

Theorem uuid_is_valid_welltyped: welltyped_prog x64typctx lk_uuid_is_valid_amd64.
Proof. exact welltyped. Qed.

Theorem uuid_is_valid_preserves_memory:
  forall_endstates lk_uuid_is_valid_amd64 (fun _ s _ s' => s V_MEM64 = s' V_MEM64).
Proof. apply noassign_prog_same. prove_noassign. Qed.

Theorem uuid_is_valid_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_uuid_is_valid_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition ctype_tab := 0xffffffff82188620.

(* isxdigit: _ctype[c] & (_D|_X), i.e. bits 0x04 and 0x40 *)
Definition kxdigit (m:memory) c := negb (m Ⓑ[ctype_tab + c] .& 68 =? 0).

(* character i of a UUID string: '-' at 8, 13, 18, 23, a hex digit elsewhere *)
Definition uuid_good (m:memory) s i :=
  if (i =? 8) || (i =? 13) || (i =? 18) || (i =? 23) then m Ⓑ[s ⊕ i] =? 45 else kxdigit m (m Ⓑ[s ⊕ i]).

Definition uuid_pref m s k := forall i, i < k -> uuid_good m s i = true.

Definition uuid_is_valid_post m s rax :=
  rax = 1 /\ uuid_pref m s 36 \/
  rax = 0 /\ exists i, i < 36 /\ uuid_pref m s i /\ uuid_good m s i = false.


Lemma ct_addr: forall (m:memory) b, m Ⓑ[msub 64 b 2112322016] = m Ⓑ[ctype_tab + b].
Proof.
  intros. unfold msub. rewrite getmem_mod_l. change (2112322016 mod 2^64) with 2112322016.
  f_equal. unfold ctype_tab. lia.
Qed.

Lemma lt36_in k: k < 36 -> In k (map N.of_nat (seq 0 36)).
Proof. intros. apply in_map_iff. exists (N.to_nat k). split. apply N2Nat.id. apply in_seq. lia. Qed.

(* bit k of 0x842100 marks the positions of the dashes *)
Lemma sep_mask: forall k, k < 36 ->
  ((8659200 >> k mod 64) mod 2 =? 0) = negb ((k =? 8) || (k =? 13) || (k =? 18) || (k =? 23)).
Proof.
  intros k K. apply lt36_in in K. vm_compute in K.
  repeat (destruct K as [<-|K]; [reflexivity|]). destruct K.
Qed.

Lemma uuid_good_code: forall m s k, k < 36 -> uuid_good m s k =
  if (8659200 >> k mod 64) mod 2 =? 0 then negb (m Ⓑ[m Ⓑ[s + k] ⊖ 2112322016] .& 68 =? 0) else m Ⓑ[s + k] =? 45.
Proof.
  intros. unfold uuid_good, kxdigit. rewrite sep_mask, getmem_mod_l, ct_addr by assumption.
  destruct ((k =? 8) || (k =? 13) || (k =? 18) || (k =? 23)); reflexivity.
Qed.

Ltac gsolve := rewrite uuid_good_code by assumption;
  repeat match goal with
  | H: ?x = ?y |- context[?x =? ?y] => rewrite (proj2 (N.eqb_eq x y) H)
  | H: ?x <> ?y |- context[?x =? ?y] => rewrite (proj2 (N.eqb_neq x y) H) end; reflexivity.

Ltac pref_next k PF := intros i Hi; destruct (N.lt_ge_cases i k); [apply PF; assumption | replace i with k by lia; gsolve].

Definition uuid_is_valid_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff8161adb2 | 0xffffffff8161adb8 => true
  | _ => false
  end | _ => false end.

Definition uuid_is_valid_invs (m s rsp:N) (t:trace) :=
  match t with (Addr a,st)::_ => match a with
  | 0xffffffff8161ad80 => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSP = rsp)
  | 0xffffffff8161ad9c => Some (st V_MEM64 = m /\ st R_RDI = s /\ st R_RSP = rsp /\ st R_RSI = 8659200 /\
                            exists k, k < 36 /\ st R_RCX = k /\ uuid_pref m s k)
  | 0xffffffff8161adb2 | 0xffffffff8161adb8 => Some (uuid_is_valid_post m s (st R_RAX) /\ st R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem uuid_is_valid_correct_lift:
  forall st t st' x' m s rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff8161ad80,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (RSP: st R_RSP = rsp),
  satisfies_all lk_uuid_is_valid_amd64 (uuid_is_valid_invs m s rsp) uuid_is_valid_exit ((x',st')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [S RSP]].
    repeat x64_step; scan_subst; scan_bc.
    repeat split. exists 0. split. lia. split. reflexivity. intros i Hi. lia. }
  { destruct PRE as [MEM [S [RSP [SI [k [K [CX PF]]]]]]].
    repeat x64_step; scan_subst; scan_bc.
    (* not a hex digit *)
    split; [|reflexivity]. right. split. exact BC. exists k. split. assumption. split. assumption. gsolve.
    (* last character ok (hex digit) *)
    split; [|reflexivity]. left. split. reflexivity. unfold uuid_pref. replace 36 with (k+1) by lia. pref_next k PF.
    (* hex digit, continue *)
    split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
      exists (k+1). split. lia. split. rewrite N.add_comm. apply N.mod_small. lia. pref_next k PF.
    (* last character ok (dash) *)
    split; [|reflexivity]. left. split. reflexivity. unfold uuid_pref. replace 36 with (k+1) by lia. pref_next k PF.
    (* dash, continue *)
    split. reflexivity. split. reflexivity. split. reflexivity. split. reflexivity.
      exists (k+1). split. lia. split. rewrite N.add_comm. apply N.mod_small. lia. pref_next k PF.
    (* not a dash *)
    split; [|reflexivity]. right. split. reflexivity. exists k. split. assumption. split. assumption. gsolve. }
Qed.

Theorem uuid_is_valid_correct:
  forall prog (SUB: lk_uuid_is_valid_amd64 ⊆2 prog)
         st t st' x' m s rsp
         (ENTRY: startof t (x',st') = (Addr 0xffffffff8161ad80,st))
         (MDL: models x64typctx st)
         (MEM: st V_MEM64 = m) (S: st R_RDI = s) (RSP: st R_RSP = rsp),
  satisfies_all prog (uuid_is_valid_invs m s rsp) uuid_is_valid_exit ((x',st')::t).
Proof. intros. lift_to_prog lk_uuid_is_valid_amd64 uuid_is_valid_invs uuid_is_valid_correct_lift. Qed.
