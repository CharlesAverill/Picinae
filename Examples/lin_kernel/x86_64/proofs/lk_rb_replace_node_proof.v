(* rb_replace_node -- Replaces victim by new in an rbtree: copies the node (parent/colour, right, left) into new, re-parents victim's children to new (keeping their colour bit), and points victim's parent (or root if there is none) at new
   (Linux 6.18.67, lib/rbtree.c, x86_64)

   SEMANTICS
   ---------
   Replaces victim by new in an rbtree: copies the node (parent/colour, right, left) into
   new, re-parents victim's children to new (keeping their colour bit), and points victim's
   parent (or root if there is none) at new.

   SPECIFICATION (see ../POSTCONDITIONS.md, "rb_replace_node")
   -----------------------------------------------------
   rbr_mem m v n root: the memory after the source's steps in order, each read from the
   memory current at that point: the 24-byte copy (rbr_m1), rb_set_parent on the left child
   if nonzero (rbr_m2), then on the right child (rbr_m3), then __rb_change_child:
   root->rb_node = new if rb_parent(victim) = 0, else parent->rb_left or parent->rb_right,
   whichever equals victim. Precondition: the victim and new nodes do not overlap (24 <= new
   - v and 24 <= v - new, mod 2^64).

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol rb_replace_node at 0xffffffff81ec3270 (99 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_rb_replace_node_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = victim, rsi = new, rdx = root. No return value.
   Proof:
     Invariants after the copy (0xffffffff81ec3290), after the left child
     (0xffffffff81ec32a5) and after the right child (0xffffffff81ec32ba) keep the memory
     terms small. getmem_frame with the non-overlap precondition shows the copy reads the
     original victim fields; qbyte shows the binary's low-byte colour read (and $1) equals
     rb_color.
   rbr_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_rb_replace_node_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_rbtree lk_common.
Open Scope N.

Theorem rbr_nwc: forall s2 s1, lk_rb_replace_node_amd64 s1 = lk_rb_replace_node_amd64 s2.
Proof. reflexivity. Qed.

Theorem rbr_welltyped: welltyped_prog x64typctx lk_rb_replace_node_amd64.
Proof. exact welltyped. Qed.

Theorem rbr_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_rb_replace_node_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition st8 (m:memory) a v := setmem 64 LittleE 8 m a v.

(* rb_set_parent(rb, p): rb->__rb_parent_color = rb_color(rb) + p *)
Definition set_parent (m:memory) rb p := st8 m rb (((m Ⓠ[rb] .& 1) + p) mod 2^64).

(* rb_replace_node(victim, new, root), read and written in source order *)
Definition rbr_m1 (m:memory) v n :=
  st8 (st8 (st8 m n (rb_pc m v)) (8 + n) (rb_right m v)) (16 + n) (rb_left m v).
Definition rbr_m2 (m:memory) v n :=
  let m1 := rbr_m1 m v n in if rb_left m1 v =? 0 then m1 else set_parent m1 (rb_left m1 v) n.
Definition rbr_m3 (m:memory) v n :=
  let m2 := rbr_m2 m v n in if rb_right m2 v =? 0 then m2 else set_parent m2 (rb_right m2 v) n.
Definition rbr_mem (m:memory) v n root :=
  let m3 := rbr_m3 m v n in
  let p := rb_parent m v in
  if p =? 0 then st8 m3 root n
  else if rb_left m3 p =? v then st8 m3 (16 + p) n else st8 m3 (8 + p) n.

Lemma qbyte: forall (m:memory) a, m Ⓠ[a] .& 1 = m Ⓑ[a] mod 2.
Proof.
  intros. change 1 with (N.ones 1). rewrite N.land_ones. change 2 with (2^1).
  change (m Ⓠ[a]) with (getmem 64 LittleE (1+7) m a). rewrite getmem_split. change (1*8) with 8.
  apply N.bits_inj. intro j. destruct (N.lt_ge_cases j 1).
  - rewrite !N.mod_pow2_bits_low by assumption. unfold cbits. rewrite N.lor_spec, N.shiftl_spec_low by lia. reflexivity.
  - rewrite !N.mod_pow2_bits_high by assumption. reflexivity.
Qed.

Lemma set_parent_eq: forall (m:memory) rb p,
  set_parent m rb p = m [Ⓠrb := m Ⓑ[rb] mod 2 + p].
Proof.
  intros. unfold set_parent, st8. rewrite qbyte. change (2^64) with (2^(8*8)). apply setmem_mod_r.
Qed.

Definition rbr_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec32c9 | 0xffffffff81ec32ce | 0xffffffff81ec32d2 => true
  | _ => false
  end | _ => false end.

Definition rbr_invs (m v n root rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81ec3270 => Some (s V_MEM64 = m /\ s R_RDI = v /\ s R_RSI = n /\ s R_RDX = root /\ s R_RSP = rsp)
  | 0xffffffff81ec3290 => Some (s V_MEM64 = rbr_m1 m v n /\ s R_RAX = v /\ s R_RSI = n /\ s R_RDX = root /\
                            s R_RDI = rb_parent m v /\ s R_RSP = rsp)
  | 0xffffffff81ec32a5 => Some (s V_MEM64 = rbr_m2 m v n /\ s R_RAX = v /\ s R_RSI = n /\ s R_RDX = root /\
                            s R_RDI = rb_parent m v /\ s R_RSP = rsp)
  | 0xffffffff81ec32ba => Some (s V_MEM64 = rbr_m3 m v n /\ s R_RAX = v /\ s R_RSI = n /\ s R_RDX = root /\
                            s R_RDI = rb_parent m v /\ s R_RSP = rsp)
  | 0xffffffff81ec32c9 | 0xffffffff81ec32ce | 0xffffffff81ec32d2 =>
      Some (s V_MEM64 = rbr_mem m v n root /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem rbr_correct_lift:
  forall s t s' x' m v n root rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec3270,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI = v) (RSI: s R_RSI = n) (RDX: s R_RDX = root) (RSP: s R_RSP = rsp)
         (NV1: 24 <= msub 64 n v) (NV2: 24 <= msub 64 v n),
  satisfies_all lk_rb_replace_node_amd64 (rbr_invs m v n root rsp) rbr_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1 NV1 NV2. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [RDI [RSI [RDX RSP]]]].
    assert (VB: v < 2^64) by (rewrite <- RDI; apply (MDL1 R_RDI 64); reflexivity).
    assert (NB: n < 2^64) by (rewrite <- RSI; apply (MDL1 R_RSI 64); reflexivity).
    repeat x64_step.
    rewrite !getmem_frame by (left; mlia).
    repeat (split; [reflexivity || assumption|]). assumption. }
  { destruct PRE as [MEM [RAX [RSI [RDX [RDI RSP]]]]].
    repeat x64_step.
    all: unfold rbr_m2 at 1; cbv zeta; unfold rb_left at 1 2.
    rewrite BC.
      repeat (split; [reflexivity || assumption|]). assumption.
    rewrite BC, set_parent_eq.
      repeat (split; [reflexivity || assumption|]). assumption. }
  { destruct PRE as [MEM [RAX [RSI [RDX [RDI RSP]]]]].
    repeat x64_step.
    all: unfold rbr_m3 at 1; cbv zeta; unfold rb_right at 1 2.
    rewrite BC.
      repeat (split; [reflexivity || assumption|]). assumption.
    rewrite BC, set_parent_eq.
      repeat (split; [reflexivity || assumption|]). assumption. }
  { destruct PRE as [MEM [RAX [RSI [RDX [RDI RSP]]]]].
    repeat x64_step.
    all: unfold rbr_mem, rb_left; cbv zeta; split; [|assumption];
      destruct (N.eqb_spec (rb_parent m v) 0) as [P0|P0];
      [|destruct (N.eqb_spec (rbr_m3 m v n Ⓠ[16 + rb_parent m v]) v) as [L|L]]; try reflexivity.
    all: try discriminate. all: exfalso; first [apply N.eqb_eq in BC0 | apply N.eqb_neq in BC0]; congruence. }
Qed.

Theorem rbr_correct:
  forall prog (SUB: lk_rb_replace_node_amd64 ⊆2 prog)
         s t s' x' m v n root rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec3270,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI = v) (RSI: s R_RSI = n) (RDX: s R_RDX = root) (RSP: s R_RSP = rsp)
         (NV1: 24 <= msub 64 n v) (NV2: 24 <= msub 64 v n),
  satisfies_all prog (rbr_invs m v n root rsp) rbr_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_rb_replace_node_amd64 rbr_invs rbr_correct_lift. Qed.
