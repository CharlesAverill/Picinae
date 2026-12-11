(* plist_del -- Removes node from a priority list: if node is on the prio_list and the next node in node_list (not the head) is not on the prio_list, that next node is added to the prio_list after node; then node is removed from prio_list (list_del_init) and from node_list (list_del_init)
   (Linux 6.18.67, lib/plist.c, x86_64)

   SEMANTICS
   ---------
   Removes node from a priority list: if node is on the prio_list and the next node in
   node_list (not the head) is not on the prio_list, that next node is added to the
   prio_list after node; then node is removed from prio_list (list_del_init) and from
   node_list (list_del_init).

   SPECIFICATION (see ../POSTCONDITIONS.md, "plist_del")
   -----------------------------------------------
   pld_mem m node head: the memory after the source's list operations in order (list_add of
   next->prio_list when needed, list_del_init of node->prio_list when it was non-empty, then
   list_del_init of node->node_list), each read from the memory current at that point, with
   list_add/list_del_init as in include/linux/list.h (no CONFIG_LIST_HARDENED checks are
   compiled in). No precondition: aliasing between nodes is handled by the sequential memory
   model.

   PROVENANCE
   ----------
   Binary:  vmlinux, Linux 6.18.67 x86_64 built by ../build/build_kernel.sh
            sha256 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
            symbol plist_del at 0xffffffff81ec1360 (107 bytes)
   Lifter:  Ghidra 12.1 + the patched pcode2coq in ../../../claude_glibc_2_44/lifter,
            driven by ../lifter/lift.ps1; see ../programs/lk_plist_del_amd64.v.
   Model:   This specification and proof were written by Claude Opus 5.5
            (claude-opus-5-5), an AI model by Anthropic, and machine-checked by Rocq.

   INPUT/OUTPUT SPECIFICATION (System V AMD64 ABI)
   -----------------------------------------------
   rdi = node, rsi = head. No return value.
   Proof:
     Invariants at 0xffffffff81ec1387 (memory = pld_m1, after the optional list_add) and
     0xffffffff81ec139a (memory = pld_m2). The binary keeps node->prio_list.next in rcx
     across list_add; getmem_setmem shows this equals the value just stored.
   pld_correct holds in any program that contains this function at its address.
 *)

Require Import Picinae_amd64.
From Picinae.Examples.lin_kernel.x86_64.programs Require Import lk_plist_del_amd64.
Import X64Notations.
From Stdlib Require Import NArith ZArith Lia List.
Import ListNotations.
From Picinae.Examples.claude_glibc_2_44 Require Import amd64_common.
From Picinae.Examples.lin_kernel.x86_64.proofs Require Import lk_common.
Open Scope N.

Theorem pld_nwc: forall s2 s1, lk_plist_del_amd64 s1 = lk_plist_del_amd64 s2.
Proof. reflexivity. Qed.

Theorem pld_welltyped: welltyped_prog x64typctx lk_plist_del_amd64.
Proof. exact welltyped. Qed.

Theorem pld_preserves_callee_saved:
  forall v, In v [R_RBX; R_RBP; R_R12; R_R13; R_R14; R_R15] ->
  forall_endstates lk_plist_del_amd64 (fun _ s _ s' => s v = s' v).
Proof.
  intros v IN. apply noassign_prog_same.
  repeat destruct IN as [<-|IN]; [prove_noassign..|destruct IN].
Qed.

Definition st8 (m:memory) a v := setmem 64 LittleE 8 m a v.

(* struct list_head { next @0; prev @8 }.  Each list operation is given the addresses of the
   entry's next/prev fields and the entry's own address as a pointer value; memory addresses
   and stored values are taken mod 2^64 by getmem/setmem. *)

(* list_del_init(e): __list_del(e->prev, e->next) [next->prev = prev; prev->next = next],
   then INIT_LIST_HEAD(e) [e->next = e; e->prev = e] *)
Definition list_del_init (m:memory) enext eprev e :=
  let nx := m Ⓠ[enext] in let pv := m Ⓠ[eprev] in
  st8 (st8 (st8 (st8 m (8 + nx) pv) pv nx) enext e) eprev e.

(* list_add(new, h) = __list_add(new, h, h->next):
   next->prev = new; new->next = next; new->prev = h; h->next = new *)
Definition list_add (m:memory) new newprev hnext h :=
  let nx := m Ⓠ[hnext] in
  st8 (st8 (st8 (st8 m (8 + nx) new) new nx) newprev h) hnext new.

(* struct plist_node { int prio @0; list_head prio_list @8; list_head node_list @24 };
   struct plist_head { list_head node_list @0 }.
   next = list_entry(node->node_list.next), so &next->prio_list = node_list.next - 16. *)
Definition pld_m1 (m:memory) node head :=
  let nln := m Ⓠ[24 + node] in
  if nln =? head then m else
  if m Ⓠ[nln ⊖ 16] =? nln ⊖ 16 then list_add m (nln ⊖ 16) (nln ⊖ 8) (8 + node) (8 + node) else m.

Definition pld_m2 (m:memory) node head :=
  if m Ⓠ[8 + node] =? 8 ⊕ node then m
  else list_del_init (pld_m1 m node head) (8 + node) (16 + node) (8 + node).

Definition pld_mem (m:memory) node head :=
  list_del_init (pld_m2 m node head) (24 + node) (32 + node) (24 + node).

Definition pld_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0xffffffff81ec13b5 => true
  | _ => false
  end | _ => false end.

Definition pld_invs (m node head rsp:N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with
  | 0xffffffff81ec1360 => Some (s V_MEM64 = m /\ s R_RDI = node /\ s R_RSI = head /\ s R_RSP = rsp)
  | 0xffffffff81ec1387 => Some (s V_MEM64 = pld_m1 m node head /\ s R_RDI = node /\ s R_RAX = 8 ⊕ node /\
                            m Ⓠ[8 + node] <> 8 ⊕ node /\ s R_RCX = (pld_m1 m node head) Ⓠ[8 + node] /\ s R_RSP = rsp)
  | 0xffffffff81ec139a => Some (s V_MEM64 = pld_m2 m node head /\ s R_RDI = node /\ s R_RSP = rsp)
  | 0xffffffff81ec13b5 => Some (s V_MEM64 = pld_mem m node head /\ s R_RSP = rsp)
  | _ => None
  end | _ => None end.

Theorem pld_correct_lift:
  forall s t s' x' m node head rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec1360,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI = node) (RSI: s R_RSI = head) (RSP: s R_RSP = rsp),
  satisfies_all lk_plist_del_amd64 (pld_invs m node head rsp) pld_exit ((x',s')::t).
Proof.
  intros. apply prove_invs.
  simpl. rewrite ENTRY. x64_step. repeat split; assumption.

  intros.
  erewrite startof_prefix in ENTRY; try eassumption.
  eapply models_at_invariant; try eassumption. apply welltyped. intro MDL1.
  clear - PRE MDL1. rename t1 into t.
  destruct_inv 64 PRE.
  { destruct PRE as [MEM [RDI [RSI RSP]]].
    repeat x64_step.
    all: unfold pld_m2, pld_m1, list_add; cbv zeta;
      repeat match goal with H: (?a =? ?b) = _ |- context [?b =? ?a] => rewrite N.eqb_sym in H end;
      repeat match goal with H: (_ =? _) = _ |- _ => rewrite H end;
      repeat (split; [reflexivity || assumption|]); try assumption.
    all: try (split; [intro E; rewrite E, N.eqb_refl in BC; discriminate|]).
    all: repeat (split; [reflexivity || assumption|]); try assumption.
    all: try (split; [|assumption]; unfold st8; rewrite getmem_setmem by (vm_compute; discriminate);
      symmetry; apply N.mod_small; unfold msub; apply N.mod_lt; discriminate).
    }
  { destruct PRE as [MEM [RDI [RAX [NE [RCX RSP]]]]].
    repeat x64_step.
    all: unfold pld_m2; rewrite (proj2 (N.eqb_neq _ _) NE); unfold list_del_init; cbv zeta;
      repeat (split; [reflexivity || assumption|]); try assumption.
    }
  { destruct PRE as [MEM [RDI RSP]].
    repeat x64_step.
    all: unfold pld_mem, list_del_init; cbv zeta;
      repeat (split; [reflexivity || assumption|]); try assumption.
    }
Qed.

Theorem pld_correct:
  forall prog (SUB: lk_plist_del_amd64 ⊆2 prog)
         s t s' x' m node head rsp
         (ENTRY: startof t (x',s') = (Addr 0xffffffff81ec1360,s))
         (MDL: models x64typctx s)
         (MEM: s V_MEM64 = m) (RDI: s R_RDI = node) (RSI: s R_RSI = head) (RSP: s R_RSP = rsp),
  satisfies_all prog (pld_invs m node head rsp) pld_exit ((x',s')::t).
Proof. intros. lift_to_prog lk_plist_del_amd64 pld_invs pld_correct_lift. Qed.
