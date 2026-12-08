(* Timing of find_in_array after prepending a NOP, derived from the existing
   timing proof (find_in_array_proof.v) without re-stepping any code.

   EXPLICIT version: the new timing specification is written out in full (at
   the shifted addresses, with "taddi +" for the NOP), and nop_prepend_timing is
   applied with a proof that the old invariants imply the new ones.  See
   find_in_array_nop_default.v for the version that only applies the corollary.

   The rewrite is in place: the function still starts at 0x1e4, which now holds
   the NOP (addi x0,x0,0), and the original instructions 0x1e4..0x208 move to
   0x1e8..0x20c.  The new timing formulas are the old ones plus taddi. *)

Require Import array.
Require Import RISCVTiming.
Require Import NopPrepend.
Require Import find_in_array_proof.
Import RISCVNotations.
Import ListNotations.

Module NopTimingProof (cpu : RVCPUTimingBehavior).

Module Old := TimingProof cpu.
Import cpu.

(* The original function body, as laid out in array_bin. *)
Module FindCode <: CodeInfo.
  Definition bi : addr := 0x1e4.
  Definition bi' : addr := 0x1e4.   (* in place: insert at the head of the function *)
  Definition code : list N :=
    [ 0x00000793    (* 1e4: addi a5,zero,0 *)
    ; 0x00c7fe63    (* 1e8: bgeu a5,a2,204 *)
    ; 0x00279293    (* 1ec: slli t0,a5,0x2 *)
    ; 0x00550333    (* 1f0: add  t1,a0,t0 *)
    ; 0x00032383    (* 1f4: lw   t2,0(t1) *)
    ; 0x00b38663    (* 1f8: beq  t2,a1,204 *)
    ; 0x00178793    (* 1fc: addi a5,a5,1 *)
    ; 0xfe9ff06f    (* 200: jal  zero,1e8 *)
    ; 0x00078513    (* 204: addi a0,a5,0 *)
    ; 0x00008067 ]. (* 208: jalr zero,0(ra) -- the exit *)
  Definition xaddrs : list addr := [0x208].
End FindCode.

Module NP := NopPrepend cpu Old.Program_find_in_array FindCode.
Import NP.

(* All side conditions of the rewriting theorem are checked by computation. *)
Lemma find_assumptions : Assumptions.
Proof.
  constructor; try (vm_compute; reflexivity).
  all: repeat constructor; intros; reflexivity.
Qed.

(* ---------------------------------------------------------------------- *)
(* New timing specification: identical to the old one at shifted addresses,
   with one extra taddi for the inserted NOP. *)

Definition time_of_find_in_array_nop (len : N) (found_idx : option N) (t : trace) :=
    A'.cycle_count_of_trace t =
        (* the inserted NOP *)
        taddi +
        (* setup time *)
        taddi +
        (* loop iterations *)
        (match found_idx with None => len | Some i => i end) *
        (* loop body duration *)
        (tfbgeu + tslli 2 + tadd + tlw + tfbeq + taddi + tjal) +
        (* partial loop iteration before loop exit *)
        (match found_idx with
         | None => ttbgeu
         | Some _ => tfbgeu + tslli 2 + tadd + tlw + ttbeq
         end) +
        (* shutdown time *)
        taddi + tjalr.

Definition timing_postcondition_nop (mem : memory) (arr : addr)
        (key : N) (len : N) (t : trace) : Prop :=
    (exists i, i < len /\ mem Ⓓ[arr + (i << 2)] = key /\
        (forall j, j < i -> mem Ⓓ[arr + (j << 2)] <> key) /\
        time_of_find_in_array_nop len (Some i) t) \/
    ((~ exists i, i < len /\ mem Ⓓ[arr + (i << 2)] = key) /\
        time_of_find_in_array_nop len None t).

Definition find_in_array_nop_invs (s : store) (base_mem : memory)
    (sp : N) (arr : addr) (key : N) (len : N) (t:trace) : option Prop :=
match t with (Addr a, s) :: t' => match a with
| 0x1e8 => Some (s V_MEM32 = base_mem /\ s R_A0 = arr /\ s R_A1 = key /\
            s R_A2 = len /\ 4 * len <= 2^32 - 1 /\
            A'.cycle_count_of_trace t' = taddi)
| 0x1ec => Some (
    s R_A0 = arr /\ s R_A1 = key /\ s R_A2 = len /\
    4 * len <= 2^32 - 1 /\
    (forall i, i < len ->
        (s V_MEM32) Ⓓ[arr + (i << 2)] = base_mem Ⓓ[arr + (i << 2)]) /\
    (forall i, i < (s R_A5) ->
        (s V_MEM32) Ⓓ[arr + (i << 2)] <> key) /\
    (s R_A5) <= len /\
    A'.cycle_count_of_trace t' =
        taddi +
        taddi +
        (s R_A5) *
        (tfbgeu + tslli 2 + tadd + tlw + tfbeq + taddi + tjal)
    )
| 0x20c => Some (timing_postcondition_nop base_mem arr key len t)
| _ => None end | _ => None end.

(* ---------------------------------------------------------------------- *)
(* Relating old and new invariants. *)

(* 0x20c (the end of the code) is not an exit, so every visited address is a
   code address. *)
Lemma visited_open : forall a s t, Visited ((Addr a, s) :: t) -> open_exit (Addr a) = true.
Proof.
  intros a s t [G _]. inversion G as [|? ? GA]; subst. cbn [fst good_exit] in GA.
  unfold good_addr in GA. replace endx with false in GA by reflexivity.
  rewrite andb_false_l, orb_false_r in GA. exact GA.
Qed.

Lemma open_cases : forall a, open_exit (Addr a) = true ->
  a = 0x1e4 \/ a = 0x1e8 \/ a = 0x1ec \/ a = 0x1f0 \/ a = 0x1f4 \/
  a = 0x1f8 \/ a = 0x1fc \/ a = 0x200 \/ a = 0x204 \/ a = 0x208.
Proof.
  intros a OE. destruct (open_index a OE) as [k [LT ->]].
  cbv [FindCode.code length] in LT. unfold FindCode.bi. lia.
Qed.

Lemma shift_inplace : forall a, open_exit (Addr a) = true -> shift a = a + 4.
Proof.
  intros a OE. destruct (open_index a OE) as [k [LT ->]].
  rewrite shift_code by lia. unfold FindCode.bi, FindCode.bi'. lia.
Qed.

(* The old automation's cycle count is the rewriting module's copy of it. *)
Lemma cc_old : forall t, Old.find_in_arrayAuto.cycle_count_of_trace t = A.cycle_count_of_trace t.
Proof. reflexivity. Qed.

Lemma cc_whole :
  forall s0 a s t, Visited ((Addr a, s) :: t) ->
  A'.cycle_count_of_trace ((Addr (a + 4), s) :: tr s0 t) = A.cycle_count_of_trace ((Addr a, s) :: t) + taddi.
Proof.
  intros s0 a s t V. assert (OE := visited_open a s t V).
  rewrite <- (shift_inplace a OE).
  change ((Addr (shift a), s) :: tr s0 t) with (tr s0 ((Addr a, s) :: t)).
  apply (cycle_count_tr find_assumptions). constructor. exact OE. apply V.
Qed.

Lemma find_compat :
  forall base_mem sp arr key len s0, True ->
  forall t, t <> [] -> Visited t ->
  option_impl (Old.find_in_array_timing_invs s0 base_mem sp arr key len t)
              (find_in_array_nop_invs s0 base_mem sp arr key len (tr s0 t)).
Proof.
  intros base_mem sp arr key len s0 _ [|[x s] t] NE V. contradiction.
  destruct x as [a|i]. 2: exact I.
  assert (OE := visited_open a s t V).
  assert (TL : A'.cycle_count_of_trace (tr s0 t) = A.cycle_count_of_trace t + taddi)
    by exact (cycle_count_tail find_assumptions s0 _ t V).
  assert (WH := cc_whole s0 a s t V).
  change (tr s0 ((Addr a, s) :: t)) with ((Addr (shift a), s) :: tr s0 t). rewrite (shift_inplace a OE).
  destruct (open_cases a OE) as [->|[->|[->|[->|[->|[->|[->|[->|[->| -> ]]]]]]]]];
    cbn [N.add Pos.add Pos.succ] in WH |- *;
    cbv beta iota delta [Old.find_in_array_timing_invs find_in_array_nop_invs option_impl]; try exact I.
  - (* 0x1e4 -> 0x1e8 *)
    rewrite cc_old. intros (M & A0 & A1 & A2 & L & C). repeat split; auto. rewrite TL, C. lia.
  - (* 0x1e8 -> 0x1ec *)
    rewrite cc_old. intros (A0 & A1 & A2 & L & PR & NF & LE & C). repeat split; auto. rewrite TL, C. lia.
  - (* 0x208 -> 0x20c: the postcondition, over the whole trace *)
    unfold Old.timing_postcondition, timing_postcondition_nop, Old.time_of_find_in_array,
      time_of_find_in_array_nop.
    rewrite WH, cc_old.
    intros [(i & LT & K & FIRST & C) | (NF & C)]; [left; exists i | right];
      repeat split; auto; rewrite C; lia.
Qed.

Theorem find_in_array_nop_timing:
  forall s (t : trace) s' x' base_mem sp arr key len
         (ENTRY: startof t (x',s') = (Addr P'.entry_addr, s))
         (MDL: models rvtypctx s)
         (MEM: s V_MEM32 = base_mem)
         (SP: s R_SP = sp)
         (A0: s R_A0 = arr)
         (A1: s R_A1 = key)
         (A2: s R_A2 = len)
         (LEN_VALID: 4 * len <= 2^32 - 1),
  satisfies_all
    T'.lifted_prog
    (find_in_array_nop_invs s base_mem sp arr key len)
    P'.exits
  ((x',s')::t).
Proof.
  intros.
  apply (nop_prepend_timing find_assumptions
           (fun s => models rvtypctx s /\ s V_MEM32 = base_mem /\ s R_SP = sp /\ s R_A0 = arr /\
                     s R_A1 = key /\ s R_A2 = len /\ 4 * len <= 2^32 - 1)
           (fun s => Old.find_in_array_timing_invs s base_mem sp arr key len)
           (fun s => find_in_array_nop_invs s base_mem sp arr key len)).
  - intros. now apply find_compat.
  - reflexivity.
  - intros s0 t0 x0 s0' EN (MDL0 & MEM0 & SP0 & A00 & A10 & A20 & LV0).
    exact (Old.find_in_array_timing s0 t0 s0' x0 base_mem sp arr key len EN MDL0 MEM0 SP0 A00 A10 A20 LV0).
  - exact ENTRY.
  - tauto.
Qed.

(* Nothing is assumed beyond the CPU's abstract instruction timings. *)
Print Assumptions find_in_array_nop_timing.

End NopTimingProof.
