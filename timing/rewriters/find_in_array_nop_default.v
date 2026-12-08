(* Timing of find_in_array after prepending a NOP, derived from the existing
   timing proof (find_in_array_proof.v) without re-stepping any code.

   DEFAULT version: the existing theorem find_in_array_timing is imported and
   passed to the corollary nop_prepend_timing_default, unchanged.  The new
   program's invariants are the old ones read through the address translation
   (shift_invs).  At every invariant point of the rewritten function, the old
   invariant holds of the corresponding old trace, so the old cycle-count formula
   holds of it.  By cycle_count_tr, the rewritten trace's cycle count is that
   count plus taddi.  See find_in_array_nop_explicit.v for the version that
   states the "+ taddi" formulas directly.

   The rewrite is in place: the function still starts at 0x1e4, which now holds
   the NOP (addi x0,x0,0), and the original instructions 0x1e4..0x208 move to
   0x1e8..0x20c. *)

Require Import array.
Require Import RISCVTiming.
Require Import NopPrepend.
Require Import find_in_array_proof.
Import ListNotations.

Module NopTimingProofDefault (cpu : RVCPUTimingBehavior).

Module Old := TimingProof cpu.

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

Theorem find_in_array_nop_timing_default:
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
    (shift_invs (Old.find_in_array_timing_invs s base_mem sp arr key len))
    P'.exits
  ((x',s')::t).
Proof.
  intros.
  apply (nop_prepend_timing_default find_assumptions
           (fun s => models rvtypctx s /\ s V_MEM32 = base_mem /\ s R_SP = sp /\ s R_A0 = arr /\
                     s R_A1 = key /\ s R_A2 = len /\ 4 * len <= 2^32 - 1)
           (fun s => Old.find_in_array_timing_invs s base_mem sp arr key len)).
  - intros s0 t0 x0 s0' EN (MDL0 & MEM0 & SP0 & A00 & A10 & A20 & LV0).
    exact (Old.find_in_array_timing s0 t0 s0' x0 base_mem sp arr key len EN MDL0 MEM0 SP0 A00 A10 A20 LV0).
  - exact ENTRY.
  - tauto.
Qed.

(* ---------------------------------------------------------------------- *)
(* The new time is the old time plus taddi.                                *)

(* 0x20c (the end of the code) is not an exit, so every visited address is a
   code address, and in-place insertion shifts it by 4. *)
Lemma visited_open : forall a s t, Visited ((Addr a, s) :: t) -> open_exit (Addr a) = true.
Proof.
  intros a s t [G _]. inversion G as [|? ? GA]; subst. cbn [fst good_exit] in GA.
  unfold good_addr in GA. replace endx with false in GA by reflexivity.
  rewrite andb_false_l, orb_false_r in GA. exact GA.
Qed.

Lemma shift_inplace : forall a, open_exit (Addr a) = true -> shift a = a + 4.
Proof.
  intros a OE. destruct (open_index a OE) as [k [LT ->]].
  rewrite shift_code by lia. unfold FindCode.bi, FindCode.bi'. lia.
Qed.

(* The new time is the old time plus taddi.

   Take any run of the rewritten function from its entry to its new exit at
   0x20c.  Its counterpart in the original program, t_old (obtained by untr), is
   a real run of the original function.  That run satisfies the original
   postcondition, cycle-count formula included, and the rewritten run's cycle
   count is t_old's plus taddi.

   Nothing about find_in_array is restated: the old formula is used only through
   Old.timing_postcondition.  The proof combines three pieces:
     - the existing Old.find_in_array_timing, passed through
       nop_prepend_timing_default (as find_in_array_nop_timing_default above);
     - Picinae's satall_trueif_inv, which reads off the invariant at the exit;
     - the generic lemma nop_prepend_cycles from NopPrepend.v.
   The only find_in_array-specific reasoning is showing that the old state
   behind the new exit 0x20c is the original exit 0x208. *)
Theorem find_in_array_nop_time:
  forall s (t : trace) s' base_mem sp arr key len
         (* A run of the REWRITTEN function, starting at its entry (0x1e4, where
            the NOP now is) and currently at its new exit 0x20c. *)
         (ENTRY: startof t (Addr 0x20c, s') = (Addr P'.entry_addr, s))
         (* The original theorem's preconditions on the starting store,
            unchanged. *)
         (MDL: models rvtypctx s)
         (MEM: s V_MEM32 = base_mem)
         (SP: s R_SP = sp)
         (A0: s R_A0 = arr)
         (A1: s R_A1 = key)
         (A2: s R_A2 = len)
         (LEN_VALID: 4 * len <= 2^32 - 1)
         (* The run is a valid execution of the rewritten program ... *)
         (XP: exec_prog T'.lifted_prog ((Addr 0x20c, s') :: t))
         (* ... that did not pass through an exit before reaching 0x20c. *)
         (UT: unterminated P'.exits t),
  exists t_old,
    (* t_old is the run's counterpart in the original program: untr strips the
       NOP step and maps every address back to where it was originally. *)
    untr ((Addr 0x20c, s') :: t) = t_old /\
    (* t_old is a real run of the ORIGINAL function. *)
    exec_prog Old.RISCVTiming.lifted_prog t_old /\
    (* t_old satisfies the original postcondition, including the original
       cycle-count formula (Old.time_of_find_in_array). *)
    Old.timing_postcondition base_mem arr key len t_old /\
    (* The rewritten run's cycle count is t_old's plus one NOP (taddi). *)
    A'.cycle_count_of_trace ((Addr 0x20c, s') :: t) =
      Old.find_in_arrayAuto.cycle_count_of_trace t_old + cpu.taddi.
Proof.
  intros.
  (* Piece 1: the existing proof, transferred by the corollary.  The rewritten
     program satisfies the original invariants read through untr. *)
  assert (SA := find_in_array_nop_timing_default s t s' (Addr 0x20c) base_mem sp arr key len
                  ENTRY MDL MEM SP A0 A1 A2 LEN_VALID).
  (* The run has gone past the NOP: 0x20c is not the entry. *)
  assert (NE : t <> []) by (intro; subst; discriminate).
  (* Piece 3 (generic): the run is tr of an old run t_old = untr(run), and costs
     taddi more.  CW is the whole-trace cycle-count equation. *)
  destruct (nop_prepend_cycles find_assumptions s _ t XP ENTRY UT NE)
    as [[xo so] [t0 [UN [TR [ST0 [XPo [V [_ CW]]]]]]]].
  (* The find_in_array-specific step: the old state behind the new exit 0x20c is
     the original exit 0x208.  In-place insertion shifts every code address by 4. *)
  rewrite tr_cons in TR. injection TR as HX HS _.
  destruct xo as [ao|io]; cbn [shift_entry shift_exit fst] in HX; [|discriminate].
  injection HX as HA. assert (OE := visited_open ao so t0 V).
  rewrite (shift_inplace ao OE) in HA. assert (ao = 0x208) as -> by lia.
  exists ((Addr 0x208, so) :: t0). repeat split.
  - (* t_old is untr of the run *)
    exact UN.
  - (* t_old is a run of the original program *)
    exact XPo.
  - (* Piece 2: satall_trueif_inv reads off the invariant at the head of the run.
       Through shift_invs, that is the ORIGINAL invariant at 0x208 applied to
       t_old, which is the original postcondition. *)
    apply satall_trueif_inv in SA; [|exact XP|exact UT].
    destruct t as [|y t]. contradiction.
    unfold shift_invs in SA. rewrite UN in SA. exact SA.
  - (* Piece 3 again: the cycle count is t_old's plus taddi.  0x208 is a code
       address, so the equation covers the whole trace, head included. *)
    exact (CW eq_refl).
Qed.

(* Nothing is assumed beyond the CPU's abstract instruction timings. *)
Print Assumptions find_in_array_nop_timing_default.
Print Assumptions find_in_array_nop_time.

End NopTimingProofDefault.
