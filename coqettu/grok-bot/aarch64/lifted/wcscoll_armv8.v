(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: wcscoll
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition wcscoll_armv8 : program := fun _ a => match a with

(* 0x001284b8: mrs x2,tpidr_el0 *)
(*    1213624: mrs x2,tpidr_el0 *)
| 0x1284b8 => Some (4,
	Nop (* Unmodeled Regs: R_TPIDR_EL0 *)
)

(* 0x001284bc: ldur x2,[x2, #-0x30] *)
(*    1213628: ldur x2,[x2, #-0x30] *)
| 0x1284bc => Some (4,
	Move (V_TEMP 0x6580) (BinOp OP_PLUS (Var R_X2) (Word 0xffffffffffffffd0 64)) $;
	Move R_X2 (Load (Var V_MEM64) (Var (V_TEMP 0x6580)) LittleE 8)
)

(* 0x001284c0: b 0x001284b4 *)
(*    1213632: b 0x001284b4 *)
| 0x1284c0 => Some (4,
	Jmp (Word 0x1284b4 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm8typctx wcscoll_armv8.
Proof. Picinae_typecheck. Qed.
