(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: __errno_location
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition __errno_location_armv8 : program := fun _ a => match a with

(* 0x00120408: mrs x0,tpidr_el0 *)
(*    1180680: mrs x0,tpidr_el0 *)
| 0x120408 => Some (4,
	Nop (* Unmodeled Regs: R_TPIDR_EL0 *)
)

(* 0x0012040c: sub x0,x0,#0xa4 *)
(*    1180684: sub x0,x0,#0xa4 *)
| 0x12040c => Some (4,
	Move R_X0 (BinOp OP_MINUS (Var R_X0) (Word 0xa4 64))
)

(* 0x00120410: ret *)
(*    1180688: ret *)
| 0x120410 => Some (4,
	Move R_PC (Var R_X30) $;
	Jmp (Var R_PC)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm8typctx __errno_location_armv8.
Proof. Picinae_typecheck. Qed.
