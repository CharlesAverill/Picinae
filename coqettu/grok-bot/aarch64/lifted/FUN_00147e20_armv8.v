(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: FUN_00147e20
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition FUN_00147e20_armv8 : program := fun _ a => match a with

(* 0x00147e20: ldr w3,[x0] *)
(*    1343008: ldr w3,[x0] *)
| 0x147e20 => Some (4,
	Move (V_TEMP 0x6380) (Var R_X0) $;
	Move (V_TEMP 0x24700) (Load (Var V_MEM64) (Var (V_TEMP 0x6380)) LittleE 4) $;
	Move R_X3 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x24700)))
)

(* 0x00147e24: ldrh w2,[x0, #0x4] *)
(*    1343012: ldrh w2,[x0, #0x4] *)
| 0x147e24 => Some (4,
	Move (V_TEMP 0x5f00) (BinOp OP_PLUS (Var R_X0) (Word 0x4 64)) $;
	Move (V_TEMP 0x25200) (Load (Var V_MEM64) (Var (V_TEMP 0x5f00)) LittleE 2) $;
	Move R_X2 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x25200)))
)

(* 0x00147e28: ldr w4,[x1] *)
(*    1343016: ldr w4,[x1] *)
| 0x147e28 => Some (4,
	Move (V_TEMP 0x6380) (Var R_X1) $;
	Move (V_TEMP 0x24700) (Load (Var V_MEM64) (Var (V_TEMP 0x6380)) LittleE 4) $;
	Move R_X4 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x24700)))
)

(* 0x00147e2c: orr x2,x3,x2, LSL #0x20 *)
(*    1343020: orr x2,x3,x2, LSL #0x20 *)
| 0x147e2c => Some (4,
	Move (V_TEMP 0x4400) (BinOp OP_LSHIFT (Var R_X2) (Word 0x20 64)) $;
	Move R_X2 (BinOp OP_OR (Var R_X3) (Var (V_TEMP 0x4400)))
)

(* 0x00147e30: ldrh w3,[x1, #0x4] *)
(*    1343024: ldrh w3,[x1, #0x4] *)
| 0x147e30 => Some (4,
	Move (V_TEMP 0x5f00) (BinOp OP_PLUS (Var R_X1) (Word 0x4 64)) $;
	Move (V_TEMP 0x25200) (Load (Var V_MEM64) (Var (V_TEMP 0x5f00)) LittleE 2) $;
	Move R_X3 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x25200)))
)

(* 0x00147e34: ldrh w1,[x1, #0x6] *)
(*    1343028: ldrh w1,[x1, #0x6] *)
| 0x147e34 => Some (4,
	Move (V_TEMP 0x5f00) (BinOp OP_PLUS (Var R_X1) (Word 0x6 64)) $;
	Move (V_TEMP 0x25200) (Load (Var V_MEM64) (Var (V_TEMP 0x5f00)) LittleE 2) $;
	Move R_X1 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x25200)))
)

(* 0x00147e38: orr x3,x4,x3, LSL #0x20 *)
(*    1343032: orr x3,x4,x3, LSL #0x20 *)
| 0x147e38 => Some (4,
	Move (V_TEMP 0x4400) (BinOp OP_LSHIFT (Var R_X3) (Word 0x20 64)) $;
	Move R_X3 (BinOp OP_OR (Var R_X4) (Var (V_TEMP 0x4400)))
)

(* 0x00147e3c: madd x1,x2,x3,x1 *)
(*    1343036: madd x1,x2,x3,x1 *)
| 0x147e3c => Some (4,
	Move (V_TEMP 0x28b00) (BinOp OP_TIMES (Var R_X2) (Var R_X3)) $;
	Move R_X1 (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x28b00)))
)

(* 0x00147e40: str w1,[x0] *)
(*    1343040: str w1,[x0] *)
| 0x147e40 => Some (4,
	Move (V_TEMP 0x6380) (Var R_X0) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6380)) (Cast CAST_UNSIGNED 32 (Extract 31 0 (Var R_X1))) LittleE 4)
)

(* 0x00147e44: lsr x2,x1,#0x20 *)
(*    1343044: lsr x2,x1,#0x20 *)
| 0x147e44 => Some (4,
	Move R_X2 (BinOp OP_RSHIFT (Var R_X1) (Word 0x20 64))
)

(* 0x00147e48: strh w2,[x0, #0x4] *)
(*    1343048: strh w2,[x0, #0x4] *)
| 0x147e48 => Some (4,
	Move (V_TEMP 0x5f00) (BinOp OP_PLUS (Var R_X0) (Word 0x4 64)) $;
	Move (V_TEMP 0x3a480) (Extract 31 0 (Var R_X2)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x5f00)) (Cast CAST_UNSIGNED 16 (Extract 15 0 (Var (V_TEMP 0x3a480)))) LittleE 2)
)

(* 0x00147e4c: and x0,x1,#0xffffffffffff *)
(*    1343052: and x0,x1,#0xffffffffffff *)
| 0x147e4c => Some (4,
	Move R_X0 (BinOp OP_AND (Var R_X1) (Word 0xffffffffffff 64))
)

(* 0x00147e50: ret *)
(*    1343056: ret *)
| 0x147e50 => Some (4,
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

Theorem welltyped: welltyped_prog arm8typctx FUN_00147e20_armv8.
Proof. Picinae_typecheck. Qed.
