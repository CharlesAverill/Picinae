(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: jrand48
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition jrand48_armv8 : program := fun _ a => match a with

(* 0x00147ed0: stp x29,x30,[sp, #-0x10]! *)
(*    1343184: stp x29,x30,[sp, #-0x10]! *)
| 0x147ed0 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xfffffffffffffff0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x00147ed4: adrp x1,0x1c0000 *)
(*    1343188: adrp x1,0x1c0000 *)
| 0x147ed4 => Some (4,
	Move R_X1 (Word 0x1c0000 64)
)

(* 0x00147ed8: add x1,x1,#0xb6 *)
(*    1343192: add x1,x1,#0xb6 *)
| 0x147ed8 => Some (4,
	Move (V_TEMP 0x11a80) (Word 0xb6 64) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) (Var R_X1))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X1) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X1) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11a80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x11b80) (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_X1 (Var (V_TEMP 0x11b80))
)

(* 0x00147edc: mov x29,sp *)
(*    1343196: mov x29,sp *)
| 0x147edc => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x00147ee0: bl 0x00147e20 *)
(*    1343200: bl 0x00147e20 *)
| 0x147ee0 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x147ee0 64) (Word 0x4 64)) $;
	Jmp (Word 0x147e20 64)
)

(* 0x00147ee4: ldp x29,x30,[sp], #0x10 *)
(*    1343204: ldp x29,x30,[sp], #0x10 *)
| 0x147ee4 => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x00147ee8: sbfx x0,x0,#0x10,#0x20 *)
(*    1343208: sbfx x0,x0,#0x10,#0x20 *)
| 0x147ee8 => Some (4,
	Move (V_TEMP 0x35b80) (BinOp OP_PLUS (Word 0x10 64) (Word 0x20 64)) $;
	Move (V_TEMP 0x35c00) (BinOp OP_MINUS (Var (V_TEMP 0x35b80)) (Word 0x1 64)) $;
	Move (V_TEMP 0x35c80) (BinOp OP_MINUS (Word 0x3f 64) (Var (V_TEMP 0x35c00))) $;
	Move (V_TEMP 0x35d80) (BinOp OP_LSHIFT (Var R_X0) (Var (V_TEMP 0x35c80))) $;
	Move (V_TEMP 0x35e00) (BinOp OP_MINUS (Word 0x40 64) (Word 0x20 64)) $;
	Move (V_TEMP 0x35d80) (BinOp OP_ARSHIFT (Var (V_TEMP 0x35d80)) (Var (V_TEMP 0x35e00))) $;
	Move R_X0 (Var (V_TEMP 0x35d80))
)

(* 0x00147eec: ret *)
(*    1343212: ret *)
| 0x147eec => Some (4,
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

Theorem welltyped: welltyped_prog arm8typctx jrand48_armv8.
Proof. Picinae_typecheck. Qed.
