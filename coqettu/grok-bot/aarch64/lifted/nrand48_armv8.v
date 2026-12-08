(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: nrand48
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition nrand48_armv8 : program := fun _ a => match a with

(* 0x00147ea4: stp x29,x30,[sp, #-0x10]! *)
(*    1343140: stp x29,x30,[sp, #-0x10]! *)
| 0x147ea4 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xfffffffffffffff0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x00147ea8: adrp x1,0x1c0000 *)
(*    1343144: adrp x1,0x1c0000 *)
| 0x147ea8 => Some (4,
	Move R_X1 (Word 0x1c0000 64)
)

(* 0x00147eac: add x1,x1,#0xb6 *)
(*    1343148: add x1,x1,#0xb6 *)
| 0x147eac => Some (4,
	Move (V_TEMP 0x11a80) (Word 0xb6 64) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) (Var R_X1))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X1) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X1) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11a80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x11b80) (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_X1 (Var (V_TEMP 0x11b80))
)

(* 0x00147eb0: mov x29,sp *)
(*    1343152: mov x29,sp *)
| 0x147eb0 => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x00147eb4: bl 0x00147e20 *)
(*    1343156: bl 0x00147e20 *)
| 0x147eb4 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x147eb4 64) (Word 0x4 64)) $;
	Jmp (Word 0x147e20 64)
)

(* 0x00147eb8: ldp x29,x30,[sp], #0x10 *)
(*    1343160: ldp x29,x30,[sp], #0x10 *)
| 0x147eb8 => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x00147ebc: lsr x0,x0,#0x11 *)
(*    1343164: lsr x0,x0,#0x11 *)
| 0x147ebc => Some (4,
	Move R_X0 (BinOp OP_RSHIFT (Var R_X0) (Word 0x11 64))
)

(* 0x00147ec0: ret *)
(*    1343168: ret *)
| 0x147ec0 => Some (4,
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

Theorem welltyped: welltyped_prog arm8typctx nrand48_armv8.
Proof. Picinae_typecheck. Qed.
