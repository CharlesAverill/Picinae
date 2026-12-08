(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: wcpncpy
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition wcpncpy_armv8 : program := fun _ a => match a with

(* 0x0015fa34: stp x29,x30,[sp, #-0x30]! *)
(*    1440308: stp x29,x30,[sp, #-0x30]! *)
| 0x15fa34 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xffffffffffffffd0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0015fa38: mov x29,sp *)
(*    1440312: mov x29,sp *)
| 0x15fa38 => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x0015fa3c: stp x19,x20,[sp, #0x10] *)
(*    1440316: stp x19,x20,[sp, #0x10] *)
| 0x15fa3c => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X19) $;
	Move (V_TEMP 0x39f80) (Var R_X20) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0015fa40: mov x20,x1 *)
(*    1440320: mov x20,x1 *)
| 0x15fa40 => Some (4,
	Move R_X20 (Var R_X1)
)

(* 0x0015fa44: str x21,[sp, #0x20] *)
(*    1440324: str x21,[sp, #0x20] *)
| 0x15fa44 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6100)) (Cast CAST_UNSIGNED 64 (Var R_X21)) LittleE 8)
)

(* 0x0015fa48: mov x21,x2 *)
(*    1440328: mov x21,x2 *)
| 0x15fa48 => Some (4,
	Move R_X21 (Var R_X2)
)

(* 0x0015fa4c: bl 0x0015fd70 *)
(*    1440332: bl 0x0015fd70 *)
| 0x15fa4c => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x15fa4c 64) (Word 0x4 64)) $;
	Jmp (Word 0x15fd70 64)
)

(* 0x0015fa50: mov x19,x0 *)
(*    1440336: mov x19,x0 *)
| 0x15fa50 => Some (4,
	Move R_X19 (Var R_X0)
)

(* 0x0015fa54: mov x1,x21 *)
(*    1440340: mov x1,x21 *)
| 0x15fa54 => Some (4,
	Move R_X1 (Var R_X21)
)

(* 0x0015fa58: mov x0,x20 *)
(*    1440344: mov x0,x20 *)
| 0x15fa58 => Some (4,
	Move R_X0 (Var R_X20)
)

(* 0x0015fa5c: bl 0x0015fdb4 *)
(*    1440348: bl 0x0015fdb4 *)
| 0x15fa5c => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x15fa5c 64) (Word 0x4 64)) $;
	Jmp (Word 0x15fdb4 64)
)

(* 0x0015fa60: add x0,x19,x0, LSL #0x2 *)
(*    1440352: add x0,x19,x0, LSL #0x2 *)
| 0x15fa60 => Some (4,
	Move (V_TEMP 0x4400) (BinOp OP_LSHIFT (Var R_X0) (Word 0x2 64)) $;
	Move (V_TEMP 0x11f80) (Var (V_TEMP 0x4400)) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11f80))) (Var R_X19))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11f80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X19) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X19) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11f80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x12080) (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11f80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x12080)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x12080)) (Word 0x0 64))) $;
	Move R_X0 (Var (V_TEMP 0x12080))
)

(* 0x0015fa64: ldr x21,[sp, #0x20] *)
(*    1440356: ldr x21,[sp, #0x20] *)
| 0x15fa64 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move R_X21 (Load (Var V_MEM64) (Var (V_TEMP 0x6100)) LittleE 8)
)

(* 0x0015fa68: ldp x19,x20,[sp, #0x10] *)
(*    1440360: ldp x19,x20,[sp, #0x10] *)
| 0x15fa68 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X19 (Var (V_TEMP 0x24180)) $;
	Move R_X20 (Var (V_TEMP 0x24300))
)

(* 0x0015fa6c: ldp x29,x30,[sp], #0x30 *)
(*    1440364: ldp x29,x30,[sp], #0x30 *)
| 0x15fa6c => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x30 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x0015fa70: ret *)
(*    1440368: ret *)
| 0x15fa70 => Some (4,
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

Theorem welltyped: welltyped_prog arm8typctx wcpncpy_armv8.
Proof. Picinae_typecheck. Qed.
