(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: cfsetospeed
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition cfsetospeed_armv8 : program := fun _ a => match a with

(* 0x00160604: mov w3,#0xffffeff0 *)
(*    1443332: mov w3,#0xffffeff0 *)
| 0x160604 => Some (4,
	Move R_X3 (Word 0xffffeff0 64)
)

(* 0x00160608: tst w1,w3 *)
(*    1443336: tst w1,w3 *)
| 0x160608 => Some (4,
	Move (V_TEMP 0x3f380) (BinOp OP_AND (Extract 31 0 (Var R_X1)) (Extract 31 0 (Var R_X3))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x3f380)) (Word 0x0 32))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x3f380)) (Word 0x0 32))) $;
	Move R_NG (Var R_TMPNG) $;
	Move R_ZR (Var R_TMPZR) $;
	Move R_CY (Word 0x0 8) $;
	Move R_OV (Word 0x0 8)
)

(* 0x0016060c: b.ne 0x00160628 *)
(*    1443340: b.ne 0x00160628 *)
| 0x16060c => Some (4,
	Move (V_TEMP 0xa00) (BinOp OP_XOR (Var R_ZR) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xa00))) (
		Jmp (Word 0x160628 64)
	) (* else *) (
		Nop
	)
)

(* 0x00160610: ldr w2,[x0, #0x8] *)
(*    1443344: ldr w2,[x0, #0x8] *)
| 0x160610 => Some (4,
	Move (V_TEMP 0x6000) (BinOp OP_PLUS (Var R_X0) (Word 0x8 64)) $;
	Move (V_TEMP 0x24700) (Load (Var V_MEM64) (Var (V_TEMP 0x6000)) LittleE 4) $;
	Move R_X2 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x24700)))
)

(* 0x00160614: and w2,w2,w3 *)
(*    1443348: and w2,w2,w3 *)
| 0x160614 => Some (4,
	Move (V_TEMP 0x12480) (BinOp OP_AND (Extract 31 0 (Var R_X2)) (Extract 31 0 (Var R_X3))) $;
	Move R_X2 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x12480)))
)

(* 0x00160618: orr w2,w2,w1 *)
(*    1443352: orr w2,w2,w1 *)
| 0x160618 => Some (4,
	Move (V_TEMP 0x2d000) (BinOp OP_OR (Extract 31 0 (Var R_X2)) (Extract 31 0 (Var R_X1))) $;
	Move R_X2 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x2d000)))
)

(* 0x0016061c: str w2,[x0, #0x8] *)
(*    1443356: str w2,[x0, #0x8] *)
| 0x16061c => Some (4,
	Move (V_TEMP 0x6000) (BinOp OP_PLUS (Var R_X0) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6000)) (Cast CAST_UNSIGNED 32 (Extract 31 0 (Var R_X2))) LittleE 4)
)

(* 0x00160620: mov w0,#0x0 *)
(*    1443360: mov w0,#0x0 *)
| 0x160620 => Some (4,
	Move R_X0 (Word 0x0 64)
)

(* 0x00160624: ret *)
(*    1443364: ret *)
| 0x160624 => Some (4,
	Move R_PC (Var R_X30) $;
	Jmp (Var R_PC)
)

(* 0x00160628: stp x29,x30,[sp, #-0x10]! *)
(*    1443368: stp x29,x30,[sp, #-0x10]! *)
| 0x160628 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xfffffffffffffff0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0016062c: mov x29,sp *)
(*    1443372: mov x29,sp *)
| 0x16062c => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x00160630: bl 0x00120408 *)
(*    1443376: bl 0x00120408 *)
| 0x160630 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x160630 64) (Word 0x4 64)) $;
	Jmp (Word 0x120408 64)
)

(* 0x00160634: mov w1,#0x16 *)
(*    1443380: mov w1,#0x16 *)
| 0x160634 => Some (4,
	Move R_X1 (Word 0x16 64)
)

(* 0x00160638: str w1,[x0] *)
(*    1443384: str w1,[x0] *)
| 0x160638 => Some (4,
	Move (V_TEMP 0x6380) (Var R_X0) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6380)) (Cast CAST_UNSIGNED 32 (Extract 31 0 (Var R_X1))) LittleE 4)
)

(* 0x0016063c: mov w0,#0xffffffff *)
(*    1443388: mov w0,#0xffffffff *)
| 0x16063c => Some (4,
	Move R_X0 (Word 0xffffffff 64)
)

(* 0x00160640: ldp x29,x30,[sp], #0x10 *)
(*    1443392: ldp x29,x30,[sp], #0x10 *)
| 0x160640 => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x00160644: ret *)
(*    1443396: ret *)
| 0x160644 => Some (4,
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

Theorem welltyped: welltyped_prog arm8typctx cfsetospeed_armv8.
Proof. Picinae_typecheck. Qed.
