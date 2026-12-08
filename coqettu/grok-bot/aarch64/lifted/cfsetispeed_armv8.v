(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: cfsetispeed
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition cfsetispeed_armv8 : program := fun _ a => match a with

(* 0x00160648: mov w2,#0xffffeff0 *)
(*    1443400: mov w2,#0xffffeff0 *)
| 0x160648 => Some (4,
	Move R_X2 (Word 0xffffeff0 64)
)

(* 0x0016064c: tst w1,w2 *)
(*    1443404: tst w1,w2 *)
| 0x16064c => Some (4,
	Move (V_TEMP 0x3f380) (BinOp OP_AND (Extract 31 0 (Var R_X1)) (Extract 31 0 (Var R_X2))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x3f380)) (Word 0x0 32))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x3f380)) (Word 0x0 32))) $;
	Move R_NG (Var R_TMPNG) $;
	Move R_ZR (Var R_TMPZR) $;
	Move R_CY (Word 0x0 8) $;
	Move R_OV (Word 0x0 8)
)

(* 0x00160650: b.ne 0x00160670 *)
(*    1443408: b.ne 0x00160670 *)
| 0x160650 => Some (4,
	Move (V_TEMP 0xa00) (BinOp OP_XOR (Var R_ZR) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xa00))) (
		Jmp (Word 0x160670 64)
	) (* else *) (
		Nop
	)
)

(* 0x00160654: ldr w2,[x0, #0x8] *)
(*    1443412: ldr w2,[x0, #0x8] *)
| 0x160654 => Some (4,
	Move (V_TEMP 0x6000) (BinOp OP_PLUS (Var R_X0) (Word 0x8 64)) $;
	Move (V_TEMP 0x24700) (Load (Var V_MEM64) (Var (V_TEMP 0x6000)) LittleE 4) $;
	Move R_X2 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x24700)))
)

(* 0x00160658: mov w3,#0xeff0ffff *)
(*    1443416: mov w3,#0xeff0ffff *)
| 0x160658 => Some (4,
	Move R_X3 (Word 0xeff0ffff 64)
)

(* 0x0016065c: and w2,w2,w3 *)
(*    1443420: and w2,w2,w3 *)
| 0x16065c => Some (4,
	Move (V_TEMP 0x12480) (BinOp OP_AND (Extract 31 0 (Var R_X2)) (Extract 31 0 (Var R_X3))) $;
	Move R_X2 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x12480)))
)

(* 0x00160660: orr w1,w2,w1, LSL #0x10 *)
(*    1443424: orr w1,w2,w1, LSL #0x10 *)
| 0x160660 => Some (4,
	Move (V_TEMP 0x3e80) (BinOp OP_LSHIFT (Extract 31 0 (Var R_X1)) (Word 0x10 32)) $;
	Move (V_TEMP 0x2d000) (BinOp OP_OR (Extract 31 0 (Var R_X2)) (Var (V_TEMP 0x3e80))) $;
	Move R_X1 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x2d000)))
)

(* 0x00160664: str w1,[x0, #0x8] *)
(*    1443428: str w1,[x0, #0x8] *)
| 0x160664 => Some (4,
	Move (V_TEMP 0x6000) (BinOp OP_PLUS (Var R_X0) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6000)) (Cast CAST_UNSIGNED 32 (Extract 31 0 (Var R_X1))) LittleE 4)
)

(* 0x00160668: mov w0,#0x0 *)
(*    1443432: mov w0,#0x0 *)
| 0x160668 => Some (4,
	Move R_X0 (Word 0x0 64)
)

(* 0x0016066c: ret *)
(*    1443436: ret *)
| 0x16066c => Some (4,
	Move R_PC (Var R_X30) $;
	Jmp (Var R_PC)
)

(* 0x00160670: stp x29,x30,[sp, #-0x10]! *)
(*    1443440: stp x29,x30,[sp, #-0x10]! *)
| 0x160670 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xfffffffffffffff0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x00160674: mov x29,sp *)
(*    1443444: mov x29,sp *)
| 0x160674 => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x00160678: bl 0x00120408 *)
(*    1443448: bl 0x00120408 *)
| 0x160678 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x160678 64) (Word 0x4 64)) $;
	Jmp (Word 0x120408 64)
)

(* 0x0016067c: mov w1,#0x16 *)
(*    1443452: mov w1,#0x16 *)
| 0x16067c => Some (4,
	Move R_X1 (Word 0x16 64)
)

(* 0x00160680: str w1,[x0] *)
(*    1443456: str w1,[x0] *)
| 0x160680 => Some (4,
	Move (V_TEMP 0x6380) (Var R_X0) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6380)) (Cast CAST_UNSIGNED 32 (Extract 31 0 (Var R_X1))) LittleE 4)
)

(* 0x00160684: mov w0,#0xffffffff *)
(*    1443460: mov w0,#0xffffffff *)
| 0x160684 => Some (4,
	Move R_X0 (Word 0xffffffff 64)
)

(* 0x00160688: ldp x29,x30,[sp], #0x10 *)
(*    1443464: ldp x29,x30,[sp], #0x10 *)
| 0x160688 => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x0016068c: ret *)
(*    1443468: ret *)
| 0x16068c => Some (4,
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

Theorem welltyped: welltyped_prog arm8typctx cfsetispeed_armv8.
Proof. Picinae_typecheck. Qed.
