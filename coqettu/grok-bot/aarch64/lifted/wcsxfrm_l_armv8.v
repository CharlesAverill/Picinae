(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: wcsxfrm_l
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition wcsxfrm_l_armv8 : program := fun _ a => match a with

(* 0x001284c4: stp x29,x30,[sp, #-0x30]! *)
(*    1213636: stp x29,x30,[sp, #-0x30]! *)
| 0x1284c4 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xffffffffffffffd0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x001284c8: mov x29,sp *)
(*    1213640: mov x29,sp *)
| 0x1284c8 => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x001284cc: str x19,[sp, #0x10] *)
(*    1213644: str x19,[sp, #0x10] *)
| 0x1284cc => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6100)) (Cast CAST_UNSIGNED 64 (Var R_X19)) LittleE 8)
)

(* 0x001284d0: mov x19,x0 *)
(*    1213648: mov x19,x0 *)
| 0x1284d0 => Some (4,
	Move R_X19 (Var R_X0)
)

(* 0x001284d4: mov x0,x1 *)
(*    1213652: mov x0,x1 *)
| 0x1284d4 => Some (4,
	Move R_X0 (Var R_X1)
)

(* 0x001284d8: stp x1,x2,[sp, #0x20] *)
(*    1213656: stp x1,x2,[sp, #0x20] *)
| 0x1284d8 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X1) $;
	Move (V_TEMP 0x39f80) (Var R_X2) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x001284dc: bl 0x0015fc18 *)
(*    1213660: bl 0x0015fc18 *)
| 0x1284dc => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x1284dc 64) (Word 0x4 64)) $;
	Jmp (Word 0x15fc18 64)
)

(* 0x001284e0: ldp x1,x2,[sp, #0x20] *)
(*    1213664: ldp x1,x2,[sp, #0x20] *)
| 0x1284e0 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X1 (Var (V_TEMP 0x24180)) $;
	Move R_X2 (Var (V_TEMP 0x24300))
)

(* 0x001284e4: mov x3,x0 *)
(*    1213668: mov x3,x0 *)
| 0x1284e4 => Some (4,
	Move R_X3 (Var R_X0)
)

(* 0x001284e8: cmp x0,x2 *)
(*    1213672: cmp x0,x2 *)
| 0x1284e8 => Some (4,
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LE (Var R_X2) (Var R_X0))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X0) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_X0) (Var R_X2)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_X0) (Var R_X2)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X2) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x1cc80) (BinOp OP_MINUS (Var R_X0) (Var R_X2)) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x1cc80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x1cc80)) (Word 0x0 64))) $;
	Move R_NG (Var R_TMPNG) $;
	Move R_ZR (Var R_TMPZR) $;
	Move R_CY (Var R_TMPCY) $;
	Move R_OV (Var R_TMPOV)
)

(* 0x001284ec: b.cc 0x00128504 *)
(*    1213676: b.cc 0x00128504 *)
| 0x1284ec => Some (4,
	Move (V_TEMP 0xb00) (BinOp OP_XOR (Var R_CY) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xb00))) (
		Jmp (Word 0x128504 64)
	) (* else *) (
		Nop
	)
)

(* 0x001284f0: cbnz x2,0x0012851c *)
(*    1213680: cbnz x2,0x0012851c *)
| 0x1284f0 => Some (4,
	Move (V_TEMP 0x18a00) (BinOp OP_NEQ (Var R_X2) (Word 0x0 64)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18a00))) (
		Jmp (Word 0x12851c 64)
	) (* else *) (
		Nop
	)
)

(* 0x001284f4: ldr x19,[sp, #0x10] *)
(*    1213684: ldr x19,[sp, #0x10] *)
| 0x1284f4 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move R_X19 (Load (Var V_MEM64) (Var (V_TEMP 0x6100)) LittleE 8)
)

(* 0x001284f8: mov x0,x3 *)
(*    1213688: mov x0,x3 *)
| 0x1284f8 => Some (4,
	Move R_X0 (Var R_X3)
)

(* 0x001284fc: ldp x29,x30,[sp], #0x30 *)
(*    1213692: ldp x29,x30,[sp], #0x30 *)
| 0x1284fc => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x30 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x00128500: ret *)
(*    1213696: ret *)
| 0x128500 => Some (4,
	Move R_PC (Var R_X30) $;
	Jmp (Var R_PC)
)

(* 0x00128504: add x2,x0,#0x1 *)
(*    1213700: add x2,x0,#0x1 *)
| 0x128504 => Some (4,
	Move (V_TEMP 0x11a80) (Word 0x1 64) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X0) (Var (V_TEMP 0x11a80))) (Var R_X0))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X0) (Var (V_TEMP 0x11a80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X0) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X0) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11a80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x11b80) (BinOp OP_PLUS (Var R_X0) (Var (V_TEMP 0x11a80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_X2 (Var (V_TEMP 0x11b80))
)

(* 0x00128508: mov x0,x19 *)
(*    1213704: mov x0,x19 *)
| 0x128508 => Some (4,
	Move R_X0 (Var R_X19)
)

(* 0x0012850c: str x3,[sp, #0x20] *)
(*    1213708: str x3,[sp, #0x20] *)
| 0x12850c => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6100)) (Cast CAST_UNSIGNED 64 (Var R_X3)) LittleE 8)
)

(* 0x00128510: bl 0x0016022c *)
(*    1213712: bl 0x0016022c *)
| 0x128510 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x128510 64) (Word 0x4 64)) $;
	Jmp (Word 0x16022c 64)
)

(* 0x00128514: ldr x3,[sp, #0x20] *)
(*    1213716: ldr x3,[sp, #0x20] *)
| 0x128514 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move R_X3 (Load (Var V_MEM64) (Var (V_TEMP 0x6100)) LittleE 8)
)

(* 0x00128518: b 0x001284f4 *)
(*    1213720: b 0x001284f4 *)
| 0x128518 => Some (4,
	Jmp (Word 0x1284f4 64)
)

(* 0x0012851c: sub x2,x2,#0x1 *)
(*    1213724: sub x2,x2,#0x1 *)
| 0x12851c => Some (4,
	Move R_X2 (BinOp OP_MINUS (Var R_X2) (Word 0x1 64))
)

(* 0x00128520: mov x0,x19 *)
(*    1213728: mov x0,x19 *)
| 0x128520 => Some (4,
	Move R_X0 (Var R_X19)
)

(* 0x00128524: stp x2,x3,[sp, #0x20] *)
(*    1213732: stp x2,x3,[sp, #0x20] *)
| 0x128524 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X2) $;
	Move (V_TEMP 0x39f80) (Var R_X3) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x00128528: bl 0x0016022c *)
(*    1213736: bl 0x0016022c *)
| 0x128528 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x128528 64) (Word 0x4 64)) $;
	Jmp (Word 0x16022c 64)
)

(* 0x0012852c: ldp x2,x3,[sp, #0x20] *)
(*    1213740: ldp x2,x3,[sp, #0x20] *)
| 0x12852c => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X2 (Var (V_TEMP 0x24180)) $;
	Move R_X3 (Var (V_TEMP 0x24300))
)

(* 0x00128530: str wzr,[x19, x2, LSL #0x2] *)
(*    1213744: str wzr,[x19, x2, LSL #0x2] *)
| 0x128530 => Some (4,
	Move (V_TEMP 0x300) (Word 0x0 32) $;
	Move (V_TEMP 0x3a200) (Var (V_TEMP 0x300)) $;
	Move (V_TEMP 0x5700) (Var R_X2) $;
	Move (V_TEMP 0x6d00) (Var (V_TEMP 0x5700)) $;
	Move (V_TEMP 0x6d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x6d00)) (Word 0x2 64)) $;
	Move (V_TEMP 0x7180) (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x6d00))) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7180)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x3a200))) LittleE 4)
)

(* 0x00128534: b 0x001284f4 *)
(*    1213748: b 0x001284f4 *)
| 0x128534 => Some (4,
	Jmp (Word 0x1284f4 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm8typctx wcsxfrm_l_armv8.
Proof. Picinae_typecheck. Qed.
