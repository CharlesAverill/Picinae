(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: wctrans
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition wctrans_armv8 : program := fun _ a => match a with

(* 0x0011f4a4: stp x29,x30,[sp, #-0x20]! *)
(*    1176740: stp x29,x30,[sp, #-0x20]! *)
| 0x11f4a4 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xffffffffffffffe0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0011f4a8: adrp x1,0x19f000 *)
(*    1176744: adrp x1,0x19f000 *)
| 0x11f4a8 => Some (4,
	Move R_X1 (Word 0x19f000 64)
)

(* 0x0011f4ac: add x1,x1,#0x8d0 *)
(*    1176748: add x1,x1,#0x8d0 *)
| 0x11f4ac => Some (4,
	Move (V_TEMP 0x11a80) (Word 0x8d0 64) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) (Var R_X1))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X1) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X1) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11a80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x11b80) (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_X1 (Var (V_TEMP 0x11b80))
)

(* 0x0011f4b0: mov x29,sp *)
(*    1176752: mov x29,sp *)
| 0x11f4b0 => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x0011f4b4: str x19,[sp, #0x10] *)
(*    1176756: str x19,[sp, #0x10] *)
| 0x11f4b4 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6100)) (Cast CAST_UNSIGNED 64 (Var R_X19)) LittleE 8)
)

(* 0x0011f4b8: mov x19,x0 *)
(*    1176760: mov x19,x0 *)
| 0x11f4b8 => Some (4,
	Move R_X19 (Var R_X0)
)

(* 0x0011f4bc: bl 0x0015eca4 *)
(*    1176764: bl 0x0015eca4 *)
| 0x11f4bc => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x11f4bc 64) (Word 0x4 64)) $;
	Jmp (Word 0x15eca4 64)
)

(* 0x0011f4c0: cbnz w0,0x0011f4d4 *)
(*    1176768: cbnz w0,0x0011f4d4 *)
| 0x11f4c0 => Some (4,
	Move (V_TEMP 0x18980) (BinOp OP_NEQ (Extract 31 0 (Var R_X0)) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18980))) (
		Jmp (Word 0x11f4d4 64)
	) (* else *) (
		Nop
	)
)

(* 0x0011f4c4: mov x0,#0x1 *)
(*    1176772: mov x0,#0x1 *)
| 0x11f4c4 => Some (4,
	Move R_X0 (Word 0x1 64)
)

(* 0x0011f4c8: ldr x19,[sp, #0x10] *)
(*    1176776: ldr x19,[sp, #0x10] *)
| 0x11f4c8 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move R_X19 (Load (Var V_MEM64) (Var (V_TEMP 0x6100)) LittleE 8)
)

(* 0x0011f4cc: ldp x29,x30,[sp], #0x20 *)
(*    1176780: ldp x29,x30,[sp], #0x20 *)
| 0x11f4cc => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x0011f4d0: ret *)
(*    1176784: ret *)
| 0x11f4d0 => Some (4,
	Move R_PC (Var R_X30) $;
	Jmp (Var R_PC)
)

(* 0x0011f4d4: mov x0,x19 *)
(*    1176788: mov x0,x19 *)
| 0x11f4d4 => Some (4,
	Move R_X0 (Var R_X19)
)

(* 0x0011f4d8: adrp x1,0x19f000 *)
(*    1176792: adrp x1,0x19f000 *)
| 0x11f4d8 => Some (4,
	Move R_X1 (Word 0x19f000 64)
)

(* 0x0011f4dc: add x1,x1,#0x8d8 *)
(*    1176796: add x1,x1,#0x8d8 *)
| 0x11f4dc => Some (4,
	Move (V_TEMP 0x11a80) (Word 0x8d8 64) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) (Var R_X1))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X1) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X1) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11a80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x11b80) (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_X1 (Var (V_TEMP 0x11b80))
)

(* 0x0011f4e0: bl 0x0015eca4 *)
(*    1176800: bl 0x0015eca4 *)
| 0x11f4e0 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x11f4e0 64) (Word 0x4 64)) $;
	Jmp (Word 0x15eca4 64)
)

(* 0x0011f4e4: cmp w0,#0x0 *)
(*    1176804: cmp w0,#0x0 *)
| 0x11f4e4 => Some (4,
	Move (V_TEMP 0x1c500) (Word 0x0 32) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LE (Word 0x0 32) (Extract 31 0 (Var R_X0)))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_X0)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_X0)) (Word 0x0 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_X0)) (Word 0x0 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 32) (Word 31 32)) (Word 1 32))) (Word 1 32)))) $;
	Move (V_TEMP 0x1c600) (BinOp OP_MINUS (Extract 31 0 (Var R_X0)) (Var (V_TEMP 0x1c500))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x1c600)) (Word 0x0 32))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x1c600)) (Word 0x0 32))) $;
	Move R_NG (Var R_TMPNG) $;
	Move R_ZR (Var R_TMPZR) $;
	Move R_CY (Var R_TMPCY) $;
	Move R_OV (Var R_TMPOV)
)

(* 0x0011f4e8: cset x0,eq *)
(*    1176808: cset x0,eq *)
| 0x11f4e8 => Some (4,
	Move R_X0 (Cast CAST_UNSIGNED 64 (Var R_ZR))
)

(* 0x0011f4ec: lsl x0,x0,#0x1 *)
(*    1176812: lsl x0,x0,#0x1 *)
| 0x11f4ec => Some (4,
	Move R_X0 (BinOp OP_LSHIFT (Var R_X0) (Word 0x1 64))
)

(* 0x0011f4f0: b 0x0011f4c8 *)
(*    1176816: b 0x0011f4c8 *)
| 0x11f4f0 => Some (4,
	Jmp (Word 0x11f4c8 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm8typctx wctrans_armv8.
Proof. Picinae_typecheck. Qed.
