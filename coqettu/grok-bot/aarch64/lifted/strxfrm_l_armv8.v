(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: strxfrm_l
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strxfrm_l_armv8 : program := fun _ a => match a with

(* 0x00128364: stp x29,x30,[sp, #-0x30]! *)
(*    1213284: stp x29,x30,[sp, #-0x30]! *)
| 0x128364 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xffffffffffffffd0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x00128368: mov x29,sp *)
(*    1213288: mov x29,sp *)
| 0x128368 => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x0012836c: str x19,[sp, #0x10] *)
(*    1213292: str x19,[sp, #0x10] *)
| 0x12836c => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6100)) (Cast CAST_UNSIGNED 64 (Var R_X19)) LittleE 8)
)

(* 0x00128370: mov x19,x0 *)
(*    1213296: mov x19,x0 *)
| 0x128370 => Some (4,
	Move R_X19 (Var R_X0)
)

(* 0x00128374: mov x0,x1 *)
(*    1213300: mov x0,x1 *)
| 0x128374 => Some (4,
	Move R_X0 (Var R_X1)
)

(* 0x00128378: stp x1,x2,[sp, #0x20] *)
(*    1213304: stp x1,x2,[sp, #0x20] *)
| 0x128378 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X1) $;
	Move (V_TEMP 0x39f80) (Var R_X2) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0012837c: bl 0x0015efa8 *)
(*    1213308: bl 0x0015efa8 *)
| 0x12837c => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x12837c 64) (Word 0x4 64)) $;
	Jmp (Word 0x15efa8 64)
)

(* 0x00128380: ldp x1,x2,[sp, #0x20] *)
(*    1213312: ldp x1,x2,[sp, #0x20] *)
| 0x128380 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X1 (Var (V_TEMP 0x24180)) $;
	Move R_X2 (Var (V_TEMP 0x24300))
)

(* 0x00128384: mov x3,x0 *)
(*    1213316: mov x3,x0 *)
| 0x128384 => Some (4,
	Move R_X3 (Var R_X0)
)

(* 0x00128388: cmp x0,x2 *)
(*    1213320: cmp x0,x2 *)
| 0x128388 => Some (4,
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

(* 0x0012838c: b.cc 0x001283a0 *)
(*    1213324: b.cc 0x001283a0 *)
| 0x12838c => Some (4,
	Move (V_TEMP 0xb00) (BinOp OP_XOR (Var R_CY) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xb00))) (
		Jmp (Word 0x1283a0 64)
	) (* else *) (
		Nop
	)
)

(* 0x00128390: ldr x19,[sp, #0x10] *)
(*    1213328: ldr x19,[sp, #0x10] *)
| 0x128390 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move R_X19 (Load (Var V_MEM64) (Var (V_TEMP 0x6100)) LittleE 8)
)

(* 0x00128394: mov x0,x3 *)
(*    1213332: mov x0,x3 *)
| 0x128394 => Some (4,
	Move R_X0 (Var R_X3)
)

(* 0x00128398: ldp x29,x30,[sp], #0x30 *)
(*    1213336: ldp x29,x30,[sp], #0x30 *)
| 0x128398 => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x30 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x0012839c: ret *)
(*    1213340: ret *)
| 0x12839c => Some (4,
	Move R_PC (Var R_X30) $;
	Jmp (Var R_PC)
)

(* 0x001283a0: mov x0,x19 *)
(*    1213344: mov x0,x19 *)
| 0x1283a0 => Some (4,
	Move R_X0 (Var R_X19)
)

(* 0x001283a4: str x3,[sp, #0x20] *)
(*    1213348: str x3,[sp, #0x20] *)
| 0x1283a4 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6100)) (Cast CAST_UNSIGNED 64 (Var R_X3)) LittleE 8)
)

(* 0x001283a8: bl 0x0015eccc *)
(*    1213352: bl 0x0015eccc *)
| 0x1283a8 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x1283a8 64) (Word 0x4 64)) $;
	Jmp (Word 0x15eccc 64)
)

(* 0x001283ac: ldr x3,[sp, #0x20] *)
(*    1213356: ldr x3,[sp, #0x20] *)
| 0x1283ac => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move R_X3 (Load (Var V_MEM64) (Var (V_TEMP 0x6100)) LittleE 8)
)

(* 0x001283b0: b 0x00128390 *)
(*    1213360: b 0x00128390 *)
| 0x1283b0 => Some (4,
	Jmp (Word 0x128390 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm8typctx strxfrm_l_armv8.
Proof. Picinae_typecheck. Qed.
