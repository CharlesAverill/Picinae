(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: strtok_r
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strtok_r_armv8 : program := fun _ a => match a with

(* 0x0015f858: stp x29,x30,[sp, #-0x30]! *)
(*    1439832: stp x29,x30,[sp, #-0x30]! *)
| 0x15f858 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xffffffffffffffd0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0015f85c: mov x29,sp *)
(*    1439836: mov x29,sp *)
| 0x15f85c => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x0015f860: stp x19,x20,[sp, #0x10] *)
(*    1439840: stp x19,x20,[sp, #0x10] *)
| 0x15f860 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X19) $;
	Move (V_TEMP 0x39f80) (Var R_X20) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0015f864: mov x19,x0 *)
(*    1439844: mov x19,x0 *)
| 0x15f864 => Some (4,
	Move R_X19 (Var R_X0)
)

(* 0x0015f868: stp x21,x22,[sp, #0x20] *)
(*    1439848: stp x21,x22,[sp, #0x20] *)
| 0x15f868 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X21) $;
	Move (V_TEMP 0x39f80) (Var R_X22) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0015f86c: mov x21,x2 *)
(*    1439852: mov x21,x2 *)
| 0x15f86c => Some (4,
	Move R_X21 (Var R_X2)
)

(* 0x0015f870: cbz x0,0x0015f8c4 *)
(*    1439856: cbz x0,0x0015f8c4 *)
| 0x15f870 => Some (4,
	Move (V_TEMP 0x18b00) (BinOp OP_EQ (Var R_X0) (Word 0x0 64)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18b00))) (
		Jmp (Word 0x15f8c4 64)
	) (* else *) (
		Nop
	)
)

(* 0x0015f874: mov x20,x1 *)
(*    1439860: mov x20,x1 *)
| 0x15f874 => Some (4,
	Move R_X20 (Var R_X1)
)

(* 0x0015f878: mov x0,x19 *)
(*    1439864: mov x0,x19 *)
| 0x15f878 => Some (4,
	Move R_X0 (Var R_X19)
)

(* 0x0015f87c: bl 0x0015f2e8 *)
(*    1439868: bl 0x0015f2e8 *)
| 0x15f87c => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x15f87c 64) (Word 0x4 64)) $;
	Jmp (Word 0x15f2e8 64)
)

(* 0x0015f880: add x22,x19,x0 *)
(*    1439872: add x22,x19,x0 *)
| 0x15f880 => Some (4,
	Move (V_TEMP 0x11f80) (Var R_X0) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11f80))) (Var R_X19))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11f80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X19) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X19) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11f80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x12080) (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11f80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x12080)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x12080)) (Word 0x0 64))) $;
	Move R_X22 (Var (V_TEMP 0x12080))
)

(* 0x0015f884: ldrb w0,[x19, x0, LSL ] *)
(*    1439876: ldrb w0,[x19, x0, LSL ] *)
| 0x15f884 => Some (4,
	Move (V_TEMP 0x5700) (Var R_X0) $;
	Move (V_TEMP 0x6d00) (Var (V_TEMP 0x5700)) $;
	Move (V_TEMP 0x6d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x6d00)) (Word 0x0 64)) $;
	Move (V_TEMP 0x7180) (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x6d00))) $;
	Move (V_TEMP 0x25100) (Load (Var V_MEM64) (Var (V_TEMP 0x7180)) LittleE 1) $;
	Move R_X0 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x25100)))
)

(* 0x0015f888: cbz w0,0x0015f8d0 *)
(*    1439880: cbz w0,0x0015f8d0 *)
| 0x15f888 => Some (4,
	Move (V_TEMP 0x18a80) (BinOp OP_EQ (Extract 31 0 (Var R_X0)) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18a80))) (
		Jmp (Word 0x15f8d0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0015f88c: mov x1,x20 *)
(*    1439884: mov x1,x20 *)
| 0x15f88c => Some (4,
	Move R_X1 (Var R_X20)
)

(* 0x0015f890: mov x0,x22 *)
(*    1439888: mov x0,x22 *)
| 0x15f890 => Some (4,
	Move R_X0 (Var R_X22)
)

(* 0x0015f894: bl 0x0015ecf0 *)
(*    1439892: bl 0x0015ecf0 *)
| 0x15f894 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x15f894 64) (Word 0x4 64)) $;
	Jmp (Word 0x15ecf0 64)
)

(* 0x0015f898: ldrb w2,[x22, x0, LSL ] *)
(*    1439896: ldrb w2,[x22, x0, LSL ] *)
| 0x15f898 => Some (4,
	Move (V_TEMP 0x5700) (Var R_X0) $;
	Move (V_TEMP 0x6d00) (Var (V_TEMP 0x5700)) $;
	Move (V_TEMP 0x6d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x6d00)) (Word 0x0 64)) $;
	Move (V_TEMP 0x7180) (BinOp OP_PLUS (Var R_X22) (Var (V_TEMP 0x6d00))) $;
	Move (V_TEMP 0x25100) (Load (Var V_MEM64) (Var (V_TEMP 0x7180)) LittleE 1) $;
	Move R_X2 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x25100)))
)

(* 0x0015f89c: add x1,x22,x0 *)
(*    1439900: add x1,x22,x0 *)
| 0x15f89c => Some (4,
	Move (V_TEMP 0x11f80) (Var R_X0) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X22) (Var (V_TEMP 0x11f80))) (Var R_X22))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X22) (Var (V_TEMP 0x11f80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X22) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X22) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11f80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x12080) (BinOp OP_PLUS (Var R_X22) (Var (V_TEMP 0x11f80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x12080)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x12080)) (Word 0x0 64))) $;
	Move R_X1 (Var (V_TEMP 0x12080))
)

(* 0x0015f8a0: cbz w2,0x0015f8dc *)
(*    1439904: cbz w2,0x0015f8dc *)
| 0x15f8a0 => Some (4,
	Move (V_TEMP 0x18a80) (BinOp OP_EQ (Extract 31 0 (Var R_X2)) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18a80))) (
		Jmp (Word 0x15f8dc 64)
	) (* else *) (
		Nop
	)
)

(* 0x0015f8a4: add x1,x1,#0x1 *)
(*    1439908: add x1,x1,#0x1 *)
| 0x15f8a4 => Some (4,
	Move (V_TEMP 0x11a80) (Word 0x1 64) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) (Var R_X1))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X1) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X1) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11a80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x11b80) (BinOp OP_PLUS (Var R_X1) (Var (V_TEMP 0x11a80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_X1 (Var (V_TEMP 0x11b80))
)

(* 0x0015f8a8: strb wzr,[x22, x0, LSL ] *)
(*    1439912: strb wzr,[x22, x0, LSL ] *)
| 0x15f8a8 => Some (4,
	Move (V_TEMP 0x300) (Word 0x0 32) $;
	Move (V_TEMP 0x3a400) (Var (V_TEMP 0x300)) $;
	Move (V_TEMP 0x5700) (Var R_X0) $;
	Move (V_TEMP 0x6d00) (Var (V_TEMP 0x5700)) $;
	Move (V_TEMP 0x6d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x6d00)) (Word 0x0 64)) $;
	Move (V_TEMP 0x7180) (BinOp OP_PLUS (Var R_X22) (Var (V_TEMP 0x6d00))) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7180)) (Cast CAST_UNSIGNED 8 (Extract 7 0 (Var (V_TEMP 0x3a400)))) LittleE 1)
)

(* 0x0015f8ac: str x1,[x21] *)
(*    1439916: str x1,[x21] *)
| 0x15f8ac => Some (4,
	Move (V_TEMP 0x6400) (Var R_X21) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6400)) (Cast CAST_UNSIGNED 64 (Var R_X1)) LittleE 8)
)

(* 0x0015f8b0: mov x0,x22 *)
(*    1439920: mov x0,x22 *)
| 0x15f8b0 => Some (4,
	Move R_X0 (Var R_X22)
)

(* 0x0015f8b4: ldp x19,x20,[sp, #0x10] *)
(*    1439924: ldp x19,x20,[sp, #0x10] *)
| 0x15f8b4 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X19 (Var (V_TEMP 0x24180)) $;
	Move R_X20 (Var (V_TEMP 0x24300))
)

(* 0x0015f8b8: ldp x21,x22,[sp, #0x20] *)
(*    1439928: ldp x21,x22,[sp, #0x20] *)
| 0x15f8b8 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X21 (Var (V_TEMP 0x24180)) $;
	Move R_X22 (Var (V_TEMP 0x24300))
)

(* 0x0015f8bc: ldp x29,x30,[sp], #0x30 *)
(*    1439932: ldp x29,x30,[sp], #0x30 *)
| 0x15f8bc => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x30 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x0015f8c0: ret *)
(*    1439936: ret *)
| 0x15f8c0 => Some (4,
	Move R_PC (Var R_X30) $;
	Jmp (Var R_PC)
)

(* 0x0015f8c4: ldr x19,[x2] *)
(*    1439940: ldr x19,[x2] *)
| 0x15f8c4 => Some (4,
	Move (V_TEMP 0x6400) (Var R_X2) $;
	Move R_X19 (Load (Var V_MEM64) (Var (V_TEMP 0x6400)) LittleE 8)
)

(* 0x0015f8c8: cbnz x19,0x0015f874 *)
(*    1439944: cbnz x19,0x0015f874 *)
| 0x15f8c8 => Some (4,
	Move (V_TEMP 0x18a00) (BinOp OP_NEQ (Var R_X19) (Word 0x0 64)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18a00))) (
		Jmp (Word 0x15f874 64)
	) (* else *) (
		Nop
	)
)

(* 0x0015f8cc: b 0x0015f8d4 *)
(*    1439948: b 0x0015f8d4 *)
| 0x15f8cc => Some (4,
	Jmp (Word 0x15f8d4 64)
)

(* 0x0015f8d0: str xzr,[x21] *)
(*    1439952: str xzr,[x21] *)
| 0x15f8d0 => Some (4,
	Move (V_TEMP 0x6400) (Var R_X21) $;
	Move (V_TEMP 0x600) (Word 0x0 64) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x600))) LittleE 8)
)

(* 0x0015f8d4: mov x22,#0x0 *)
(*    1439956: mov x22,#0x0 *)
| 0x15f8d4 => Some (4,
	Move R_X22 (Word 0x0 64)
)

(* 0x0015f8d8: b 0x0015f8b0 *)
(*    1439960: b 0x0015f8b0 *)
| 0x15f8d8 => Some (4,
	Jmp (Word 0x15f8b0 64)
)

(* 0x0015f8dc: str xzr,[x21] *)
(*    1439964: str xzr,[x21] *)
| 0x15f8dc => Some (4,
	Move (V_TEMP 0x6400) (Var R_X21) $;
	Move (V_TEMP 0x600) (Word 0x0 64) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6400)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x600))) LittleE 8)
)

(* 0x0015f8e0: b 0x0015f8b0 *)
(*    1439968: b 0x0015f8b0 *)
| 0x15f8e0 => Some (4,
	Jmp (Word 0x15f8b0 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm8typctx strtok_r_armv8.
Proof. Picinae_typecheck. Qed.
