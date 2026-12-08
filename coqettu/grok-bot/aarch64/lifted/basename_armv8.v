(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: basename
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition basename_armv8 : program := fun _ a => match a with

(* 0x0013b180: cbz x0,0x0013b18c *)
(*    1290624: cbz x0,0x0013b18c *)
| 0x13b180 => Some (4,
	Move (V_TEMP 0x18b00) (BinOp OP_EQ (Var R_X0) (Word 0x0 64)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18b00))) (
		Jmp (Word 0x13b18c 64)
	) (* else *) (
		Nop
	)
)

(* 0x0013b184: ldrb w1,[x0] *)
(*    1290628: ldrb w1,[x0] *)
| 0x13b184 => Some (4,
	Move (V_TEMP 0x6280) (Var R_X0) $;
	Move (V_TEMP 0x25000) (Load (Var V_MEM64) (Var (V_TEMP 0x6280)) LittleE 1) $;
	Move R_X1 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x25000)))
)

(* 0x0013b188: cbnz w1,0x0013b198 *)
(*    1290632: cbnz w1,0x0013b198 *)
| 0x13b188 => Some (4,
	Move (V_TEMP 0x18980) (BinOp OP_NEQ (Extract 31 0 (Var R_X1)) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18980))) (
		Jmp (Word 0x13b198 64)
	) (* else *) (
		Nop
	)
)

(* 0x0013b18c: adrp x0,0x19f000 *)
(*    1290636: adrp x0,0x19f000 *)
| 0x13b18c => Some (4,
	Move R_X0 (Word 0x19f000 64)
)

(* 0x0013b190: add x0,x0,#0xa68 *)
(*    1290640: add x0,x0,#0xa68 *)
| 0x13b190 => Some (4,
	Move (V_TEMP 0x11a80) (Word 0xa68 64) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X0) (Var (V_TEMP 0x11a80))) (Var R_X0))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X0) (Var (V_TEMP 0x11a80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X0) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X0) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11a80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x11b80) (BinOp OP_PLUS (Var R_X0) (Var (V_TEMP 0x11a80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_X0 (Var (V_TEMP 0x11b80))
)

(* 0x0013b194: ret *)
(*    1290644: ret *)
| 0x13b194 => Some (4,
	Move R_PC (Var R_X30) $;
	Jmp (Var R_PC)
)

(* 0x0013b198: stp x29,x30,[sp, #-0x20]! *)
(*    1290648: stp x29,x30,[sp, #-0x20]! *)
| 0x13b198 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xffffffffffffffe0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0013b19c: mov x29,sp *)
(*    1290652: mov x29,sp *)
| 0x13b19c => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x0013b1a0: str x0,[sp, #0x18] *)
(*    1290656: str x0,[sp, #0x18] *)
| 0x13b1a0 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x18 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6100)) (Cast CAST_UNSIGNED 64 (Var R_X0)) LittleE 8)
)

(* 0x0013b1a4: bl 0x0015efa8 *)
(*    1290660: bl 0x0015efa8 *)
| 0x13b1a4 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x13b1a4 64) (Word 0x4 64)) $;
	Jmp (Word 0x15efa8 64)
)

(* 0x0013b1a8: ldr x2,[sp, #0x18] *)
(*    1290664: ldr x2,[sp, #0x18] *)
| 0x13b1a8 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x18 64)) $;
	Move R_X2 (Load (Var V_MEM64) (Var (V_TEMP 0x6100)) LittleE 8)
)

(* 0x0013b1ac: sub x1,x0,#0x1 *)
(*    1290668: sub x1,x0,#0x1 *)
| 0x13b1ac => Some (4,
	Move R_X1 (BinOp OP_MINUS (Var R_X0) (Word 0x1 64))
)

(* 0x0013b1b0: cbz x1,0x0013b1e8 *)
(*    1290672: cbz x1,0x0013b1e8 *)
| 0x13b1b0 => Some (4,
	Move (V_TEMP 0x18b00) (BinOp OP_EQ (Var R_X1) (Word 0x0 64)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18b00))) (
		Jmp (Word 0x13b1e8 64)
	) (* else *) (
		Nop
	)
)

(* 0x0013b1b4: ldrb w0,[x2, x1, LSL ] *)
(*    1290676: ldrb w0,[x2, x1, LSL ] *)
| 0x13b1b4 => Some (4,
	Move (V_TEMP 0x5700) (Var R_X1) $;
	Move (V_TEMP 0x6d00) (Var (V_TEMP 0x5700)) $;
	Move (V_TEMP 0x6d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x6d00)) (Word 0x0 64)) $;
	Move (V_TEMP 0x7180) (BinOp OP_PLUS (Var R_X2) (Var (V_TEMP 0x6d00))) $;
	Move (V_TEMP 0x25100) (Load (Var V_MEM64) (Var (V_TEMP 0x7180)) LittleE 1) $;
	Move R_X0 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x25100)))
)

(* 0x0013b1b8: cmp w0,#0x2f *)
(*    1290680: cmp w0,#0x2f *)
| 0x13b1b8 => Some (4,
	Move (V_TEMP 0x1c500) (Word 0x2f 32) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LE (Word 0x2f 32) (Extract 31 0 (Var R_X0)))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_X0)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_X0)) (Word 0x2f 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_X0)) (Word 0x2f 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2f 32) (Word 31 32)) (Word 1 32))) (Word 1 32)))) $;
	Move (V_TEMP 0x1c600) (BinOp OP_MINUS (Extract 31 0 (Var R_X0)) (Var (V_TEMP 0x1c500))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x1c600)) (Word 0x0 32))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x1c600)) (Word 0x0 32))) $;
	Move R_NG (Var R_TMPNG) $;
	Move R_ZR (Var R_TMPZR) $;
	Move R_CY (Var R_TMPCY) $;
	Move R_OV (Var R_TMPOV)
)

(* 0x0013b1bc: b.ne 0x0013b1d0 *)
(*    1290684: b.ne 0x0013b1d0 *)
| 0x13b1bc => Some (4,
	Move (V_TEMP 0xa00) (BinOp OP_XOR (Var R_ZR) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xa00))) (
		Jmp (Word 0x13b1d0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0013b1c0: strb wzr,[x2, x1, LSL ] *)
(*    1290688: strb wzr,[x2, x1, LSL ] *)
| 0x13b1c0 => Some (4,
	Move (V_TEMP 0x300) (Word 0x0 32) $;
	Move (V_TEMP 0x3a400) (Var (V_TEMP 0x300)) $;
	Move (V_TEMP 0x5700) (Var R_X1) $;
	Move (V_TEMP 0x6d00) (Var (V_TEMP 0x5700)) $;
	Move (V_TEMP 0x6d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x6d00)) (Word 0x0 64)) $;
	Move (V_TEMP 0x7180) (BinOp OP_PLUS (Var R_X2) (Var (V_TEMP 0x6d00))) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7180)) (Cast CAST_UNSIGNED 8 (Extract 7 0 (Var (V_TEMP 0x3a400)))) LittleE 1)
)

(* 0x0013b1c4: sub x1,x1,#0x1 *)
(*    1290692: sub x1,x1,#0x1 *)
| 0x13b1c4 => Some (4,
	Move R_X1 (BinOp OP_MINUS (Var R_X1) (Word 0x1 64))
)

(* 0x0013b1c8: b 0x0013b1b0 *)
(*    1290696: b 0x0013b1b0 *)
| 0x13b1c8 => Some (4,
	Jmp (Word 0x13b1b0 64)
)

(* 0x0013b1cc: mov x1,x0 *)
(*    1290700: mov x1,x0 *)
| 0x13b1cc => Some (4,
	Move R_X1 (Var R_X0)
)

(* 0x0013b1d0: cbz x1,0x0013b1e8 *)
(*    1290704: cbz x1,0x0013b1e8 *)
| 0x13b1d0 => Some (4,
	Move (V_TEMP 0x18b00) (BinOp OP_EQ (Var R_X1) (Word 0x0 64)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18b00))) (
		Jmp (Word 0x13b1e8 64)
	) (* else *) (
		Nop
	)
)

(* 0x0013b1d4: sub x0,x1,#0x1 *)
(*    1290708: sub x0,x1,#0x1 *)
| 0x13b1d4 => Some (4,
	Move R_X0 (BinOp OP_MINUS (Var R_X1) (Word 0x1 64))
)

(* 0x0013b1d8: ldrb w3,[x2, x0, LSL ] *)
(*    1290712: ldrb w3,[x2, x0, LSL ] *)
| 0x13b1d8 => Some (4,
	Move (V_TEMP 0x5700) (Var R_X0) $;
	Move (V_TEMP 0x6d00) (Var (V_TEMP 0x5700)) $;
	Move (V_TEMP 0x6d00) (BinOp OP_LSHIFT (Var (V_TEMP 0x6d00)) (Word 0x0 64)) $;
	Move (V_TEMP 0x7180) (BinOp OP_PLUS (Var R_X2) (Var (V_TEMP 0x6d00))) $;
	Move (V_TEMP 0x25100) (Load (Var V_MEM64) (Var (V_TEMP 0x7180)) LittleE 1) $;
	Move R_X3 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x25100)))
)

(* 0x0013b1dc: cmp w3,#0x2f *)
(*    1290716: cmp w3,#0x2f *)
| 0x13b1dc => Some (4,
	Move (V_TEMP 0x1c500) (Word 0x2f 32) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LE (Word 0x2f 32) (Extract 31 0 (Var R_X3)))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_X3)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_X3)) (Word 0x2f 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_X3)) (Word 0x2f 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2f 32) (Word 31 32)) (Word 1 32))) (Word 1 32)))) $;
	Move (V_TEMP 0x1c600) (BinOp OP_MINUS (Extract 31 0 (Var R_X3)) (Var (V_TEMP 0x1c500))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x1c600)) (Word 0x0 32))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x1c600)) (Word 0x0 32))) $;
	Move R_NG (Var R_TMPNG) $;
	Move R_ZR (Var R_TMPZR) $;
	Move R_CY (Var R_TMPCY) $;
	Move R_OV (Var R_TMPOV)
)

(* 0x0013b1e0: b.ne 0x0013b1cc *)
(*    1290720: b.ne 0x0013b1cc *)
| 0x13b1e0 => Some (4,
	Move (V_TEMP 0xa00) (BinOp OP_XOR (Var R_ZR) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xa00))) (
		Jmp (Word 0x13b1cc 64)
	) (* else *) (
		Nop
	)
)

(* 0x0013b1e4: add x2,x2,x1 *)
(*    1290724: add x2,x2,x1 *)
| 0x13b1e4 => Some (4,
	Move (V_TEMP 0x11f80) (Var R_X1) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X2) (Var (V_TEMP 0x11f80))) (Var R_X2))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X2) (Var (V_TEMP 0x11f80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X2) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X2) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11f80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x12080) (BinOp OP_PLUS (Var R_X2) (Var (V_TEMP 0x11f80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x12080)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x12080)) (Word 0x0 64))) $;
	Move R_X2 (Var (V_TEMP 0x12080))
)

(* 0x0013b1e8: mov x0,x2 *)
(*    1290728: mov x0,x2 *)
| 0x13b1e8 => Some (4,
	Move R_X0 (Var R_X2)
)

(* 0x0013b1ec: ldp x29,x30,[sp], #0x20 *)
(*    1290732: ldp x29,x30,[sp], #0x20 *)
| 0x13b1ec => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x0013b1f0: ret *)
(*    1290736: ret *)
| 0x13b1f0 => Some (4,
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

Theorem welltyped: welltyped_prog arm8typctx basename_armv8.
Proof. Picinae_typecheck. Qed.
