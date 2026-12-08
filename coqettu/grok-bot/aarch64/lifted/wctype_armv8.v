(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: wctype
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition wctype_armv8 : program := fun _ a => match a with

(* 0x0011f054: stp x29,x30,[sp, #-0x30]! *)
(*    1175636: stp x29,x30,[sp, #-0x30]! *)
| 0x11f054 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xffffffffffffffd0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0011f058: mov x29,sp *)
(*    1175640: mov x29,sp *)
| 0x11f058 => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x0011f05c: stp x19,x20,[sp, #0x10] *)
(*    1175644: stp x19,x20,[sp, #0x10] *)
| 0x11f05c => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X19) $;
	Move (V_TEMP 0x39f80) (Var R_X20) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0011f060: adrp x19,0x173000 *)
(*    1175648: adrp x19,0x173000 *)
| 0x11f060 => Some (4,
	Move R_X19 (Word 0x173000 64)
)

(* 0x0011f064: mov w20,#0x1 *)
(*    1175652: mov w20,#0x1 *)
| 0x11f064 => Some (4,
	Move R_X20 (Word 0x1 64)
)

(* 0x0011f068: add x19,x19,#0xf0 *)
(*    1175656: add x19,x19,#0xf0 *)
| 0x11f068 => Some (4,
	Move (V_TEMP 0x11a80) (Word 0xf0 64) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11a80))) (Var R_X19))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11a80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X19) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X19) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11a80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x11b80) (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11a80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_X19 (Var (V_TEMP 0x11b80))
)

(* 0x0011f06c: str x21,[sp, #0x20] *)
(*    1175660: str x21,[sp, #0x20] *)
| 0x11f06c => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6100)) (Cast CAST_UNSIGNED 64 (Var R_X21)) LittleE 8)
)

(* 0x0011f070: mov x21,x0 *)
(*    1175664: mov x21,x0 *)
| 0x11f070 => Some (4,
	Move R_X21 (Var R_X0)
)

(* 0x0011f074: b 0x0011f080 *)
(*    1175668: b 0x0011f080 *)
| 0x11f074 => Some (4,
	Jmp (Word 0x11f080 64)
)

(* 0x0011f078: add w20,w20,#0x1 *)
(*    1175672: add w20,w20,#0x1 *)
| 0x11f078 => Some (4,
	Move (V_TEMP 0x11680) (Word 0x1 32) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_X20)) (Var (V_TEMP 0x11680))) (Extract 31 0 (Var R_X20)))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_X20)) (Var (V_TEMP 0x11680))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_X20)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_X20)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11680)) (Word 31 32)) (Word 1 32))) (Word 1 32)))) $;
	Move (V_TEMP 0x11780) (BinOp OP_PLUS (Extract 31 0 (Var R_X20)) (Var (V_TEMP 0x11680))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11780)) (Word 0x0 32))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11780)) (Word 0x0 32))) $;
	Move R_X20 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x11780)))
)

(* 0x0011f07c: add x19,x19,#0x6 *)
(*    1175676: add x19,x19,#0x6 *)
| 0x11f07c => Some (4,
	Move (V_TEMP 0x11a80) (Word 0x6 64) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11a80))) (Var R_X19))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11a80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X19) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X19) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11a80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x11b80) (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11a80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_X19 (Var (V_TEMP 0x11b80))
)

(* 0x0011f080: ldrb w0,[x19] *)
(*    1175680: ldrb w0,[x19] *)
| 0x11f080 => Some (4,
	Move (V_TEMP 0x6280) (Var R_X19) $;
	Move (V_TEMP 0x25000) (Load (Var V_MEM64) (Var (V_TEMP 0x6280)) LittleE 1) $;
	Move R_X0 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x25000)))
)

(* 0x0011f084: cbz w0,0x0011f0ac *)
(*    1175684: cbz w0,0x0011f0ac *)
| 0x11f084 => Some (4,
	Move (V_TEMP 0x18a80) (BinOp OP_EQ (Extract 31 0 (Var R_X0)) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18a80))) (
		Jmp (Word 0x11f0ac 64)
	) (* else *) (
		Nop
	)
)

(* 0x0011f088: ldrb w1,[x21] *)
(*    1175688: ldrb w1,[x21] *)
| 0x11f088 => Some (4,
	Move (V_TEMP 0x6280) (Var R_X21) $;
	Move (V_TEMP 0x25000) (Load (Var V_MEM64) (Var (V_TEMP 0x6280)) LittleE 1) $;
	Move R_X1 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x25000)))
)

(* 0x0011f08c: cmp w1,w0 *)
(*    1175692: cmp w1,w0 *)
| 0x11f08c => Some (4,
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LE (Extract 31 0 (Var R_X0)) (Extract 31 0 (Var R_X1)))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_X1)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_X1)) (Extract 31 0 (Var R_X0))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_X1)) (Extract 31 0 (Var R_X0))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_X0)) (Word 31 32)) (Word 1 32))) (Word 1 32)))) $;
	Move (V_TEMP 0x1cb80) (BinOp OP_MINUS (Extract 31 0 (Var R_X1)) (Extract 31 0 (Var R_X0))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x1cb80)) (Word 0x0 32))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x1cb80)) (Word 0x0 32))) $;
	Move R_NG (Var R_TMPNG) $;
	Move R_ZR (Var R_TMPZR) $;
	Move R_CY (Var R_TMPCY) $;
	Move R_OV (Var R_TMPOV)
)

(* 0x0011f090: b.ne 0x0011f078 *)
(*    1175696: b.ne 0x0011f078 *)
| 0x11f090 => Some (4,
	Move (V_TEMP 0xa00) (BinOp OP_XOR (Var R_ZR) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xa00))) (
		Jmp (Word 0x11f078 64)
	) (* else *) (
		Nop
	)
)

(* 0x0011f094: mov x1,x19 *)
(*    1175700: mov x1,x19 *)
| 0x11f094 => Some (4,
	Move R_X1 (Var R_X19)
)

(* 0x0011f098: mov x0,x21 *)
(*    1175704: mov x0,x21 *)
| 0x11f098 => Some (4,
	Move R_X0 (Var R_X21)
)

(* 0x0011f09c: bl 0x0015eca4 *)
(*    1175708: bl 0x0015eca4 *)
| 0x11f09c => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x11f09c 64) (Word 0x4 64)) $;
	Jmp (Word 0x15eca4 64)
)

(* 0x0011f0a0: cbnz w0,0x0011f078 *)
(*    1175712: cbnz w0,0x0011f078 *)
| 0x11f0a0 => Some (4,
	Move (V_TEMP 0x18980) (BinOp OP_NEQ (Extract 31 0 (Var R_X0)) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18980))) (
		Jmp (Word 0x11f078 64)
	) (* else *) (
		Nop
	)
)

(* 0x0011f0a4: sxtw x0,w20 *)
(*    1175716: sxtw x0,w20 *)
| 0x11f0a4 => Some (4,
	Move R_X0 (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_X20)))
)

(* 0x0011f0a8: b 0x0011f0b0 *)
(*    1175720: b 0x0011f0b0 *)
| 0x11f0a8 => Some (4,
	Jmp (Word 0x11f0b0 64)
)

(* 0x0011f0ac: mov x0,#0x0 *)
(*    1175724: mov x0,#0x0 *)
| 0x11f0ac => Some (4,
	Move R_X0 (Word 0x0 64)
)

(* 0x0011f0b0: ldr x21,[sp, #0x20] *)
(*    1175728: ldr x21,[sp, #0x20] *)
| 0x11f0b0 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move R_X21 (Load (Var V_MEM64) (Var (V_TEMP 0x6100)) LittleE 8)
)

(* 0x0011f0b4: ldp x19,x20,[sp, #0x10] *)
(*    1175732: ldp x19,x20,[sp, #0x10] *)
| 0x11f0b4 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X19 (Var (V_TEMP 0x24180)) $;
	Move R_X20 (Var (V_TEMP 0x24300))
)

(* 0x0011f0b8: ldp x29,x30,[sp], #0x30 *)
(*    1175736: ldp x29,x30,[sp], #0x30 *)
| 0x11f0b8 => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x30 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x0011f0bc: ret *)
(*    1175740: ret *)
| 0x11f0bc => Some (4,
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

Theorem welltyped: welltyped_prog arm8typctx wctype_armv8.
Proof. Picinae_typecheck. Qed.
