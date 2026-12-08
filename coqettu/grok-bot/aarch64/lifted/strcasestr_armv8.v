(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: strcasestr
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition strcasestr_armv8 : program := fun _ a => match a with

(* 0x0015eb24: stp x29,x30,[sp, #-0x30]! *)
(*    1436452: stp x29,x30,[sp, #-0x30]! *)
| 0x15eb24 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xffffffffffffffd0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0015eb28: mov x29,sp *)
(*    1436456: mov x29,sp *)
| 0x15eb28 => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x0015eb2c: stp x19,x20,[sp, #0x10] *)
(*    1436460: stp x19,x20,[sp, #0x10] *)
| 0x15eb2c => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X19) $;
	Move (V_TEMP 0x39f80) (Var R_X20) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0015eb30: mov x19,x0 *)
(*    1436464: mov x19,x0 *)
| 0x15eb30 => Some (4,
	Move R_X19 (Var R_X0)
)

(* 0x0015eb34: mov x20,x1 *)
(*    1436468: mov x20,x1 *)
| 0x15eb34 => Some (4,
	Move R_X20 (Var R_X1)
)

(* 0x0015eb38: mov x0,x1 *)
(*    1436472: mov x0,x1 *)
| 0x15eb38 => Some (4,
	Move R_X0 (Var R_X1)
)

(* 0x0015eb3c: bl 0x0015efa8 *)
(*    1436476: bl 0x0015efa8 *)
| 0x15eb3c => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x15eb3c 64) (Word 0x4 64)) $;
	Jmp (Word 0x15efa8 64)
)

(* 0x0015eb40: cbz x0,0x0015eb7c *)
(*    1436480: cbz x0,0x0015eb7c *)
| 0x15eb40 => Some (4,
	Move (V_TEMP 0x18b00) (BinOp OP_EQ (Var R_X0) (Word 0x0 64)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18b00))) (
		Jmp (Word 0x15eb7c 64)
	) (* else *) (
		Nop
	)
)

(* 0x0015eb44: str x21,[sp, #0x20] *)
(*    1436484: str x21,[sp, #0x20] *)
| 0x15eb44 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6100)) (Cast CAST_UNSIGNED 64 (Var R_X21)) LittleE 8)
)

(* 0x0015eb48: mov x21,x0 *)
(*    1436488: mov x21,x0 *)
| 0x15eb48 => Some (4,
	Move R_X21 (Var R_X0)
)

(* 0x0015eb4c: ldrb w3,[x19] *)
(*    1436492: ldrb w3,[x19] *)
| 0x15eb4c => Some (4,
	Move (V_TEMP 0x6280) (Var R_X19) $;
	Move (V_TEMP 0x25000) (Load (Var V_MEM64) (Var (V_TEMP 0x6280)) LittleE 1) $;
	Move R_X3 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x25000)))
)

(* 0x0015eb50: mov x2,x21 *)
(*    1436496: mov x2,x21 *)
| 0x15eb50 => Some (4,
	Move R_X2 (Var R_X21)
)

(* 0x0015eb54: mov x1,x20 *)
(*    1436500: mov x1,x20 *)
| 0x15eb54 => Some (4,
	Move R_X1 (Var R_X20)
)

(* 0x0015eb58: mov x0,x19 *)
(*    1436504: mov x0,x19 *)
| 0x15eb58 => Some (4,
	Move R_X0 (Var R_X19)
)

(* 0x0015eb5c: cbz w3,0x0015eb70 *)
(*    1436508: cbz w3,0x0015eb70 *)
| 0x15eb5c => Some (4,
	Move (V_TEMP 0x18a80) (BinOp OP_EQ (Extract 31 0 (Var R_X3)) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18a80))) (
		Jmp (Word 0x15eb70 64)
	) (* else *) (
		Nop
	)
)

(* 0x0015eb60: bl 0x0015f004 *)
(*    1436512: bl 0x0015f004 *)
| 0x15eb60 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x15eb60 64) (Word 0x4 64)) $;
	Jmp (Word 0x15f004 64)
)

(* 0x0015eb64: cbz w0,0x0015eb8c *)
(*    1436516: cbz w0,0x0015eb8c *)
| 0x15eb64 => Some (4,
	Move (V_TEMP 0x18a80) (BinOp OP_EQ (Extract 31 0 (Var R_X0)) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18a80))) (
		Jmp (Word 0x15eb8c 64)
	) (* else *) (
		Nop
	)
)

(* 0x0015eb68: add x19,x19,#0x1 *)
(*    1436520: add x19,x19,#0x1 *)
| 0x15eb68 => Some (4,
	Move (V_TEMP 0x11a80) (Word 0x1 64) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11a80))) (Var R_X19))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11a80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X19) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X19) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11a80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x11b80) (BinOp OP_PLUS (Var R_X19) (Var (V_TEMP 0x11a80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_X19 (Var (V_TEMP 0x11b80))
)

(* 0x0015eb6c: b 0x0015eb4c *)
(*    1436524: b 0x0015eb4c *)
| 0x15eb6c => Some (4,
	Jmp (Word 0x15eb4c 64)
)

(* 0x0015eb70: ldr x21,[sp, #0x20] *)
(*    1436528: ldr x21,[sp, #0x20] *)
| 0x15eb70 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move R_X21 (Load (Var V_MEM64) (Var (V_TEMP 0x6100)) LittleE 8)
)

(* 0x0015eb74: mov x0,#0x0 *)
(*    1436532: mov x0,#0x0 *)
| 0x15eb74 => Some (4,
	Move R_X0 (Word 0x0 64)
)

(* 0x0015eb78: b 0x0015eb80 *)
(*    1436536: b 0x0015eb80 *)
| 0x15eb78 => Some (4,
	Jmp (Word 0x15eb80 64)
)

(* 0x0015eb7c: mov x0,x19 *)
(*    1436540: mov x0,x19 *)
| 0x15eb7c => Some (4,
	Move R_X0 (Var R_X19)
)

(* 0x0015eb80: ldp x19,x20,[sp, #0x10] *)
(*    1436544: ldp x19,x20,[sp, #0x10] *)
| 0x15eb80 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X19 (Var (V_TEMP 0x24180)) $;
	Move R_X20 (Var (V_TEMP 0x24300))
)

(* 0x0015eb84: ldp x29,x30,[sp], #0x30 *)
(*    1436548: ldp x29,x30,[sp], #0x30 *)
| 0x15eb84 => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x30 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x0015eb88: ret *)
(*    1436552: ret *)
| 0x15eb88 => Some (4,
	Move R_PC (Var R_X30) $;
	Jmp (Var R_PC)
)

(* 0x0015eb8c: ldr x21,[sp, #0x20] *)
(*    1436556: ldr x21,[sp, #0x20] *)
| 0x15eb8c => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move R_X21 (Load (Var V_MEM64) (Var (V_TEMP 0x6100)) LittleE 8)
)

(* 0x0015eb90: mov x0,x19 *)
(*    1436560: mov x0,x19 *)
| 0x15eb90 => Some (4,
	Move R_X0 (Var R_X19)
)

(* 0x0015eb94: b 0x0015eb80 *)
(*    1436564: b 0x0015eb80 *)
| 0x15eb94 => Some (4,
	Jmp (Word 0x15eb80 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm8typctx strcasestr_armv8.
Proof. Picinae_typecheck. Qed.
