(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: a64l
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition a64l_armv8 : program := fun _ a => match a with

(* 0x0013b0e4: stp x29,x30,[sp, #-0x30]! *)
(*    1290468: stp x29,x30,[sp, #-0x30]! *)
| 0x13b0e4 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0xffffffffffffffd0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_SP) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var R_SP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0013b0e8: mov x29,sp *)
(*    1290472: mov x29,sp *)
| 0x13b0e8 => Some (4,
	Move R_X29 (Var R_SP)
)

(* 0x0013b0ec: stp x19,x20,[sp, #0x10] *)
(*    1290476: stp x19,x20,[sp, #0x10] *)
| 0x13b0ec => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X19) $;
	Move (V_TEMP 0x39f80) (Var R_X20) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0013b0f0: mov x20,x0 *)
(*    1290480: mov x20,x0 *)
| 0x13b0f0 => Some (4,
	Move R_X20 (Var R_X0)
)

(* 0x0013b0f4: mov w19,#0x0 *)
(*    1290484: mov w19,#0x0 *)
| 0x13b0f4 => Some (4,
	Move R_X19 (Word 0x0 64)
)

(* 0x0013b0f8: stp x21,x22,[sp, #0x20] *)
(*    1290488: stp x21,x22,[sp, #0x20] *)
| 0x13b0f8 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X21) $;
	Move (V_TEMP 0x39f80) (Var R_X22) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x0013b0fc: adrp x22,0x19d000 *)
(*    1290492: adrp x22,0x19d000 *)
| 0x13b0fc => Some (4,
	Move R_X22 (Word 0x19d000 64)
)

(* 0x0013b100: add x22,x22,#0xab0 *)
(*    1290496: add x22,x22,#0xab0 *)
| 0x13b100 => Some (4,
	Move (V_TEMP 0x11a80) (Word 0xab0 64) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X22) (Var (V_TEMP 0x11a80))) (Var R_X22))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X22) (Var (V_TEMP 0x11a80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X22) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X22) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11a80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x11b80) (BinOp OP_PLUS (Var R_X22) (Var (V_TEMP 0x11a80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_X22 (Var (V_TEMP 0x11b80))
)

(* 0x0013b104: mov w21,#0x0 *)
(*    1290500: mov w21,#0x0 *)
| 0x13b104 => Some (4,
	Move R_X21 (Word 0x0 64)
)

(* 0x0013b108: ldrb w1,[x20] *)
(*    1290504: ldrb w1,[x20] *)
| 0x13b108 => Some (4,
	Move (V_TEMP 0x6280) (Var R_X20) $;
	Move (V_TEMP 0x25000) (Load (Var V_MEM64) (Var (V_TEMP 0x6280)) LittleE 1) $;
	Move R_X1 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x25000)))
)

(* 0x0013b10c: cbz w1,0x0013b138 *)
(*    1290508: cbz w1,0x0013b138 *)
| 0x13b10c => Some (4,
	Move (V_TEMP 0x18a80) (BinOp OP_EQ (Extract 31 0 (Var R_X1)) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18a80))) (
		Jmp (Word 0x13b138 64)
	) (* else *) (
		Nop
	)
)

(* 0x0013b110: mov x0,x22 *)
(*    1290512: mov x0,x22 *)
| 0x13b110 => Some (4,
	Move R_X0 (Var R_X22)
)

(* 0x0013b114: bl 0x0015ebcc *)
(*    1290516: bl 0x0015ebcc *)
| 0x13b114 => Some (4,
	Move R_X30 (BinOp OP_PLUS (Word 0x13b114 64) (Word 0x4 64)) $;
	Jmp (Word 0x15ebcc 64)
)

(* 0x0013b118: cbz x0,0x0013b138 *)
(*    1290520: cbz x0,0x0013b138 *)
| 0x13b118 => Some (4,
	Move (V_TEMP 0x18b00) (BinOp OP_EQ (Var R_X0) (Word 0x0 64)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x18b00))) (
		Jmp (Word 0x13b138 64)
	) (* else *) (
		Nop
	)
)

(* 0x0013b11c: sub x1,x0,x22 *)
(*    1290524: sub x1,x0,x22 *)
| 0x13b11c => Some (4,
	Move R_X1 (BinOp OP_MINUS (Var R_X0) (Var R_X22))
)

(* 0x0013b120: add x20,x20,#0x1 *)
(*    1290528: add x20,x20,#0x1 *)
| 0x13b120 => Some (4,
	Move (V_TEMP 0x11a80) (Word 0x1 64) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_X20) (Var (V_TEMP 0x11a80))) (Var R_X20))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_X20) (Var (V_TEMP 0x11a80))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X20) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_X20) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11a80)) (Word 63 64)) (Word 1 64))) (Word 1 64)))) $;
	Move (V_TEMP 0x11b80) (BinOp OP_PLUS (Var R_X20) (Var (V_TEMP 0x11a80))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11b80)) (Word 0x0 64))) $;
	Move R_X20 (Var (V_TEMP 0x11b80))
)

(* 0x0013b124: lsl w1,w1,w19 *)
(*    1290532: lsl w1,w1,w19 *)
| 0x13b124 => Some (4,
	Move (V_TEMP 0x27680) (BinOp OP_AND (Extract 31 0 (Var R_X19)) (Word 0x1f 32)) $;
	Move (V_TEMP 0x27780) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x27680))) $;
	Move (V_TEMP 0x27880) (BinOp OP_LSHIFT (Extract 31 0 (Var R_X1)) (Cast CAST_LOW 32 (Var (V_TEMP 0x27780)))) $;
	Move R_X1 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x27880)))
)

(* 0x0013b128: add w19,w19,#0x6 *)
(*    1290536: add w19,w19,#0x6 *)
| 0x13b128 => Some (4,
	Move (V_TEMP 0x11680) (Word 0x6 32) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_X19)) (Var (V_TEMP 0x11680))) (Extract 31 0 (Var R_X19)))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_X19)) (Var (V_TEMP 0x11680))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_X19)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_X19)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x11680)) (Word 31 32)) (Word 1 32))) (Word 1 32)))) $;
	Move (V_TEMP 0x11780) (BinOp OP_PLUS (Extract 31 0 (Var R_X19)) (Var (V_TEMP 0x11680))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x11780)) (Word 0x0 32))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x11780)) (Word 0x0 32))) $;
	Move R_X19 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x11780)))
)

(* 0x0013b12c: orr w21,w21,w1 *)
(*    1290540: orr w21,w21,w1 *)
| 0x13b12c => Some (4,
	Move (V_TEMP 0x2d000) (BinOp OP_OR (Extract 31 0 (Var R_X21)) (Extract 31 0 (Var R_X1))) $;
	Move R_X21 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x2d000)))
)

(* 0x0013b130: cmp w19,#0x24 *)
(*    1290544: cmp w19,#0x24 *)
| 0x13b130 => Some (4,
	Move (V_TEMP 0x1c500) (Word 0x24 32) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LE (Word 0x24 32) (Extract 31 0 (Var R_X19)))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_X19)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_X19)) (Word 0x24 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_X19)) (Word 0x24 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x24 32) (Word 31 32)) (Word 1 32))) (Word 1 32)))) $;
	Move (V_TEMP 0x1c600) (BinOp OP_MINUS (Extract 31 0 (Var R_X19)) (Var (V_TEMP 0x1c500))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x1c600)) (Word 0x0 32))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x1c600)) (Word 0x0 32))) $;
	Move R_NG (Var R_TMPNG) $;
	Move R_ZR (Var R_TMPZR) $;
	Move R_CY (Var R_TMPCY) $;
	Move R_OV (Var R_TMPOV)
)

(* 0x0013b134: b.ne 0x0013b108 *)
(*    1290548: b.ne 0x0013b108 *)
| 0x13b134 => Some (4,
	Move (V_TEMP 0xa00) (BinOp OP_XOR (Var R_ZR) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xa00))) (
		Jmp (Word 0x13b108 64)
	) (* else *) (
		Nop
	)
)

(* 0x0013b138: sxtw x0,w21 *)
(*    1290552: sxtw x0,w21 *)
| 0x13b138 => Some (4,
	Move R_X0 (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_X21)))
)

(* 0x0013b13c: ldp x19,x20,[sp, #0x10] *)
(*    1290556: ldp x19,x20,[sp, #0x10] *)
| 0x13b13c => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x10 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X19 (Var (V_TEMP 0x24180)) $;
	Move R_X20 (Var (V_TEMP 0x24300))
)

(* 0x0013b140: ldp x21,x22,[sp, #0x20] *)
(*    1290560: ldp x21,x22,[sp, #0x20] *)
| 0x13b140 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_SP) (Word 0x20 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X21 (Var (V_TEMP 0x24180)) $;
	Move R_X22 (Var (V_TEMP 0x24300))
)

(* 0x0013b144: ldp x29,x30,[sp], #0x30 *)
(*    1290564: ldp x29,x30,[sp], #0x30 *)
| 0x13b144 => Some (4,
	Move (V_TEMP 0x7880) (Var R_SP) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Word 0x30 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7880)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7880)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x0013b148: ret *)
(*    1290568: ret *)
| 0x13b148 => Some (4,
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

Theorem welltyped: welltyped_prog arm8typctx a64l_armv8.
Proof. Picinae_typecheck. Qed.
