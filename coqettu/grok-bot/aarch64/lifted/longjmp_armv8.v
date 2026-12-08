(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: longjmp
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition longjmp_armv8 : program := fun _ a => match a with

(* 0x00151bd0: ldp x19,x20,[x0] *)
(*    1383376: ldp x19,x20,[x0] *)
| 0x151bd0 => Some (4,
	Move (V_TEMP 0x7800) (Var R_X0) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7800)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7800)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X19 (Var (V_TEMP 0x24180)) $;
	Move R_X20 (Var (V_TEMP 0x24300))
)

(* 0x00151bd4: ldp x21,x22,[x0, #0x10] *)
(*    1383380: ldp x21,x22,[x0, #0x10] *)
| 0x151bd4 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x10 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X21 (Var (V_TEMP 0x24180)) $;
	Move R_X22 (Var (V_TEMP 0x24300))
)

(* 0x00151bd8: ldp x23,x24,[x0, #0x20] *)
(*    1383384: ldp x23,x24,[x0, #0x20] *)
| 0x151bd8 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x20 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X23 (Var (V_TEMP 0x24180)) $;
	Move R_X24 (Var (V_TEMP 0x24300))
)

(* 0x00151bdc: ldp x25,x26,[x0, #0x30] *)
(*    1383388: ldp x25,x26,[x0, #0x30] *)
| 0x151bdc => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x30 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X25 (Var (V_TEMP 0x24180)) $;
	Move R_X26 (Var (V_TEMP 0x24300))
)

(* 0x00151be0: ldp x27,x28,[x0, #0x40] *)
(*    1383392: ldp x27,x28,[x0, #0x40] *)
| 0x151be0 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x40 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X27 (Var (V_TEMP 0x24180)) $;
	Move R_X28 (Var (V_TEMP 0x24300))
)

(* 0x00151be4: ldp x29,x30,[x0, #0x50] *)
(*    1383396: ldp x29,x30,[x0, #0x50] *)
| 0x151be4 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x50 64)) $;
	Move (V_TEMP 0x24180) (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8) $;
	Move (V_TEMP 0x24200) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move (V_TEMP 0x24300) (Load (Var V_MEM64) (Var (V_TEMP 0x24200)) LittleE 8) $;
	Move R_X29 (Var (V_TEMP 0x24180)) $;
	Move R_X30 (Var (V_TEMP 0x24300))
)

(* 0x00151be8: ldr x2,[x0, #0x68] *)
(*    1383400: ldr x2,[x0, #0x68] *)
| 0x151be8 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_X0) (Word 0x68 64)) $;
	Move R_X2 (Load (Var V_MEM64) (Var (V_TEMP 0x6100)) LittleE 8)
)

(* 0x00151bec: mov sp,x2 *)
(*    1383404: mov sp,x2 *)
| 0x151bec => Some (4,
	Move R_SP (Var R_X2)
)

(* 0x00151bf0: ldp d8,d9,[x0, #0x70] *)
(*    1383408: ldp d8,d9,[x0, #0x70] *)
| 0x151bf0 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x70 64)) $;
	Move R_Z8 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8)) (Word 0 256)) (BinOp OP_AND (Var R_Z8) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000 256))) $;
	Move R_Z8 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 64 256)) (BinOp OP_AND (Var R_Z8) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_Z8 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 128 256)) (BinOp OP_AND (Var R_Z8) (Word 0xFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256))) $;
	Move R_Z8 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 192 256)) (BinOp OP_AND (Var R_Z8) (Word 0x0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xc9980) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move R_Z9 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Load (Var V_MEM64) (Var (V_TEMP 0xc9980)) LittleE 8)) (Word 0 256)) (BinOp OP_AND (Var R_Z9) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000 256))) $;
	Move R_Z9 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 64 256)) (BinOp OP_AND (Var R_Z9) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_Z9 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 128 256)) (BinOp OP_AND (Var R_Z9) (Word 0xFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256))) $;
	Move R_Z9 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 192 256)) (BinOp OP_AND (Var R_Z9) (Word 0x0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00151bf4: ldp d10,d11,[x0, #0x80] *)
(*    1383412: ldp d10,d11,[x0, #0x80] *)
| 0x151bf4 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x80 64)) $;
	Move R_Z10 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8)) (Word 0 256)) (BinOp OP_AND (Var R_Z10) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000 256))) $;
	Move R_Z10 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 64 256)) (BinOp OP_AND (Var R_Z10) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_Z10 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 128 256)) (BinOp OP_AND (Var R_Z10) (Word 0xFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256))) $;
	Move R_Z10 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 192 256)) (BinOp OP_AND (Var R_Z10) (Word 0x0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xc9980) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move R_Z11 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Load (Var V_MEM64) (Var (V_TEMP 0xc9980)) LittleE 8)) (Word 0 256)) (BinOp OP_AND (Var R_Z11) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000 256))) $;
	Move R_Z11 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 64 256)) (BinOp OP_AND (Var R_Z11) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_Z11 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 128 256)) (BinOp OP_AND (Var R_Z11) (Word 0xFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256))) $;
	Move R_Z11 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 192 256)) (BinOp OP_AND (Var R_Z11) (Word 0x0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00151bf8: ldp d12,d13,[x0, #0x90] *)
(*    1383416: ldp d12,d13,[x0, #0x90] *)
| 0x151bf8 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x90 64)) $;
	Move R_Z12 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8)) (Word 0 256)) (BinOp OP_AND (Var R_Z12) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000 256))) $;
	Move R_Z12 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 64 256)) (BinOp OP_AND (Var R_Z12) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_Z12 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 128 256)) (BinOp OP_AND (Var R_Z12) (Word 0xFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256))) $;
	Move R_Z12 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 192 256)) (BinOp OP_AND (Var R_Z12) (Word 0x0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xc9980) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move R_Z13 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Load (Var V_MEM64) (Var (V_TEMP 0xc9980)) LittleE 8)) (Word 0 256)) (BinOp OP_AND (Var R_Z13) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000 256))) $;
	Move R_Z13 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 64 256)) (BinOp OP_AND (Var R_Z13) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_Z13 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 128 256)) (BinOp OP_AND (Var R_Z13) (Word 0xFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256))) $;
	Move R_Z13 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 192 256)) (BinOp OP_AND (Var R_Z13) (Word 0x0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00151bfc: ldp d14,d15,[x0, #0xa0] *)
(*    1383420: ldp d14,d15,[x0, #0xa0] *)
| 0x151bfc => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0xa0 64)) $;
	Move R_Z14 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Load (Var V_MEM64) (Var (V_TEMP 0x7780)) LittleE 8)) (Word 0 256)) (BinOp OP_AND (Var R_Z14) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000 256))) $;
	Move R_Z14 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 64 256)) (BinOp OP_AND (Var R_Z14) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_Z14 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 128 256)) (BinOp OP_AND (Var R_Z14) (Word 0xFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256))) $;
	Move R_Z14 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 192 256)) (BinOp OP_AND (Var R_Z14) (Word 0x0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256))) $;
	Move (V_TEMP 0xc9980) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move R_Z15 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Load (Var V_MEM64) (Var (V_TEMP 0xc9980)) LittleE 8)) (Word 0 256)) (BinOp OP_AND (Var R_Z15) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000 256))) $;
	Move R_Z15 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 64 256)) (BinOp OP_AND (Var R_Z15) (Word 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF 256))) $;
	Move R_Z15 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 128 256)) (BinOp OP_AND (Var R_Z15) (Word 0xFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256))) $;
	Move R_Z15 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 256 (Word 0x0 64)) (Word 192 256)) (BinOp OP_AND (Var R_Z15) (Word 0x0000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF 256)))
)

(* 0x00151c00: cmp w1,#0x0 *)
(*    1383424: cmp w1,#0x0 *)
| 0x151c00 => Some (4,
	Move (V_TEMP 0x1c500) (Word 0x0 32) $;
	Move R_TMPCY (Cast CAST_UNSIGNED 8 (BinOp OP_LE (Word 0x0 32) (Extract 31 0 (Var R_X1)))) $;
	Move R_TMPOV (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_X1)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_X1)) (Word 0x0 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_X1)) (Word 0x0 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 32) (Word 31 32)) (Word 1 32))) (Word 1 32)))) $;
	Move (V_TEMP 0x1c600) (BinOp OP_MINUS (Extract 31 0 (Var R_X1)) (Var (V_TEMP 0x1c500))) $;
	Move R_TMPNG (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x1c600)) (Word 0x0 32))) $;
	Move R_TMPZR (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x1c600)) (Word 0x0 32))) $;
	Move R_NG (Var R_TMPNG) $;
	Move R_ZR (Var R_TMPZR) $;
	Move R_CY (Var R_TMPCY) $;
	Move R_OV (Var R_TMPOV)
)

(* 0x00151c04: csinc w0,w1,wzr,ne *)
(*    1383428: csinc w0,w1,wzr,ne *)
| 0x151c04 => Some (4,
	Move (V_TEMP 0x1680) (BinOp OP_XOR (Var R_ZR) (Word 1 8)) $;
	Move (V_TEMP 0x0) (Word 0x0 32) $;
	Move (V_TEMP 0x1e280) (Extract 31 0 (Var R_X1)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1680))) (
		Nop
	) (* else *) (
	Move (V_TEMP 0x1e280) (BinOp OP_PLUS (Var (V_TEMP 0x0)) (Word 0x1 32))
	) $;
	Move R_X0 (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x1e280)))
)

(* 0x00151c08: br x30 *)
(*    1383432: br x30 *)
| 0x151c08 => Some (4,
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

Theorem welltyped: welltyped_prog arm8typctx longjmp_armv8.
Proof. Picinae_typecheck. Qed.
