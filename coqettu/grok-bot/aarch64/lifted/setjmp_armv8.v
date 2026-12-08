(* Automatically generated with pcode2coq
arch: armv8
file: ld-musl-aarch64.so.1
SHA256: 4723e4caefd84b40d4164d62762360d3e7ab0b968eae16ea4aa6781e6d59141e
function: setjmp
*)

Require Import Picinae_armv8.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition setjmp_armv8 : program := fun _ a => match a with

(* 0x00151c0c: stp x19,x20,[x0] *)
(*    1383436: stp x19,x20,[x0] *)
| 0x151c0c => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X19) $;
	Move (V_TEMP 0x39f80) (Var R_X20) $;
	Move (V_TEMP 0x7800) (Var R_X0) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7800)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7800)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x00151c10: stp x21,x22,[x0, #0x10] *)
(*    1383440: stp x21,x22,[x0, #0x10] *)
| 0x151c10 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X21) $;
	Move (V_TEMP 0x39f80) (Var R_X22) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x10 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x00151c14: stp x23,x24,[x0, #0x20] *)
(*    1383444: stp x23,x24,[x0, #0x20] *)
| 0x151c14 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X23) $;
	Move (V_TEMP 0x39f80) (Var R_X24) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x20 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x00151c18: stp x25,x26,[x0, #0x30] *)
(*    1383448: stp x25,x26,[x0, #0x30] *)
| 0x151c18 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X25) $;
	Move (V_TEMP 0x39f80) (Var R_X26) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x30 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x00151c1c: stp x27,x28,[x0, #0x40] *)
(*    1383452: stp x27,x28,[x0, #0x40] *)
| 0x151c1c => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X27) $;
	Move (V_TEMP 0x39f80) (Var R_X28) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x40 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x00151c20: stp x29,x30,[x0, #0x50] *)
(*    1383456: stp x29,x30,[x0, #0x50] *)
| 0x151c20 => Some (4,
	Move (V_TEMP 0x39f00) (Var R_X29) $;
	Move (V_TEMP 0x39f80) (Var R_X30) $;
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x50 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f00))) LittleE 8) $;
	Move (V_TEMP 0x3a000) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x3a000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x39f80))) LittleE 8)
)

(* 0x00151c24: mov x2,sp *)
(*    1383460: mov x2,sp *)
| 0x151c24 => Some (4,
	Move R_X2 (Var R_SP)
)

(* 0x00151c28: str x2,[x0, #0x68] *)
(*    1383464: str x2,[x0, #0x68] *)
| 0x151c28 => Some (4,
	Move (V_TEMP 0x6100) (BinOp OP_PLUS (Var R_X0) (Word 0x68 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x6100)) (Cast CAST_UNSIGNED 64 (Var R_X2)) LittleE 8)
)

(* 0x00151c2c: stp d8,d9,[x0, #0x70] *)
(*    1383468: stp d8,d9,[x0, #0x70] *)
| 0x151c2c => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x70 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Extract 63 0 (Var R_Z8))) LittleE 8) $;
	Move (V_TEMP 0x139880) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x139880)) (Cast CAST_UNSIGNED 64 (Extract 63 0 (Var R_Z9))) LittleE 8)
)

(* 0x00151c30: stp d10,d11,[x0, #0x80] *)
(*    1383472: stp d10,d11,[x0, #0x80] *)
| 0x151c30 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x80 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Extract 63 0 (Var R_Z10))) LittleE 8) $;
	Move (V_TEMP 0x139880) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x139880)) (Cast CAST_UNSIGNED 64 (Extract 63 0 (Var R_Z11))) LittleE 8)
)

(* 0x00151c34: stp d12,d13,[x0, #0x90] *)
(*    1383476: stp d12,d13,[x0, #0x90] *)
| 0x151c34 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0x90 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Extract 63 0 (Var R_Z12))) LittleE 8) $;
	Move (V_TEMP 0x139880) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x139880)) (Cast CAST_UNSIGNED 64 (Extract 63 0 (Var R_Z13))) LittleE 8)
)

(* 0x00151c38: stp d14,d15,[x0, #0xa0] *)
(*    1383480: stp d14,d15,[x0, #0xa0] *)
| 0x151c38 => Some (4,
	Move (V_TEMP 0x7780) (BinOp OP_PLUS (Var R_X0) (Word 0xa0 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x7780)) (Cast CAST_UNSIGNED 64 (Extract 63 0 (Var R_Z14))) LittleE 8) $;
	Move (V_TEMP 0x139880) (BinOp OP_PLUS (Var (V_TEMP 0x7780)) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x139880)) (Cast CAST_UNSIGNED 64 (Extract 63 0 (Var R_Z15))) LittleE 8)
)

(* 0x00151c3c: mov x0,#0x0 *)
(*    1383484: mov x0,#0x0 *)
| 0x151c3c => Some (4,
	Move R_X0 (Word 0x0 64)
)

(* 0x00151c40: ret *)
(*    1383488: ret *)
| 0x151c40 => Some (4,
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

Theorem welltyped: welltyped_prog arm8typctx setjmp_armv8.
Proof. Picinae_typecheck. Qed.
