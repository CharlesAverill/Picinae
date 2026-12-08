(* lifted with the private overlay tools/lifter/pcode2coq_private.py *)
(* Automatically generated with pcode2coq
arch: amd64
file: ld-musl-x86_64.so.1
SHA256: cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
function: nanl
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition nanl_amd64 : program := fun _ a => match a with

(* 0x00151fdd: FLD float ptr [0x001a0c5c] *)
(*    1384413: FLD float ptr [0x001a0c5c] *)
| 0x151fdd => Some (6,
	Nop (* x87 bookkeeping: FPUInstructionPointer *) $;
	Move (V_TEMP 0x30a00) (Var R_ST7) $;
	Move R_ST7 (Var R_ST6) $;
	Move R_ST6 (Var R_ST5) $;
	Move R_ST5 (Var R_ST4) $;
	Move R_ST4 (Var R_ST3) $;
	Move R_ST3 (Var R_ST2) $;
	Move R_ST2 (Var R_ST1) $;
	Move R_ST1 (Var R_ST0) $;
	Move R_ST0 (Var (V_TEMP 0x30a00)) $;
	Move (V_TEMP 0xfff00000) (Load (Var V_MEM64) (Word 0x1a0c5c 64) LittleE 4) $;
	Move R_ST0 (BinOp OP_OR (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 80 (BinOp OP_RSHIFT (Var (V_TEMP 0xfff00000)) (Word 31 32))) (Word 79 80)) (Ite (BinOp OP_EQ (Cast CAST_UNSIGNED 80 (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xfff00000)) (Word 23 32)) (Word 255 32))) (Word 255 80)) (Ite (BinOp OP_EQ (Cast CAST_UNSIGNED 80 (BinOp OP_AND (Var (V_TEMP 0xfff00000)) (Word 8388607 32))) (Word 0 80)) (BinOp OP_OR (BinOp OP_LSHIFT (Word 32767 80) (Word 64 80)) (Word 9223372036854775808 80)) (BinOp OP_OR (BinOp OP_LSHIFT (Word 32767 80) (Word 64 80)) (BinOp OP_OR (BinOp OP_OR (Word 9223372036854775808 80) (Word 4611686018427387904 80)) (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 80 (BinOp OP_AND (Var (V_TEMP 0xfff00000)) (Word 8388607 32))) (Word 40 80))))) (Ite (BinOp OP_EQ (Cast CAST_UNSIGNED 80 (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xfff00000)) (Word 23 32)) (Word 255 32))) (Word 0 80)) (Ite (BinOp OP_EQ (Cast CAST_UNSIGNED 80 (BinOp OP_AND (Var (V_TEMP 0xfff00000)) (Word 8388607 32))) (Word 0 80)) (Word 0 80) (BinOp OP_OR (BinOp OP_LSHIFT (BinOp OP_PLUS (UnOp OP_BITWIDTH (Cast CAST_UNSIGNED 80 (BinOp OP_AND (Var (V_TEMP 0xfff00000)) (Word 8388607 32)))) (Word 16233 80)) (Word 64 80)) (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 80 (BinOp OP_AND (Var (V_TEMP 0xfff00000)) (Word 8388607 32))) (BinOp OP_MINUS (Word 64 80) (UnOp OP_BITWIDTH (Cast CAST_UNSIGNED 80 (BinOp OP_AND (Var (V_TEMP 0xfff00000)) (Word 8388607 32)))))))) (BinOp OP_OR (BinOp OP_LSHIFT (BinOp OP_PLUS (Cast CAST_UNSIGNED 80 (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xfff00000)) (Word 23 32)) (Word 255 32))) (Word 16256 80)) (Word 64 80)) (BinOp OP_OR (Word 9223372036854775808 80) (BinOp OP_LSHIFT (Cast CAST_UNSIGNED 80 (BinOp OP_AND (Var (V_TEMP 0xfff00000)) (Word 8388607 32))) (Word 40 80)))))))
)

(* 0x00151fe3: RET *)
(*    1384419: RET *)
| 0x151fe3 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx nanl_amd64.
Proof. Picinae_typecheck. Qed.
