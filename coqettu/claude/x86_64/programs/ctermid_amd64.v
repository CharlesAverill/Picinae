(* Automatically generated with pcode2coq
arch: amd64
file: ld-musl-x86_64.so.1
SHA256: cc3e02006173e4d7c11c5d37deded8749cfe7786f71a70a5c87fa6f509714647
function: ctermid
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition ctermid_amd64 : program := fun _ a => match a with

(* 0x0016b28a: TEST RDI,RDI *)
(*    1487498: TEST RDI,RDI *)
| 0x16b28a => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x70280) (BinOp OP_AND (Var R_RDI) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0x70280)) (Word 0x0 64))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x70280)) (Word 0x0 64))) $;
	Move (V_TEMP 0x2c180) (BinOp OP_AND (Var (V_TEMP 0x70280)) (Word 0xff 64)) $;
	Move (V_TEMP 0x2c200) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x2c180)))) $;
	Move (V_TEMP 0x2c280) (BinOp OP_AND (Var (V_TEMP 0x2c200)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0x2c280)) (Word 0x0 8)))
)

(* 0x0016b28d: JZ 0x0016b29b *)
(*    1487501: JZ 0x0016b29b *)
| 0x16b28d => Some (2,
	If (Cast CAST_LOW 1 (Var R_ZF)) (
		Jmp (Word 0x16b29b 64)
	) (* else *) (
		Nop
	)
)

(* 0x0016b28f: LEA RSI,[0x1a2213] *)
(*    1487503: LEA RSI,[0x1a2213] *)
| 0x16b28f => Some (7,
	Move R_RSI (Word 0x1a2213 64)
)

(* 0x0016b296: JMP 0x001659c7 *)
(*    1487510: JMP 0x001659c7 *)
| 0x16b296 => Some (5,
	Jmp (Word 0x1659c7 64)
)

(* 0x0016b29b: LEA RAX,[0x1a2213] *)
(*    1487515: LEA RAX,[0x1a2213] *)
| 0x16b29b => Some (7,
	Move R_RAX (Word 0x1a2213 64)
)

(* 0x0016b2a2: RET *)
(*    1487522: RET *)
| 0x16b2a2 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx ctermid_amd64.
Proof. Picinae_typecheck. Qed.
