(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: int_pow
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_int_pow_amd64 : program := fun _ a => match a with

(* 0xffffffff81627640: MOV EAX,0x1 *)
(* 18446744071585297984: MOV EAX,0x1 *)
| 0xffffffff81627640 => Some (5,
	Move R_RAX (Word 0x1 64)
)

(* 0xffffffff81627645: TEST ESI,ESI *)
(* 18446744071585297989: TEST ESI,ESI *)
| 0xffffffff81627645 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Extract 31 0 (Var R_RSI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81627647: JZ 0xffffffff8162765c *)
(* 18446744071585297991: JZ 0xffffffff8162765c *)
| 0xffffffff81627647 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff8162765c 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81627649: TEST SIL,0x1 *)
(* 18446744071585297993: TEST SIL,0x1 *)
| 0xffffffff81627649 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe4f00) (BinOp OP_AND (Extract 7 0 (Var R_RSI)) (Word 0x1 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4f00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8162764d: JZ 0xffffffff81627653 *)
(* 18446744071585297997: JZ 0xffffffff81627653 *)
| 0xffffffff8162764d => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81627653 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff8162764f: IMUL RAX,RDI *)
(* 18446744071585297999: IMUL RAX,RDI *)
| 0xffffffff8162764f => Some (4,
	Move (V_TEMP 0x96800) (Cast CAST_SIGNED 128 (Var R_RAX)) $;
	Move (V_TEMP 0x96900) (Cast CAST_SIGNED 128 (Var R_RDI)) $;
	Move (V_TEMP 0x96b00) (BinOp OP_TIMES (Var (V_TEMP 0x96800)) (Var (V_TEMP 0x96900))) $;
	Move R_RAX (BinOp OP_TIMES (Var R_RAX) (Var R_RDI)) $;
	Move (V_TEMP 0x96e00) (Extract 127 64 (Var (V_TEMP 0x96b00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 128 (Var R_RAX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x96b00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF)))
)

(* 0xffffffff81627653: IMUL RDI,RDI *)
(* 18446744071585298003: IMUL RDI,RDI *)
| 0xffffffff81627653 => Some (4,
	Move (V_TEMP 0x96800) (Cast CAST_SIGNED 128 (Var R_RDI)) $;
	Move (V_TEMP 0x96900) (Cast CAST_SIGNED 128 (Var R_RDI)) $;
	Move (V_TEMP 0x96b00) (BinOp OP_TIMES (Var (V_TEMP 0x96800)) (Var (V_TEMP 0x96900))) $;
	Move R_RDI (BinOp OP_TIMES (Var R_RDI) (Var R_RDI)) $;
	Move (V_TEMP 0x96e00) (Extract 127 64 (Var (V_TEMP 0x96b00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 128 (Var R_RDI)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x96b00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF)))
)

(* 0xffffffff81627657: SHR ESI,0x1 *)
(* 18446744071585298007: SHR ESI,0x1 *)
| 0xffffffff81627657 => Some (2,
	Move (V_TEMP 0xe0f00) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0x1 32)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xe0f00)) (Word 0x0 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (BinOp OP_RSHIFT (Extract 31 0 (Var R_RSI)) (Word 0x1 32))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RSI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RSI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81627659: JNZ 0xffffffff81627649 *)
(* 18446744071585298009: JNZ 0xffffffff81627649 *)
| 0xffffffff81627659 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81627649 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff8162765b: RET *)
(* 18446744071585298011: RET *)
| 0xffffffff8162765b => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff8162765c: RET *)
(* 18446744071585298012: RET *)
| 0xffffffff8162765c => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_int_pow_amd64.
Proof. Picinae_typecheck. Qed.
