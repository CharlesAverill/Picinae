(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: lcm_not_zero
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_lcm_not_zero_amd64 : program := fun _ a => match a with

(* 0xffffffff81627580: PUSH R12 *)
(* 18446744071585297792: PUSH R12 *)
| 0xffffffff81627580 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R12) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81627582: MOV R12,RDI *)
(* 18446744071585297794: MOV R12,RDI *)
| 0xffffffff81627582 => Some (3,
	Move R_R12 (Var R_RDI)
)

(* 0xffffffff81627585: PUSH RBX *)
(* 18446744071585297797: PUSH RBX *)
| 0xffffffff81627585 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81627586: MOV RBX,RSI *)
(* 18446744071585297798: MOV RBX,RSI *)
| 0xffffffff81627586 => Some (3,
	Move R_RBX (Var R_RSI)
)

(* 0xffffffff81627589: TEST RDI,RDI *)
(* 18446744071585297801: TEST RDI,RDI *)
| 0xffffffff81627589 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RDI) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8162758c: JZ 0xffffffff816275b2 *)
(* 18446744071585297804: JZ 0xffffffff816275b2 *)
| 0xffffffff8162758c => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff816275b2 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff8162758e: TEST RSI,RSI *)
(* 18446744071585297806: TEST RSI,RSI *)
| 0xffffffff8162758e => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RSI) (Var R_RSI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81627591: JZ 0xffffffff816275b2 *)
(* 18446744071585297809: JZ 0xffffffff816275b2 *)
| 0xffffffff81627591 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff816275b2 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81627593: CALL 0xffffffff81627490 *)
(* 18446744071585297811: CALL 0xffffffff81627490 *)
| 0xffffffff81627593 => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0xffffffff81627598 64) LittleE 8) $;
	Jmp (Word 0xffffffff81627490 64)
)

(* 0xffffffff81627598: XOR EDX,EDX *)
(* 18446744071585297816: XOR EDX,EDX *)
| 0xffffffff81627598 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_XOR (Extract 31 0 (Var R_RDX)) (Extract 31 0 (Var R_RDX)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8162759a: MOV R8,RAX *)
(* 18446744071585297818: MOV R8,RAX *)
| 0xffffffff8162759a => Some (3,
	Move R_R8 (Var R_RAX)
)

(* 0xffffffff8162759d: MOV RAX,R12 *)
(* 18446744071585297821: MOV RAX,R12 *)
| 0xffffffff8162759d => Some (3,
	Move R_RAX (Var R_R12)
)

(* 0xffffffff816275a0: DIV R8 *)
(* 18446744071585297824: DIV R8 *)
| 0xffffffff816275a0 => Some (3,
	Move (V_TEMP 0x88600) (Cast CAST_UNSIGNED 128 (Var R_R8)) $;
	Move (V_TEMP 0x88700) (Cast CAST_UNSIGNED 128 (Var R_RDX)) $;
	Move (V_TEMP 0x88800) (BinOp OP_LSHIFT (Var (V_TEMP 0x88700)) (Word 64 128)) $;
	Move (V_TEMP 0x88900) (Cast CAST_UNSIGNED 128 (Var R_RAX)) $;
	Move (V_TEMP 0x88b00) (BinOp OP_OR (Var (V_TEMP 0x88800)) (Var (V_TEMP 0x88900))) $;
	Move (V_TEMP 0x88d00) (BinOp OP_DIVIDE (Var (V_TEMP 0x88b00)) (Var (V_TEMP 0x88600))) $;
	Move R_RAX (Extract 63 0 (Var (V_TEMP 0x88d00))) $;
	Move (V_TEMP 0x89000) (BinOp OP_MOD (Var (V_TEMP 0x88b00)) (Var (V_TEMP 0x88600))) $;
	Move R_RDX (Extract 63 0 (Var (V_TEMP 0x89000)))
)

(* 0xffffffff816275a3: IMUL RAX,RBX *)
(* 18446744071585297827: IMUL RAX,RBX *)
| 0xffffffff816275a3 => Some (4,
	Move (V_TEMP 0x96800) (Cast CAST_SIGNED 128 (Var R_RAX)) $;
	Move (V_TEMP 0x96900) (Cast CAST_SIGNED 128 (Var R_RBX)) $;
	Move (V_TEMP 0x96b00) (BinOp OP_TIMES (Var (V_TEMP 0x96800)) (Var (V_TEMP 0x96900))) $;
	Move R_RAX (BinOp OP_TIMES (Var R_RAX) (Var R_RBX)) $;
	Move (V_TEMP 0x96e00) (Extract 127 64 (Var (V_TEMP 0x96b00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 128 (Var R_RAX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x96b00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF)))
)

(* 0xffffffff816275a7: TEST RAX,RAX *)
(* 18446744071585297831: TEST RAX,RAX *)
| 0xffffffff816275a7 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RAX) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816275aa: CMOVZ RAX,RBX *)
(* 18446744071585297834: CMOVZ RAX,RBX *)
| 0xffffffff816275aa => Some (4,
	Move (V_TEMP 0x7b800) (Var R_RBX) $;
	Move (V_TEMP 0x7b900) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x7b900))) (
		Jmp (Word 0xffffffff816275ae 64)
	) (* else *) (
		Nop
	) $;
	Move R_RAX (Var (V_TEMP 0x7b800))
)

(* 0xffffffff816275ae: POP RBX *)
(* 18446744071585297838: POP RBX *)
| 0xffffffff816275ae => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff816275af: POP R12 *)
(* 18446744071585297839: POP R12 *)
| 0xffffffff816275af => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff816275b1: RET *)
(* 18446744071585297841: RET *)
| 0xffffffff816275b1 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff816275b2: TEST RBX,RBX *)
(* 18446744071585297842: TEST RBX,RBX *)
| 0xffffffff816275b2 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RBX) (Var R_RBX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816275b5: MOV RAX,RBX *)
(* 18446744071585297845: MOV RAX,RBX *)
| 0xffffffff816275b5 => Some (3,
	Move R_RAX (Var R_RBX)
)

(* 0xffffffff816275b8: POP RBX *)
(* 18446744071585297848: POP RBX *)
| 0xffffffff816275b8 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff816275b9: CMOVZ RAX,R12 *)
(* 18446744071585297849: CMOVZ RAX,R12 *)
| 0xffffffff816275b9 => Some (4,
	Move (V_TEMP 0x7b800) (Var R_R12) $;
	Move (V_TEMP 0x7b900) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x7b900))) (
		Jmp (Word 0xffffffff816275bd 64)
	) (* else *) (
		Nop
	) $;
	Move R_RAX (Var (V_TEMP 0x7b800))
)

(* 0xffffffff816275bd: POP R12 *)
(* 18446744071585297853: POP R12 *)
| 0xffffffff816275bd => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff816275bf: RET *)
(* 18446744071585297855: RET *)
| 0xffffffff816275bf => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_lcm_not_zero_amd64.
Proof. Picinae_typecheck. Qed.
