(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: lcm
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_lcm_amd64 : program := fun _ a => match a with

(* 0xffffffff81627550: TEST RDI,RDI *)
(* 18446744071585297744: TEST RDI,RDI *)
| 0xffffffff81627550 => Some (3,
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

(* 0xffffffff81627553: JZ 0xffffffff8162757d *)
(* 18446744071585297747: JZ 0xffffffff8162757d *)
| 0xffffffff81627553 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff8162757d 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81627555: PUSH R12 *)
(* 18446744071585297749: PUSH R12 *)
| 0xffffffff81627555 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R12) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81627557: XOR EAX,EAX *)
(* 18446744071585297751: XOR EAX,EAX *)
| 0xffffffff81627557 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81627559: PUSH RBX *)
(* 18446744071585297753: PUSH RBX *)
| 0xffffffff81627559 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff8162755a: MOV RBX,RSI *)
(* 18446744071585297754: MOV RBX,RSI *)
| 0xffffffff8162755a => Some (3,
	Move R_RBX (Var R_RSI)
)

(* 0xffffffff8162755d: TEST RSI,RSI *)
(* 18446744071585297757: TEST RSI,RSI *)
| 0xffffffff8162755d => Some (3,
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

(* 0xffffffff81627560: JZ 0xffffffff81627579 *)
(* 18446744071585297760: JZ 0xffffffff81627579 *)
| 0xffffffff81627560 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81627579 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81627562: MOV R12,RDI *)
(* 18446744071585297762: MOV R12,RDI *)
| 0xffffffff81627562 => Some (3,
	Move R_R12 (Var R_RDI)
)

(* 0xffffffff81627565: CALL 0xffffffff81627490 *)
(* 18446744071585297765: CALL 0xffffffff81627490 *)
| 0xffffffff81627565 => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0xffffffff8162756a 64) LittleE 8) $;
	Jmp (Word 0xffffffff81627490 64)
)

(* 0xffffffff8162756a: XOR EDX,EDX *)
(* 18446744071585297770: XOR EDX,EDX *)
| 0xffffffff8162756a => Some (2,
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

(* 0xffffffff8162756c: MOV R8,RAX *)
(* 18446744071585297772: MOV R8,RAX *)
| 0xffffffff8162756c => Some (3,
	Move R_R8 (Var R_RAX)
)

(* 0xffffffff8162756f: MOV RAX,R12 *)
(* 18446744071585297775: MOV RAX,R12 *)
| 0xffffffff8162756f => Some (3,
	Move R_RAX (Var R_R12)
)

(* 0xffffffff81627572: DIV R8 *)
(* 18446744071585297778: DIV R8 *)
| 0xffffffff81627572 => Some (3,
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

(* 0xffffffff81627575: IMUL RAX,RBX *)
(* 18446744071585297781: IMUL RAX,RBX *)
| 0xffffffff81627575 => Some (4,
	Move (V_TEMP 0x96800) (Cast CAST_SIGNED 128 (Var R_RAX)) $;
	Move (V_TEMP 0x96900) (Cast CAST_SIGNED 128 (Var R_RBX)) $;
	Move (V_TEMP 0x96b00) (BinOp OP_TIMES (Var (V_TEMP 0x96800)) (Var (V_TEMP 0x96900))) $;
	Move R_RAX (BinOp OP_TIMES (Var R_RAX) (Var R_RBX)) $;
	Move (V_TEMP 0x96e00) (Extract 127 64 (Var (V_TEMP 0x96b00))) $;
	Move (V_TEMP 0x5a200) (Cast CAST_SIGNED 128 (Var R_RAX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a200)) (Var (V_TEMP 0x96b00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF)))
)

(* 0xffffffff81627579: POP RBX *)
(* 18446744071585297785: POP RBX *)
| 0xffffffff81627579 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8162757a: POP R12 *)
(* 18446744071585297786: POP R12 *)
| 0xffffffff8162757a => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff8162757c: RET *)
(* 18446744071585297788: RET *)
| 0xffffffff8162757c => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff8162757d: XOR EAX,EAX *)
(* 18446744071585297789: XOR EAX,EAX *)
| 0xffffffff8162757d => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_XOR (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff8162757f: RET *)
(* 18446744071585297791: RET *)
| 0xffffffff8162757f => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_lcm_amd64.
Proof. Picinae_typecheck. Qed.
