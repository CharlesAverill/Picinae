(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: sigdelset
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition sigdelset_amd64 : program := fun _ a => match a with

(* 0x00146690: ENDBR64 *)
(*    1336976: ENDBR64 *)
| 0x146690 => Some (4,
	Nop
)

(* 0x00146694: LEA ECX,[RSI + -0x1] *)
(*    1336980: LEA ECX,[RSI + -0x1] *)
| 0x146694 => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0xffffffffffffffff 64)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var (V_TEMP 0x8f00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x00146697: CMP ECX,0x3f *)
(*    1336983: CMP ECX,0x3f *)
| 0x146697 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RCX)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x3f 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x3f 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x3f 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x3f 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x3f 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0014669a: JA 0x001466c0 *)
(*    1336986: JA 0x001466c0 *)
| 0x14669a => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0x1466c0 64)
	) (* else *) (
		Nop
	)
)

(* 0x0014669c: TEST RDI,RDI *)
(*    1336988: TEST RDI,RDI *)
| 0x14669c => Some (3,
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

(* 0x0014669f: JZ 0x001466c0 *)
(*    1336991: JZ 0x001466c0 *)
| 0x14669f => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0x1466c0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001466a1: SUB ESI,0x20 *)
(*    1336993: SUB ESI,0x20 *)
| 0x1466a1 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RSI)) (Word 0x20 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RSI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RSI)) (Word 0x20 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RSI)) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (BinOp OP_MINUS (Extract 31 0 (Var R_RSI)) (Word 0x20 32))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RSI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RSI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001466a4: CMP ESI,0x1 *)
(*    1336996: CMP ESI,0x1 *)
| 0x1466a4 => Some (3,
	Move (V_TEMP 0x7d100) (Extract 31 0 (Var R_RSI)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d100)) (Word 0x1 32)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d100)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x1 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x1 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7d300) (BinOp OP_MINUS (Var (V_TEMP 0x7d100)) (Word 0x1 32)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d300)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d300)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001466a7: JBE 0x001466c0 *)
(*    1336999: JBE 0x001466c0 *)
| 0x1466a7 => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0x1466c0 64)
	) (* else *) (
		Nop
	)
)

(* 0x001466a9: MOV RAX,-0x2 *)
(*    1337001: MOV RAX,-0x2 *)
| 0x1466a9 => Some (7,
	Move R_RAX (Word 0xfffffffffffffffe 64)
)

(* 0x001466b0: ROL RAX,CL *)
(*    1337008: ROL RAX,CL *)
| 0x1466b0 => Some (3,
	Move (V_TEMP 0xccc00) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x3f 8)) $;
	Move (V_TEMP 0xccd00) (BinOp OP_LSHIFT (Var R_RAX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xccc00)))) $;
	Move (V_TEMP 0xcce00) (BinOp OP_MINUS (Word 0x40 8) (Var (V_TEMP 0xccc00))) $;
	Move (V_TEMP 0xccf00) (BinOp OP_RSHIFT (Var R_RAX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xcce00)))) $;
	Move R_RAX (BinOp OP_OR (Var (V_TEMP 0xccd00)) (Var (V_TEMP 0xccf00))) $;
	Move (V_TEMP 0x5a600) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xccc00)) (Word 0x0 8))) $;
	Move (V_TEMP 0x5a700) (BinOp OP_AND (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x5a900) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5a700)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5aa00) (BinOp OP_XOR (Var (V_TEMP 0x5a600)) (Word 1 8)) $;
	Move (V_TEMP 0x5ab00) (BinOp OP_AND (Var (V_TEMP 0x5aa00)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5ac00) (BinOp OP_AND (Var (V_TEMP 0x5a600)) (Var (V_TEMP 0x5a900))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5ab00)) (Var (V_TEMP 0x5ac00)))) $;
	Move (V_TEMP 0x5af00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xccc00)) (Word 0x1 8))) $;
	Move (V_TEMP 0x5b000) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5b200) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5b000))) $;
	Move (V_TEMP 0x5b300) (BinOp OP_XOR (Var (V_TEMP 0x5af00)) (Word 1 8)) $;
	Move (V_TEMP 0x5b400) (BinOp OP_AND (Var (V_TEMP 0x5b300)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5b500) (BinOp OP_AND (Var (V_TEMP 0x5af00)) (Var (V_TEMP 0x5b200))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5b400)) (Var (V_TEMP 0x5b500))))
)

(* 0x001466b3: AND qword ptr [RDI],RAX *)
(*    1337011: AND qword ptr [RDI],RAX *)
| 0x1466b3 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move (V_TEMP 0xd500) (BinOp OP_AND (Var (V_TEMP 0xd500)) (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd500)) LittleE 8) $;
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xd500)) (Word 0x0 64)))) $;
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd500)) (Word 0x0 64)))) $;
	Move (V_TEMP 0xd500) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xd500)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x001466b6: XOR EAX,EAX *)
(*    1337014: XOR EAX,EAX *)
| 0x1466b6 => Some (2,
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

(* 0x001466b8: RET *)
(*    1337016: RET *)
| 0x1466b8 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0x001466c0: MOV RAX,qword ptr [0x00317de8] *)
(*    1337024: MOV RAX,qword ptr [0x00317de8] *)
| 0x1466c0 => Some (7,
	Move R_RAX (Load (Var V_MEM64) (Word 0x317de8 64) LittleE 8)
)

(* 0x001466c7: MOV dword ptr FS:[RAX],0x16 *)
(*    1337031: MOV dword ptr FS:[RAX],0x16 *)
| 0x1466c7 => Some (7,
	Move (V_TEMP 0xc900) (BinOp OP_PLUS (Var R_FS_BASE) (Var R_RAX)) $;
	Move (V_TEMP 0xd400) (Word 0x16 32) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0xc900)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0x001466ce: MOV EAX,0xffffffff *)
(*    1337038: MOV EAX,0xffffffff *)
| 0x1466ce => Some (5,
	Move R_RAX (Word 0xffffffff 64)
)

(* 0x001466d3: RET *)
(*    1337043: RET *)
| 0x1466d3 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx sigdelset_amd64.
Proof. Picinae_typecheck. Qed.
