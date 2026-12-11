(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: _kstrtoull
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk__kstrtoull_amd64 : program := fun _ a => match a with

(* 0xffffffff81626e10: PUSH RBP *)
(* 18446744071585295888: PUSH RBP *)
| 0xffffffff81626e10 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBP) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81626e11: MOV RBP,RDX *)
(* 18446744071585295889: MOV RBP,RDX *)
| 0xffffffff81626e11 => Some (3,
	Move R_RBP (Var R_RDX)
)

(* 0xffffffff81626e14: PUSH RBX *)
(* 18446744071585295892: PUSH RBX *)
| 0xffffffff81626e14 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81626e15: SUB RSP,0x10 *)
(* 18446744071585295893: SUB RSP,0x10 *)
| 0xffffffff81626e15 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RSP) (Word 0x10 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSP) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSP) (Word 0x10 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RSP) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSP) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSP) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSP) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81626e19: MOV dword ptr [RSP + 0x4],ESI *)
(* 18446744071585295897: MOV dword ptr [RSP + 0x4],ESI *)
| 0xffffffff81626e19 => Some (4,
	Move (V_TEMP 0x9d00) (BinOp OP_PLUS (Word 0x4 64) (Var R_RSP)) $;
	Move (V_TEMP 0xd400) (Extract 31 0 (Var R_RSI)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x9d00)) (Var (V_TEMP 0xd400)) LittleE 4)
)

(* 0xffffffff81626e1d: LEA RSI,[RSP + 0x4] *)
(* 18446744071585295901: LEA RSI,[RSP + 0x4] *)
| 0xffffffff81626e1d => Some (5,
	Move (V_TEMP 0x9d00) (BinOp OP_PLUS (Word 0x4 64) (Var R_RSP)) $;
	Move R_RSI (Var (V_TEMP 0x9d00))
)

(* 0xffffffff81626e22: CALL 0xffffffff81626d10 *)
(* 18446744071585295906: CALL 0xffffffff81626d10 *)
| 0xffffffff81626e22 => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0xffffffff81626e27 64) LittleE 8) $;
	Jmp (Word 0xffffffff81626d10 64)
)

(* 0xffffffff81626e27: MOV ESI,dword ptr [RSP + 0x4] *)
(* 18446744071585295911: MOV ESI,dword ptr [RSP + 0x4] *)
| 0xffffffff81626e27 => Some (4,
	Move (V_TEMP 0x9d00) (BinOp OP_PLUS (Word 0x4 64) (Var R_RSP)) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x9d00)) LittleE 4) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Var (V_TEMP 0x23d00))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0xffffffff81626e2b: LEA RDX,[RSP + 0x8] *)
(* 18446744071585295915: LEA RDX,[RSP + 0x8] *)
| 0xffffffff81626e2b => Some (5,
	Move (V_TEMP 0x9d00) (BinOp OP_PLUS (Word 0x8 64) (Var R_RSP)) $;
	Move R_RDX (Var (V_TEMP 0x9d00))
)

(* 0xffffffff81626e30: MOV RDI,RAX *)
(* 18446744071585295920: MOV RDI,RAX *)
| 0xffffffff81626e30 => Some (3,
	Move R_RDI (Var R_RAX)
)

(* 0xffffffff81626e33: MOV RBX,RAX *)
(* 18446744071585295923: MOV RBX,RAX *)
| 0xffffffff81626e33 => Some (3,
	Move R_RBX (Var R_RAX)
)

(* 0xffffffff81626e36: CALL 0xffffffff81626e00 *)
(* 18446744071585295926: CALL 0xffffffff81626e00 *)
| 0xffffffff81626e36 => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0xffffffff81626e3b 64) LittleE 8) $;
	Jmp (Word 0xffffffff81626e00 64)
)

(* 0xffffffff81626e3b: TEST EAX,EAX *)
(* 18446744071585295931: TEST EAX,EAX *)
| 0xffffffff81626e3b => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81626e3d: JS 0xffffffff81626e6e *)
(* 18446744071585295933: JS 0xffffffff81626e6e *)
| 0xffffffff81626e3d => Some (2,
	If (Var R_SF) (
		Jmp (Word 0xffffffff81626e6e 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81626e3f: JZ 0xffffffff81626e67 *)
(* 18446744071585295935: JZ 0xffffffff81626e67 *)
| 0xffffffff81626e3f => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81626e67 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81626e41: MOV EAX,EAX *)
(* 18446744071585295937: MOV EAX,EAX *)
| 0xffffffff81626e41 => Some (2,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Extract 31 0 (Var R_RAX))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81626e43: ADD RBX,RAX *)
(* 18446744071585295939: ADD RBX,RAX *)
| 0xffffffff81626e43 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RBX) (Var R_RAX)) (Var R_RBX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RBX) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RBX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RBX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RBX (BinOp OP_PLUS (Var R_RBX) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RBX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RBX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RBX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81626e46: MOVZX EAX,byte ptr [RBX] *)
(* 18446744071585295942: MOVZX EAX,byte ptr [RBX] *)
| 0xffffffff81626e46 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RBX) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81626e49: CMP AL,0xa *)
(* 18446744071585295945: CMP AL,0xa *)
| 0xffffffff81626e49 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 7 0 (Var R_RAX)) (Word 0xa 8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RAX)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Word 0xa 8)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Word 0xa 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0xa 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7bb00) (BinOp OP_MINUS (Extract 7 0 (Var R_RAX)) (Word 0xa 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7bb00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7bb00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7bb00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81626e4b: JNZ 0xffffffff81626e51 *)
(* 18446744071585295947: JNZ 0xffffffff81626e51 *)
| 0xffffffff81626e4b => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81626e51 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81626e4d: MOVZX EAX,byte ptr [RBX + 0x1] *)
(* 18446744071585295949: MOVZX EAX,byte ptr [RBX + 0x1] *)
| 0xffffffff81626e4d => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RBX) (Word 0x1 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81626e51: TEST AL,AL *)
(* 18446744071585295953: TEST AL,AL *)
| 0xffffffff81626e51 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_RAX)) (Extract 7 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81626e53: JNZ 0xffffffff81626e67 *)
(* 18446744071585295955: JNZ 0xffffffff81626e67 *)
| 0xffffffff81626e53 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81626e67 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81626e55: MOV RAX,qword ptr [RSP + 0x8] *)
(* 18446744071585295957: MOV RAX,qword ptr [RSP + 0x8] *)
| 0xffffffff81626e55 => Some (5,
	Move (V_TEMP 0x9d00) (BinOp OP_PLUS (Word 0x8 64) (Var R_RSP)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x9d00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81626e5a: MOV qword ptr [RBP],RAX *)
(* 18446744071585295962: MOV qword ptr [RBP],RAX *)
| 0xffffffff81626e5a => Some (4,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RBP) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81626e5e: XOR EAX,EAX *)
(* 18446744071585295966: XOR EAX,EAX *)
| 0xffffffff81626e5e => Some (2,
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

(* 0xffffffff81626e60: ADD RSP,0x10 *)
(* 18446744071585295968: ADD RSP,0x10 *)
| 0xffffffff81626e60 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSP) (Word 0x10 64)) (Var R_RSP)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSP) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSP) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSP) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSP) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSP) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSP) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81626e64: POP RBX *)
(* 18446744071585295972: POP RBX *)
| 0xffffffff81626e64 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81626e65: POP RBP *)
(* 18446744071585295973: POP RBP *)
| 0xffffffff81626e65 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81626e66: RET *)
(* 18446744071585295974: RET *)
| 0xffffffff81626e66 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81626e67: MOV EAX,0xffffffea *)
(* 18446744071585295975: MOV EAX,0xffffffea *)
| 0xffffffff81626e67 => Some (5,
	Move R_RAX (Word 0xffffffea 64)
)

(* 0xffffffff81626e6c: JMP 0xffffffff81626e60 *)
(* 18446744071585295980: JMP 0xffffffff81626e60 *)
| 0xffffffff81626e6c => Some (2,
	Jmp (Word 0xffffffff81626e60 64)
)

(* 0xffffffff81626e6e: MOV EAX,0xffffffde *)
(* 18446744071585295982: MOV EAX,0xffffffde *)
| 0xffffffff81626e6e => Some (5,
	Move R_RAX (Word 0xffffffde 64)
)

(* 0xffffffff81626e73: JMP 0xffffffff81626e60 *)
(* 18446744071585295987: JMP 0xffffffff81626e60 *)
| 0xffffffff81626e73 => Some (2,
	Jmp (Word 0xffffffff81626e60 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx lk__kstrtoull_amd64.
Proof. Picinae_typecheck. Qed.
