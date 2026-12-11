(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: strstr
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_strstr_amd64 : program := fun _ a => match a with

(* 0xffffffff81ec57b0: CMP byte ptr [RSI],0x0 *)
(* 18446744071594334128: CMP byte ptr [RSI],0x0 *)
| 0xffffffff81ec57b0 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RSI) LittleE 1) $;
	Move (V_TEMP 0x7c200) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7c200)) (Word 0x0 8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7c200)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7c400) (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7c400)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7c400)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7c400)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec57b3: JZ 0xffffffff81ec5820 *)
(* 18446744071594334131: JZ 0xffffffff81ec5820 *)
| 0xffffffff81ec57b3 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec5820 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec57b5: PUSH RBX *)
(* 18446744071594334133: PUSH RBX *)
| 0xffffffff81ec57b5 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81ec57b6: MOV RAX,RSI *)
(* 18446744071594334134: MOV RAX,RSI *)
| 0xffffffff81ec57b6 => Some (3,
	Move R_RAX (Var R_RSI)
)

(* 0xffffffff81ec57b9: MOV RBX,RSI *)
(* 18446744071594334137: MOV RBX,RSI *)
| 0xffffffff81ec57b9 => Some (3,
	Move R_RBX (Var R_RSI)
)

(* 0xffffffff81ec57bc: ADD RAX,0x1 *)
(* 18446744071594334140: ADD RAX,0x1 *)
| 0xffffffff81ec57bc => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec57c0: CMP byte ptr [RAX],0x0 *)
(* 18446744071594334144: CMP byte ptr [RAX],0x0 *)
| 0xffffffff81ec57c0 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RAX) LittleE 1) $;
	Move (V_TEMP 0x7c200) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7c200)) (Word 0x0 8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7c200)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7c400) (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7c400)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7c400)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7c400)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec57c3: JNZ 0xffffffff81ec57bc *)
(* 18446744071594334147: JNZ 0xffffffff81ec57bc *)
| 0xffffffff81ec57c3 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec57bc 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec57c5: SUB RAX,RBX *)
(* 18446744071594334149: SUB RAX,RBX *)
| 0xffffffff81ec57c5 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Var R_RBX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RBX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RBX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RBX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Var R_RBX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec57c8: MOV R10,RDI *)
(* 18446744071594334152: MOV R10,RDI *)
| 0xffffffff81ec57c8 => Some (3,
	Move R_R10 (Var R_RDI)
)

(* 0xffffffff81ec57cb: MOV R9,RAX *)
(* 18446744071594334155: MOV R9,RAX *)
| 0xffffffff81ec57cb => Some (3,
	Move R_R9 (Var R_RAX)
)

(* 0xffffffff81ec57ce: JZ 0xffffffff81ec5813 *)
(* 18446744071594334158: JZ 0xffffffff81ec5813 *)
| 0xffffffff81ec57ce => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec5813 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec57d0: CMP byte ptr [RDI],0x0 *)
(* 18446744071594334160: CMP byte ptr [RDI],0x0 *)
| 0xffffffff81ec57d0 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RDI) LittleE 1) $;
	Move (V_TEMP 0x7c200) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7c200)) (Word 0x0 8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7c200)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7c400) (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7c400)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7c400)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7c400)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec57d3: JZ 0xffffffff81ec5818 *)
(* 18446744071594334163: JZ 0xffffffff81ec5818 *)
| 0xffffffff81ec57d3 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec5818 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec57d5: MOV RAX,RDI *)
(* 18446744071594334165: MOV RAX,RDI *)
| 0xffffffff81ec57d5 => Some (3,
	Move R_RAX (Var R_RDI)
)

(* 0xffffffff81ec57d8: ADD RAX,0x1 *)
(* 18446744071594334168: ADD RAX,0x1 *)
| 0xffffffff81ec57d8 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec57dc: CMP byte ptr [RAX],0x0 *)
(* 18446744071594334172: CMP byte ptr [RAX],0x0 *)
| 0xffffffff81ec57dc => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RAX) LittleE 1) $;
	Move (V_TEMP 0x7c200) (Var (V_TEMP 0x23b00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7c200)) (Word 0x0 8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7c200)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 8) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7c400) (BinOp OP_MINUS (Var (V_TEMP 0x7c200)) (Word 0x0 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7c400)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7c400)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7c400)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec57df: JNZ 0xffffffff81ec57d8 *)
(* 18446744071594334175: JNZ 0xffffffff81ec57d8 *)
| 0xffffffff81ec57df => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec57d8 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec57e1: SUB RAX,RDI *)
(* 18446744071594334177: SUB RAX,RDI *)
| 0xffffffff81ec57e1 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec57e4: CMP R9,RAX *)
(* 18446744071594334180: CMP R9,RAX *)
| 0xffffffff81ec57e4 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_R9) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RAX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec57e7: JA 0xffffffff81ec5818 *)
(* 18446744071594334183: JA 0xffffffff81ec5818 *)
| 0xffffffff81ec57e7 => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0xffffffff81ec5818 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec57e9: MOV R10,RDI *)
(* 18446744071594334185: MOV R10,RDI *)
| 0xffffffff81ec57e9 => Some (3,
	Move R_R10 (Var R_RDI)
)

(* 0xffffffff81ec57ec: LEA R11,[RDI + RAX*0x1] *)
(* 18446744071594334188: LEA R11,[RDI + RAX*0x1] *)
| 0xffffffff81ec57ec => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move R_R11 (Var (V_TEMP 0x9500))
)

(* 0xffffffff81ec57f0: JMP 0xffffffff81ec5801 *)
(* 18446744071594334192: JMP 0xffffffff81ec5801 *)
| 0xffffffff81ec57f0 => Some (2,
	Jmp (Word 0xffffffff81ec5801 64)
)

(* 0xffffffff81ec57f2: ADD R10,0x1 *)
(* 18446744071594334194: ADD R10,0x1 *)
| 0xffffffff81ec57f2 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_R10) (Word 0x1 64)) (Var R_R10)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R10) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R10) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R10) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_R10 (BinOp OP_PLUS (Var R_R10) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_R10) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_R10) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_R10) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec57f6: MOV RAX,R11 *)
(* 18446744071594334198: MOV RAX,R11 *)
| 0xffffffff81ec57f6 => Some (3,
	Move R_RAX (Var R_R11)
)

(* 0xffffffff81ec57f9: SUB RAX,R10 *)
(* 18446744071594334201: SUB RAX,R10 *)
| 0xffffffff81ec57f9 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Var R_R10)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_R10)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Var R_R10)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R10) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Var R_R10)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec57fc: CMP R9,RAX *)
(* 18446744071594334204: CMP R9,RAX *)
| 0xffffffff81ec57fc => Some (3,
	Move (V_TEMP 0x7e000) (Var R_R9) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RAX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RAX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec57ff: JA 0xffffffff81ec5818 *)
(* 18446744071594334207: JA 0xffffffff81ec5818 *)
| 0xffffffff81ec57ff => Some (2,
	Move (V_TEMP 0x25200) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x25400) (BinOp OP_XOR (Var (V_TEMP 0x25200)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25400))) (
		Jmp (Word 0xffffffff81ec5818 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec5801: MOV RDX,R9 *)
(* 18446744071594334209: MOV RDX,R9 *)
| 0xffffffff81ec5801 => Some (3,
	Move R_RDX (Var R_R9)
)

(* 0xffffffff81ec5804: MOV RSI,RBX *)
(* 18446744071594334212: MOV RSI,RBX *)
| 0xffffffff81ec5804 => Some (3,
	Move R_RSI (Var R_RBX)
)

(* 0xffffffff81ec5807: MOV RDI,R10 *)
(* 18446744071594334215: MOV RDI,R10 *)
| 0xffffffff81ec5807 => Some (3,
	Move R_RDI (Var R_R10)
)

(* 0xffffffff81ec580a: CALL 0xffffffff81ec5740 *)
(* 18446744071594334218: CALL 0xffffffff81ec5740 *)
| 0xffffffff81ec580a => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0xffffffff81ec580f 64) LittleE 8) $;
	Jmp (Word 0xffffffff81ec5740 64)
)

(* 0xffffffff81ec580f: TEST EAX,EAX *)
(* 18446744071594334223: TEST EAX,EAX *)
| 0xffffffff81ec580f => Some (2,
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

(* 0xffffffff81ec5811: JNZ 0xffffffff81ec57f2 *)
(* 18446744071594334225: JNZ 0xffffffff81ec57f2 *)
| 0xffffffff81ec5811 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec57f2 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec5813: MOV RAX,R10 *)
(* 18446744071594334227: MOV RAX,R10 *)
| 0xffffffff81ec5813 => Some (3,
	Move R_RAX (Var R_R10)
)

(* 0xffffffff81ec5816: POP RBX *)
(* 18446744071594334230: POP RBX *)
| 0xffffffff81ec5816 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81ec5817: RET *)
(* 18446744071594334231: RET *)
| 0xffffffff81ec5817 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec5818: XOR R10D,R10D *)
(* 18446744071594334232: XOR R10D,R10D *)
| 0xffffffff81ec5818 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R10 (Concat (Extract 63 32 (Var R_R10)) (BinOp OP_XOR (Extract 31 0 (Var R_R10)) (Extract 31 0 (Var R_R10)))) $;
	Move R_R10 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R10))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R10)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R10)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R10)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec581b: POP RBX *)
(* 18446744071594334235: POP RBX *)
| 0xffffffff81ec581b => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81ec581c: MOV RAX,R10 *)
(* 18446744071594334236: MOV RAX,R10 *)
| 0xffffffff81ec581c => Some (3,
	Move R_RAX (Var R_R10)
)

(* 0xffffffff81ec581f: RET *)
(* 18446744071594334239: RET *)
| 0xffffffff81ec581f => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec5820: MOV RAX,RDI *)
(* 18446744071594334240: MOV RAX,RDI *)
| 0xffffffff81ec5820 => Some (3,
	Move R_RAX (Var R_RDI)
)

(* 0xffffffff81ec5823: RET *)
(* 18446744071594334243: RET *)
| 0xffffffff81ec5823 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_strstr_amd64.
Proof. Picinae_typecheck. Qed.
