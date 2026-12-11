(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: rb_erase
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_rb_erase_amd64 : program := fun _ a => match a with

(* 0xffffffff81ec2ef0: MOV RCX,qword ptr [RDI + 0x10] *)
(* 18446744071594323696: MOV RCX,qword ptr [RDI + 0x10] *)
| 0xffffffff81ec2ef0 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2ef4: MOV R8,RSI *)
(* 18446744071594323700: MOV R8,RSI *)
| 0xffffffff81ec2ef4 => Some (3,
	Move R_R8 (Var R_RSI)
)

(* 0xffffffff81ec2ef7: MOV RSI,qword ptr [RDI + 0x8] *)
(* 18446744071594323703: MOV RSI,qword ptr [RDI + 0x8] *)
| 0xffffffff81ec2ef7 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RSI (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2efb: TEST RCX,RCX *)
(* 18446744071594323707: TEST RCX,RCX *)
| 0xffffffff81ec2efb => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RCX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2efe: JZ 0xffffffff81ec30eb *)
(* 18446744071594323710: JZ 0xffffffff81ec30eb *)
| 0xffffffff81ec2efe => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec30eb 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2f04: TEST RSI,RSI *)
(* 18446744071594323716: TEST RSI,RSI *)
| 0xffffffff81ec2f04 => Some (3,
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

(* 0xffffffff81ec2f07: JZ 0xffffffff81ec3157 *)
(* 18446744071594323719: JZ 0xffffffff81ec3157 *)
| 0xffffffff81ec2f07 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3157 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2f0d: MOV RAX,qword ptr [RSI + 0x10] *)
(* 18446744071594323725: MOV RAX,qword ptr [RSI + 0x10] *)
| 0xffffffff81ec2f0d => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2f11: MOV RDX,RSI *)
(* 18446744071594323729: MOV RDX,RSI *)
| 0xffffffff81ec2f11 => Some (3,
	Move R_RDX (Var R_RSI)
)

(* 0xffffffff81ec2f14: TEST RAX,RAX *)
(* 18446744071594323732: TEST RAX,RAX *)
| 0xffffffff81ec2f14 => Some (3,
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

(* 0xffffffff81ec2f17: JNZ 0xffffffff81ec2f24 *)
(* 18446744071594323735: JNZ 0xffffffff81ec2f24 *)
| 0xffffffff81ec2f17 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec2f24 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2f19: JMP 0xffffffff81ec30c7 *)
(* 18446744071594323737: JMP 0xffffffff81ec30c7 *)
| 0xffffffff81ec2f19 => Some (5,
	Jmp (Word 0xffffffff81ec30c7 64)
)

(* 0xffffffff81ec2f1e: MOV RDX,RAX *)
(* 18446744071594323742: MOV RDX,RAX *)
| 0xffffffff81ec2f1e => Some (3,
	Move R_RDX (Var R_RAX)
)

(* 0xffffffff81ec2f21: MOV RAX,RCX *)
(* 18446744071594323745: MOV RAX,RCX *)
| 0xffffffff81ec2f21 => Some (3,
	Move R_RAX (Var R_RCX)
)

(* 0xffffffff81ec2f24: MOV RCX,qword ptr [RAX + 0x10] *)
(* 18446744071594323748: MOV RCX,qword ptr [RAX + 0x10] *)
| 0xffffffff81ec2f24 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2f28: TEST RCX,RCX *)
(* 18446744071594323752: TEST RCX,RCX *)
| 0xffffffff81ec2f28 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RCX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2f2b: JNZ 0xffffffff81ec2f1e *)
(* 18446744071594323755: JNZ 0xffffffff81ec2f1e *)
| 0xffffffff81ec2f2b => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec2f1e 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2f2d: MOV R9,qword ptr [RAX + 0x8] *)
(* 18446744071594323757: MOV R9,qword ptr [RAX + 0x8] *)
| 0xffffffff81ec2f2d => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_R9 (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2f31: MOV R10,RAX *)
(* 18446744071594323761: MOV R10,RAX *)
| 0xffffffff81ec2f31 => Some (3,
	Move R_R10 (Var R_RAX)
)

(* 0xffffffff81ec2f34: MOV qword ptr [RDX + 0x10],R9 *)
(* 18446744071594323764: MOV qword ptr [RDX + 0x10],R9 *)
| 0xffffffff81ec2f34 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_R9) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec2f38: MOV qword ptr [RAX + 0x8],RSI *)
(* 18446744071594323768: MOV qword ptr [RAX + 0x8],RSI *)
| 0xffffffff81ec2f38 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec2f3c: MOV RCX,qword ptr [RSI] *)
(* 18446744071594323772: MOV RCX,qword ptr [RSI] *)
| 0xffffffff81ec2f3c => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RSI) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2f3f: AND ECX,0x1 *)
(* 18446744071594323775: AND ECX,0x1 *)
| 0xffffffff81ec2f3f => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0x1 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2f42: ADD RCX,RAX *)
(* 18446744071594323778: ADD RCX,RAX *)
| 0xffffffff81ec2f42 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RCX) (Var R_RAX)) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RCX) (Var R_RAX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RCX (BinOp OP_PLUS (Var R_RCX) (Var R_RAX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2f45: MOV qword ptr [RSI],RCX *)
(* 18446744071594323781: MOV qword ptr [RSI],RCX *)
| 0xffffffff81ec2f45 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec2f48: MOV RCX,qword ptr [RDI + 0x10] *)
(* 18446744071594323784: MOV RCX,qword ptr [RDI + 0x10] *)
| 0xffffffff81ec2f48 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2f4c: MOV qword ptr [RAX + 0x10],RCX *)
(* 18446744071594323788: MOV qword ptr [RAX + 0x10],RCX *)
| 0xffffffff81ec2f4c => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec2f50: MOV RSI,qword ptr [RCX] *)
(* 18446744071594323792: MOV RSI,qword ptr [RCX] *)
| 0xffffffff81ec2f50 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RCX) LittleE 8) $;
	Move R_RSI (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2f53: AND ESI,0x1 *)
(* 18446744071594323795: AND ESI,0x1 *)
| 0xffffffff81ec2f53 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0x1 32))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RSI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RSI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2f56: ADD RSI,R10 *)
(* 18446744071594323798: ADD RSI,R10 *)
| 0xffffffff81ec2f56 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Var R_R10)) (Var R_RSI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Var R_R10)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R10) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Var R_R10)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2f59: MOV qword ptr [RCX],RSI *)
(* 18446744071594323801: MOV qword ptr [RCX],RSI *)
| 0xffffffff81ec2f59 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RCX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec2f5c: MOV RCX,qword ptr [RDI] *)
(* 18446744071594323804: MOV RCX,qword ptr [RDI] *)
| 0xffffffff81ec2f5c => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2f5f: MOV RSI,RCX *)
(* 18446744071594323807: MOV RSI,RCX *)
| 0xffffffff81ec2f5f => Some (3,
	Move R_RSI (Var R_RCX)
)

(* 0xffffffff81ec2f62: AND RSI,-0x4 *)
(* 18446744071594323810: AND RSI,-0x4 *)
| 0xffffffff81ec2f62 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RSI (BinOp OP_AND (Var R_RSI) (Word 0xfffffffffffffffc 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2f66: JZ 0xffffffff81ec30bf *)
(* 18446744071594323814: JZ 0xffffffff81ec30bf *)
| 0xffffffff81ec2f66 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec30bf 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2f6c: CMP RDI,qword ptr [RSI + 0x10] *)
(* 18446744071594323820: CMP RDI,qword ptr [RSI + 0x10] *)
| 0xffffffff81ec2f6c => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move (V_TEMP 0x7ef00) (Var (V_TEMP 0x23e00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Var (V_TEMP 0x7ef00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ef00)) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7f100) (BinOp OP_MINUS (Var R_RDI) (Var (V_TEMP 0x7ef00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2f70: JZ 0xffffffff81ec30d7 *)
(* 18446744071594323824: JZ 0xffffffff81ec30d7 *)
| 0xffffffff81ec2f70 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec30d7 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2f76: MOV qword ptr [RSI + 0x8],RAX *)
(* 18446744071594323830: MOV qword ptr [RSI + 0x8],RAX *)
| 0xffffffff81ec2f76 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec2f7a: TEST R9,R9 *)
(* 18446744071594323834: TEST R9,R9 *)
| 0xffffffff81ec2f7a => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_R9) (Var R_R9)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2f7d: JZ 0xffffffff81ec2f8a *)
(* 18446744071594323837: JZ 0xffffffff81ec2f8a *)
| 0xffffffff81ec2f7d => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec2f8a 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2f7f: ADD RDX,0x1 *)
(* 18446744071594323839: ADD RDX,0x1 *)
| 0xffffffff81ec2f7f => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) (Var R_RDX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x1 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2f83: MOV qword ptr [R9],RDX *)
(* 18446744071594323843: MOV qword ptr [R9],RDX *)
| 0xffffffff81ec2f83 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_R9) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec2f86: MOV qword ptr [RAX],RCX *)
(* 18446744071594323846: MOV qword ptr [RAX],RCX *)
| 0xffffffff81ec2f86 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec2f89: RET *)
(* 18446744071594323849: RET *)
| 0xffffffff81ec2f89 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec2f8a: TEST byte ptr [RAX],0x1 *)
(* 18446744071594323850: TEST byte ptr [RAX],0x1 *)
| 0xffffffff81ec2f8a => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RAX) LittleE 1) $;
	Move (V_TEMP 0xe4f00) (BinOp OP_AND (Var (V_TEMP 0x23b00)) (Word 0x1 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4f00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2f8d: MOV qword ptr [RAX],RCX *)
(* 18446744071594323853: MOV qword ptr [RAX],RCX *)
| 0xffffffff81ec2f8d => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec2f90: JZ 0xffffffff81ec30d6 *)
(* 18446744071594323856: JZ 0xffffffff81ec30d6 *)
| 0xffffffff81ec2f90 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec30d6 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2f96: MOV RAX,qword ptr [RDX + 0x8] *)
(* 18446744071594323862: MOV RAX,qword ptr [RDX + 0x8] *)
| 0xffffffff81ec2f96 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2f9a: XOR ECX,ECX *)
(* 18446744071594323866: XOR ECX,ECX *)
| 0xffffffff81ec2f9a => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_XOR (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RCX)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2f9c: CMP RAX,RCX *)
(* 18446744071594323868: CMP RAX,RCX *)
| 0xffffffff81ec2f9c => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2f9f: JZ 0xffffffff81ec2ff2 *)
(* 18446744071594323871: JZ 0xffffffff81ec2ff2 *)
| 0xffffffff81ec2f9f => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec2ff2 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2fa1: TEST byte ptr [RAX],0x1 *)
(* 18446744071594323873: TEST byte ptr [RAX],0x1 *)
| 0xffffffff81ec2fa1 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RAX) LittleE 1) $;
	Move (V_TEMP 0xe4f00) (BinOp OP_AND (Var (V_TEMP 0x23b00)) (Word 0x1 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4f00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2fa4: JZ 0xffffffff81ec3087 *)
(* 18446744071594323876: JZ 0xffffffff81ec3087 *)
| 0xffffffff81ec2fa4 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3087 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2faa: MOV RSI,qword ptr [RAX + 0x8] *)
(* 18446744071594323882: MOV RSI,qword ptr [RAX + 0x8] *)
| 0xffffffff81ec2faa => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RSI (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2fae: TEST RSI,RSI *)
(* 18446744071594323886: TEST RSI,RSI *)
| 0xffffffff81ec2fae => Some (3,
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

(* 0xffffffff81ec2fb1: JZ 0xffffffff81ec2fbc *)
(* 18446744071594323889: JZ 0xffffffff81ec2fbc *)
| 0xffffffff81ec2fb1 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec2fbc 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2fb3: TEST byte ptr [RSI],0x1 *)
(* 18446744071594323891: TEST byte ptr [RSI],0x1 *)
| 0xffffffff81ec2fb3 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RSI) LittleE 1) $;
	Move (V_TEMP 0xe4f00) (BinOp OP_AND (Var (V_TEMP 0x23b00)) (Word 0x1 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4f00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2fb6: JZ 0xffffffff81ec31c4 *)
(* 18446744071594323894: JZ 0xffffffff81ec31c4 *)
| 0xffffffff81ec2fb6 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec31c4 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2fbc: MOV RCX,qword ptr [RAX + 0x10] *)
(* 18446744071594323900: MOV RCX,qword ptr [RAX + 0x10] *)
| 0xffffffff81ec2fbc => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2fc0: TEST RCX,RCX *)
(* 18446744071594323904: TEST RCX,RCX *)
| 0xffffffff81ec2fc0 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RCX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2fc3: JZ 0xffffffff81ec2fce *)
(* 18446744071594323907: JZ 0xffffffff81ec2fce *)
| 0xffffffff81ec2fc3 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec2fce 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2fc5: TEST byte ptr [RCX],0x1 *)
(* 18446744071594323909: TEST byte ptr [RCX],0x1 *)
| 0xffffffff81ec2fc5 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RCX) LittleE 1) $;
	Move (V_TEMP 0xe4f00) (BinOp OP_AND (Var (V_TEMP 0x23b00)) (Word 0x1 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4f00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2fc8: JZ 0xffffffff81ec31a2 *)
(* 18446744071594323912: JZ 0xffffffff81ec31a2 *)
| 0xffffffff81ec2fc8 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec31a2 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2fce: MOV qword ptr [RAX],RDX *)
(* 18446744071594323918: MOV qword ptr [RAX],RDX *)
| 0xffffffff81ec2fce => Some (3,
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec2fd1: MOV RAX,qword ptr [RDX] *)
(* 18446744071594323921: MOV RAX,qword ptr [RDX] *)
| 0xffffffff81ec2fd1 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDX) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2fd4: TEST AL,0x1 *)
(* 18446744071594323924: TEST AL,0x1 *)
| 0xffffffff81ec2fd4 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe4700) (BinOp OP_AND (Extract 7 0 (Var R_RAX)) (Word 0x1 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2fd6: JZ 0xffffffff81ec31ff *)
(* 18446744071594323926: JZ 0xffffffff81ec31ff *)
| 0xffffffff81ec2fd6 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec31ff 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2fdc: AND RAX,-0x4 *)
(* 18446744071594323932: AND RAX,-0x4 *)
| 0xffffffff81ec2fdc => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_AND (Var R_RAX) (Word 0xfffffffffffffffc 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2fe0: JNZ 0xffffffff81ec2fe3 *)
(* 18446744071594323936: JNZ 0xffffffff81ec2fe3 *)
| 0xffffffff81ec2fe0 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec2fe3 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2fe2: RET *)
(* 18446744071594323938: RET *)
| 0xffffffff81ec2fe2 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec2fe3: MOV RCX,RDX *)
(* 18446744071594323939: MOV RCX,RDX *)
| 0xffffffff81ec2fe3 => Some (3,
	Move R_RCX (Var R_RDX)
)

(* 0xffffffff81ec2fe6: MOV RDX,RAX *)
(* 18446744071594323942: MOV RDX,RAX *)
| 0xffffffff81ec2fe6 => Some (3,
	Move R_RDX (Var R_RAX)
)

(* 0xffffffff81ec2fe9: MOV RAX,qword ptr [RDX + 0x8] *)
(* 18446744071594323945: MOV RAX,qword ptr [RDX + 0x8] *)
| 0xffffffff81ec2fe9 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2fed: CMP RAX,RCX *)
(* 18446744071594323949: CMP RAX,RCX *)
| 0xffffffff81ec2fed => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2ff0: JNZ 0xffffffff81ec2fa1 *)
(* 18446744071594323952: JNZ 0xffffffff81ec2fa1 *)
| 0xffffffff81ec2ff0 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec2fa1 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2ff2: MOV RAX,qword ptr [RDX + 0x10] *)
(* 18446744071594323954: MOV RAX,qword ptr [RDX + 0x10] *)
| 0xffffffff81ec2ff2 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec2ff6: TEST byte ptr [RAX],0x1 *)
(* 18446744071594323958: TEST byte ptr [RAX],0x1 *)
| 0xffffffff81ec2ff6 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RAX) LittleE 1) $;
	Move (V_TEMP 0xe4f00) (BinOp OP_AND (Var (V_TEMP 0x23b00)) (Word 0x1 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4f00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec2ff9: JZ 0xffffffff81ec3113 *)
(* 18446744071594323961: JZ 0xffffffff81ec3113 *)
| 0xffffffff81ec2ff9 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3113 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec2fff: MOV RSI,qword ptr [RAX + 0x10] *)
(* 18446744071594323967: MOV RSI,qword ptr [RAX + 0x10] *)
| 0xffffffff81ec2fff => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RSI (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec3003: TEST RSI,RSI *)
(* 18446744071594323971: TEST RSI,RSI *)
| 0xffffffff81ec3003 => Some (3,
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

(* 0xffffffff81ec3006: JZ 0xffffffff81ec300d *)
(* 18446744071594323974: JZ 0xffffffff81ec300d *)
| 0xffffffff81ec3006 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec300d 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3008: TEST byte ptr [RSI],0x1 *)
(* 18446744071594323976: TEST byte ptr [RSI],0x1 *)
| 0xffffffff81ec3008 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RSI) LittleE 1) $;
	Move (V_TEMP 0xe4f00) (BinOp OP_AND (Var (V_TEMP 0x23b00)) (Word 0x1 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4f00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec300b: JZ 0xffffffff81ec3041 *)
(* 18446744071594323979: JZ 0xffffffff81ec3041 *)
| 0xffffffff81ec300b => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3041 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec300d: MOV RCX,qword ptr [RAX + 0x8] *)
(* 18446744071594323981: MOV RCX,qword ptr [RAX + 0x8] *)
| 0xffffffff81ec300d => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec3011: TEST RCX,RCX *)
(* 18446744071594323985: TEST RCX,RCX *)
| 0xffffffff81ec3011 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RCX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec3014: JZ 0xffffffff81ec2fce *)
(* 18446744071594323988: JZ 0xffffffff81ec2fce *)
| 0xffffffff81ec3014 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec2fce 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3016: TEST byte ptr [RCX],0x1 *)
(* 18446744071594323990: TEST byte ptr [RCX],0x1 *)
| 0xffffffff81ec3016 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RCX) LittleE 1) $;
	Move (V_TEMP 0xe4f00) (BinOp OP_AND (Var (V_TEMP 0x23b00)) (Word 0x1 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4f00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec3019: JNZ 0xffffffff81ec2fce *)
(* 18446744071594323993: JNZ 0xffffffff81ec2fce *)
| 0xffffffff81ec3019 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec2fce 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec301b: MOV RSI,qword ptr [RCX + 0x10] *)
(* 18446744071594323995: MOV RSI,qword ptr [RCX + 0x10] *)
| 0xffffffff81ec301b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RSI (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec301f: MOV qword ptr [RAX + 0x8],RSI *)
(* 18446744071594323999: MOV qword ptr [RAX + 0x8],RSI *)
| 0xffffffff81ec301f => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3023: MOV qword ptr [RCX + 0x10],RAX *)
(* 18446744071594324003: MOV qword ptr [RCX + 0x10],RAX *)
| 0xffffffff81ec3023 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3027: MOV qword ptr [RDX + 0x10],RCX *)
(* 18446744071594324007: MOV qword ptr [RDX + 0x10],RCX *)
| 0xffffffff81ec3027 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec302b: TEST RSI,RSI *)
(* 18446744071594324011: TEST RSI,RSI *)
| 0xffffffff81ec302b => Some (3,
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

(* 0xffffffff81ec302e: JZ 0xffffffff81ec3219 *)
(* 18446744071594324014: JZ 0xffffffff81ec3219 *)
| 0xffffffff81ec302e => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3219 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3034: LEA RDI,[RAX + 0x1] *)
(* 18446744071594324020: LEA RDI,[RAX + 0x1] *)
| 0xffffffff81ec3034 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move R_RDI (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec3038: MOV qword ptr [RSI],RDI *)
(* 18446744071594324024: MOV qword ptr [RSI],RDI *)
| 0xffffffff81ec3038 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RDI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec303b: MOV RSI,RAX *)
(* 18446744071594324027: MOV RSI,RAX *)
| 0xffffffff81ec303b => Some (3,
	Move R_RSI (Var R_RAX)
)

(* 0xffffffff81ec303e: MOV RAX,RCX *)
(* 18446744071594324030: MOV RAX,RCX *)
| 0xffffffff81ec303e => Some (3,
	Move R_RAX (Var R_RCX)
)

(* 0xffffffff81ec3041: MOV RDI,qword ptr [RAX + 0x8] *)
(* 18446744071594324033: MOV RDI,qword ptr [RAX + 0x8] *)
| 0xffffffff81ec3041 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RDI (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec3045: LEA R9,[RAX + 0x1] *)
(* 18446744071594324037: LEA R9,[RAX + 0x1] *)
| 0xffffffff81ec3045 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move R_R9 (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec3049: MOV qword ptr [RDX + 0x10],RDI *)
(* 18446744071594324041: MOV qword ptr [RDX + 0x10],RDI *)
| 0xffffffff81ec3049 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec304d: MOV qword ptr [RAX + 0x8],RDX *)
(* 18446744071594324045: MOV qword ptr [RAX + 0x8],RDX *)
| 0xffffffff81ec304d => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3051: MOV qword ptr [RSI],R9 *)
(* 18446744071594324049: MOV qword ptr [RSI],R9 *)
| 0xffffffff81ec3051 => Some (3,
	Move (V_TEMP 0xd500) (Var R_R9) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3054: TEST RDI,RDI *)
(* 18446744071594324052: TEST RDI,RDI *)
| 0xffffffff81ec3054 => Some (3,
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

(* 0xffffffff81ec3057: JZ 0xffffffff81ec3065 *)
(* 18446744071594324055: JZ 0xffffffff81ec3065 *)
| 0xffffffff81ec3057 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3065 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3059: MOV RCX,qword ptr [RDI] *)
(* 18446744071594324057: MOV RCX,qword ptr [RDI] *)
| 0xffffffff81ec3059 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec305c: AND ECX,0x1 *)
(* 18446744071594324060: AND ECX,0x1 *)
| 0xffffffff81ec305c => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0x1 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec305f: ADD RCX,RDX *)
(* 18446744071594324063: ADD RCX,RDX *)
| 0xffffffff81ec305f => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RCX) (Var R_RDX)) (Var R_RCX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RCX) (Var R_RDX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RCX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RCX (BinOp OP_PLUS (Var R_RCX) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec3062: MOV qword ptr [RDI],RCX *)
(* 18446744071594324066: MOV qword ptr [RDI],RCX *)
| 0xffffffff81ec3062 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3065: MOV RCX,qword ptr [RDX] *)
(* 18446744071594324069: MOV RCX,qword ptr [RDX] *)
| 0xffffffff81ec3065 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDX) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec3068: MOV qword ptr [RAX],RCX *)
(* 18446744071594324072: MOV qword ptr [RAX],RCX *)
| 0xffffffff81ec3068 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec306b: MOV qword ptr [RDX],R9 *)
(* 18446744071594324075: MOV qword ptr [RDX],R9 *)
| 0xffffffff81ec306b => Some (3,
	Move (V_TEMP 0xd500) (Var R_R9) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec306e: AND RCX,-0x4 *)
(* 18446744071594324078: AND RCX,-0x4 *)
| 0xffffffff81ec306e => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_AND (Var R_RCX) (Word 0xfffffffffffffffc 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec3072: JZ 0xffffffff81ec31fb *)
(* 18446744071594324082: JZ 0xffffffff81ec31fb *)
| 0xffffffff81ec3072 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec31fb 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3078: CMP RDX,qword ptr [RCX + 0x10] *)
(* 18446744071594324088: CMP RDX,qword ptr [RCX + 0x10] *)
| 0xffffffff81ec3078 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move (V_TEMP 0x7ef00) (Var (V_TEMP 0x23e00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var (V_TEMP 0x7ef00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ef00)) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7f100) (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec307c: JZ 0xffffffff81ec320c *)
(* 18446744071594324092: JZ 0xffffffff81ec320c *)
| 0xffffffff81ec307c => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec320c 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3082: MOV qword ptr [RCX + 0x8],RAX *)
(* 18446744071594324098: MOV qword ptr [RCX + 0x8],RAX *)
| 0xffffffff81ec3082 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3086: RET *)
(* 18446744071594324102: RET *)
| 0xffffffff81ec3086 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec3087: MOV RSI,qword ptr [RAX + 0x10] *)
(* 18446744071594324103: MOV RSI,qword ptr [RAX + 0x10] *)
| 0xffffffff81ec3087 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RSI (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec308b: LEA RCX,[RDX + 0x1] *)
(* 18446744071594324107: LEA RCX,[RDX + 0x1] *)
| 0xffffffff81ec308b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) $;
	Move R_RCX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec308f: MOV qword ptr [RDX + 0x8],RSI *)
(* 18446744071594324111: MOV qword ptr [RDX + 0x8],RSI *)
| 0xffffffff81ec308f => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3093: MOV qword ptr [RAX + 0x10],RDX *)
(* 18446744071594324115: MOV qword ptr [RAX + 0x10],RDX *)
| 0xffffffff81ec3093 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3097: MOV qword ptr [RSI],RCX *)
(* 18446744071594324119: MOV qword ptr [RSI],RCX *)
| 0xffffffff81ec3097 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec309a: MOV RCX,qword ptr [RDX] *)
(* 18446744071594324122: MOV RCX,qword ptr [RDX] *)
| 0xffffffff81ec309a => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDX) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec309d: MOV qword ptr [RAX],RCX *)
(* 18446744071594324125: MOV qword ptr [RAX],RCX *)
| 0xffffffff81ec309d => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec30a0: MOV qword ptr [RDX],RAX *)
(* 18446744071594324128: MOV qword ptr [RDX],RAX *)
| 0xffffffff81ec30a0 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec30a3: AND RCX,-0x4 *)
(* 18446744071594324131: AND RCX,-0x4 *)
| 0xffffffff81ec30a3 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_AND (Var R_RCX) (Word 0xfffffffffffffffc 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec30a7: JZ 0xffffffff81ec30e0 *)
(* 18446744071594324135: JZ 0xffffffff81ec30e0 *)
| 0xffffffff81ec30a7 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec30e0 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec30a9: CMP RDX,qword ptr [RCX + 0x10] *)
(* 18446744071594324137: CMP RDX,qword ptr [RCX + 0x10] *)
| 0xffffffff81ec30a9 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move (V_TEMP 0x7ef00) (Var (V_TEMP 0x23e00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var (V_TEMP 0x7ef00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ef00)) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7f100) (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec30ad: JZ 0xffffffff81ec3182 *)
(* 18446744071594324141: JZ 0xffffffff81ec3182 *)
| 0xffffffff81ec30ad => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3182 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec30b3: MOV qword ptr [RCX + 0x8],RAX *)
(* 18446744071594324147: MOV qword ptr [RCX + 0x8],RAX *)
| 0xffffffff81ec30b3 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec30b7: MOV RAX,RSI *)
(* 18446744071594324151: MOV RAX,RSI *)
| 0xffffffff81ec30b7 => Some (3,
	Move R_RAX (Var R_RSI)
)

(* 0xffffffff81ec30ba: JMP 0xffffffff81ec2faa *)
(* 18446744071594324154: JMP 0xffffffff81ec2faa *)
| 0xffffffff81ec30ba => Some (5,
	Jmp (Word 0xffffffff81ec2faa 64)
)

(* 0xffffffff81ec30bf: MOV qword ptr [R8],RAX *)
(* 18446744071594324159: MOV qword ptr [R8],RAX *)
| 0xffffffff81ec30bf => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_R8) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec30c2: JMP 0xffffffff81ec2f7a *)
(* 18446744071594324162: JMP 0xffffffff81ec2f7a *)
| 0xffffffff81ec30c2 => Some (5,
	Jmp (Word 0xffffffff81ec2f7a 64)
)

(* 0xffffffff81ec30c7: MOV R9,qword ptr [RSI + 0x8] *)
(* 18446744071594324167: MOV R9,qword ptr [RSI + 0x8] *)
| 0xffffffff81ec30c7 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_R9 (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec30cb: MOV R10,RSI *)
(* 18446744071594324171: MOV R10,RSI *)
| 0xffffffff81ec30cb => Some (3,
	Move R_R10 (Var R_RSI)
)

(* 0xffffffff81ec30ce: MOV RAX,RSI *)
(* 18446744071594324174: MOV RAX,RSI *)
| 0xffffffff81ec30ce => Some (3,
	Move R_RAX (Var R_RSI)
)

(* 0xffffffff81ec30d1: JMP 0xffffffff81ec2f4c *)
(* 18446744071594324177: JMP 0xffffffff81ec2f4c *)
| 0xffffffff81ec30d1 => Some (5,
	Jmp (Word 0xffffffff81ec2f4c 64)
)

(* 0xffffffff81ec30d6: RET *)
(* 18446744071594324182: RET *)
| 0xffffffff81ec30d6 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec30d7: MOV qword ptr [RSI + 0x10],RAX *)
(* 18446744071594324183: MOV qword ptr [RSI + 0x10],RAX *)
| 0xffffffff81ec30d7 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec30db: JMP 0xffffffff81ec2f7a *)
(* 18446744071594324187: JMP 0xffffffff81ec2f7a *)
| 0xffffffff81ec30db => Some (5,
	Jmp (Word 0xffffffff81ec2f7a 64)
)

(* 0xffffffff81ec30e0: MOV qword ptr [R8],RAX *)
(* 18446744071594324192: MOV qword ptr [R8],RAX *)
| 0xffffffff81ec30e0 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_R8) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec30e3: MOV RAX,RSI *)
(* 18446744071594324195: MOV RAX,RSI *)
| 0xffffffff81ec30e3 => Some (3,
	Move R_RAX (Var R_RSI)
)

(* 0xffffffff81ec30e6: JMP 0xffffffff81ec2faa *)
(* 18446744071594324198: JMP 0xffffffff81ec2faa *)
| 0xffffffff81ec30e6 => Some (5,
	Jmp (Word 0xffffffff81ec2faa 64)
)

(* 0xffffffff81ec30eb: MOV RAX,qword ptr [RDI] *)
(* 18446744071594324203: MOV RAX,qword ptr [RDI] *)
| 0xffffffff81ec30eb => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec30ee: MOV RDX,RAX *)
(* 18446744071594324206: MOV RDX,RAX *)
| 0xffffffff81ec30ee => Some (3,
	Move R_RDX (Var R_RAX)
)

(* 0xffffffff81ec30f1: AND RDX,-0x4 *)
(* 18446744071594324209: AND RDX,-0x4 *)
| 0xffffffff81ec30f1 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (BinOp OP_AND (Var R_RDX) (Word 0xfffffffffffffffc 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec30f5: JZ 0xffffffff81ec3147 *)
(* 18446744071594324213: JZ 0xffffffff81ec3147 *)
| 0xffffffff81ec30f5 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3147 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec30f7: CMP RDI,qword ptr [RDX + 0x10] *)
(* 18446744071594324215: CMP RDI,qword ptr [RDX + 0x10] *)
| 0xffffffff81ec30f7 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move (V_TEMP 0x7ef00) (Var (V_TEMP 0x23e00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Var (V_TEMP 0x7ef00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ef00)) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7f100) (BinOp OP_MINUS (Var R_RDI) (Var (V_TEMP 0x7ef00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec30fb: JZ 0xffffffff81ec318e *)
(* 18446744071594324219: JZ 0xffffffff81ec318e *)
| 0xffffffff81ec30fb => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec318e 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3101: MOV qword ptr [RDX + 0x8],RSI *)
(* 18446744071594324225: MOV qword ptr [RDX + 0x8],RSI *)
| 0xffffffff81ec3101 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3105: TEST RSI,RSI *)
(* 18446744071594324229: TEST RSI,RSI *)
| 0xffffffff81ec3105 => Some (3,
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

(* 0xffffffff81ec3108: JNZ 0xffffffff81ec3153 *)
(* 18446744071594324232: JNZ 0xffffffff81ec3153 *)
| 0xffffffff81ec3108 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec3153 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec310a: TEST AL,0x1 *)
(* 18446744071594324234: TEST AL,0x1 *)
| 0xffffffff81ec310a => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe4700) (BinOp OP_AND (Extract 7 0 (Var R_RAX)) (Word 0x1 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec310c: JNZ 0xffffffff81ec2f96 *)
(* 18446744071594324236: JNZ 0xffffffff81ec2f96 *)
| 0xffffffff81ec310c => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec2f96 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3112: RET *)
(* 18446744071594324242: RET *)
| 0xffffffff81ec3112 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec3113: MOV RSI,qword ptr [RAX + 0x8] *)
(* 18446744071594324243: MOV RSI,qword ptr [RAX + 0x8] *)
| 0xffffffff81ec3113 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RSI (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec3117: LEA RCX,[RDX + 0x1] *)
(* 18446744071594324247: LEA RCX,[RDX + 0x1] *)
| 0xffffffff81ec3117 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) $;
	Move R_RCX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec311b: MOV qword ptr [RDX + 0x10],RSI *)
(* 18446744071594324251: MOV qword ptr [RDX + 0x10],RSI *)
| 0xffffffff81ec311b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec311f: MOV qword ptr [RAX + 0x8],RDX *)
(* 18446744071594324255: MOV qword ptr [RAX + 0x8],RDX *)
| 0xffffffff81ec311f => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3123: MOV qword ptr [RSI],RCX *)
(* 18446744071594324259: MOV qword ptr [RSI],RCX *)
| 0xffffffff81ec3123 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3126: MOV RCX,qword ptr [RDX] *)
(* 18446744071594324262: MOV RCX,qword ptr [RDX] *)
| 0xffffffff81ec3126 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDX) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec3129: MOV qword ptr [RAX],RCX *)
(* 18446744071594324265: MOV qword ptr [RAX],RCX *)
| 0xffffffff81ec3129 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec312c: MOV qword ptr [RDX],RAX *)
(* 18446744071594324268: MOV qword ptr [RDX],RAX *)
| 0xffffffff81ec312c => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec312f: AND RCX,-0x4 *)
(* 18446744071594324271: AND RCX,-0x4 *)
| 0xffffffff81ec312f => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_AND (Var R_RCX) (Word 0xfffffffffffffffc 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec3133: JZ 0xffffffff81ec3197 *)
(* 18446744071594324275: JZ 0xffffffff81ec3197 *)
| 0xffffffff81ec3133 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3197 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3135: CMP RDX,qword ptr [RCX + 0x10] *)
(* 18446744071594324277: CMP RDX,qword ptr [RCX + 0x10] *)
| 0xffffffff81ec3135 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move (V_TEMP 0x7ef00) (Var (V_TEMP 0x23e00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var (V_TEMP 0x7ef00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ef00)) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7f100) (BinOp OP_MINUS (Var R_RDX) (Var (V_TEMP 0x7ef00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec3139: JZ 0xffffffff81ec3172 *)
(* 18446744071594324281: JZ 0xffffffff81ec3172 *)
| 0xffffffff81ec3139 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3172 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec313b: MOV qword ptr [RCX + 0x8],RAX *)
(* 18446744071594324283: MOV qword ptr [RCX + 0x8],RAX *)
| 0xffffffff81ec313b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec313f: MOV RAX,RSI *)
(* 18446744071594324287: MOV RAX,RSI *)
| 0xffffffff81ec313f => Some (3,
	Move R_RAX (Var R_RSI)
)

(* 0xffffffff81ec3142: JMP 0xffffffff81ec2fff *)
(* 18446744071594324290: JMP 0xffffffff81ec2fff *)
| 0xffffffff81ec3142 => Some (5,
	Jmp (Word 0xffffffff81ec2fff 64)
)

(* 0xffffffff81ec3147: MOV qword ptr [R8],RSI *)
(* 18446744071594324295: MOV qword ptr [R8],RSI *)
| 0xffffffff81ec3147 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_R8) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec314a: TEST RSI,RSI *)
(* 18446744071594324298: TEST RSI,RSI *)
| 0xffffffff81ec314a => Some (3,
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

(* 0xffffffff81ec314d: JZ 0xffffffff81ec2fe2 *)
(* 18446744071594324301: JZ 0xffffffff81ec2fe2 *)
| 0xffffffff81ec314d => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec2fe2 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3153: MOV qword ptr [RSI],RAX *)
(* 18446744071594324307: MOV qword ptr [RSI],RAX *)
| 0xffffffff81ec3153 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3156: RET *)
(* 18446744071594324310: RET *)
| 0xffffffff81ec3156 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec3157: MOV RAX,qword ptr [RDI] *)
(* 18446744071594324311: MOV RAX,qword ptr [RDI] *)
| 0xffffffff81ec3157 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec315a: MOV qword ptr [RCX],RAX *)
(* 18446744071594324314: MOV qword ptr [RCX],RAX *)
| 0xffffffff81ec315a => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RCX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec315d: AND RAX,-0x4 *)
(* 18446744071594324317: AND RAX,-0x4 *)
| 0xffffffff81ec315d => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (BinOp OP_AND (Var R_RAX) (Word 0xfffffffffffffffc 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec3161: JZ 0xffffffff81ec317e *)
(* 18446744071594324321: JZ 0xffffffff81ec317e *)
| 0xffffffff81ec3161 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec317e 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3163: CMP RDI,qword ptr [RAX + 0x10] *)
(* 18446744071594324323: CMP RDI,qword ptr [RAX + 0x10] *)
| 0xffffffff81ec3163 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move (V_TEMP 0x7ef00) (Var (V_TEMP 0x23e00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDI) (Var (V_TEMP 0x7ef00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDI) (Var (V_TEMP 0x7ef00))) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ef00)) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7f100) (BinOp OP_MINUS (Var R_RDI) (Var (V_TEMP 0x7ef00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7f100)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7f100)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec3167: JZ 0xffffffff81ec3207 *)
(* 18446744071594324327: JZ 0xffffffff81ec3207 *)
| 0xffffffff81ec3167 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3207 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec316d: MOV qword ptr [RAX + 0x8],RCX *)
(* 18446744071594324333: MOV qword ptr [RAX + 0x8],RCX *)
| 0xffffffff81ec316d => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3171: RET *)
(* 18446744071594324337: RET *)
| 0xffffffff81ec3171 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec3172: MOV qword ptr [RCX + 0x10],RAX *)
(* 18446744071594324338: MOV qword ptr [RCX + 0x10],RAX *)
| 0xffffffff81ec3172 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3176: MOV RAX,RSI *)
(* 18446744071594324342: MOV RAX,RSI *)
| 0xffffffff81ec3176 => Some (3,
	Move R_RAX (Var R_RSI)
)

(* 0xffffffff81ec3179: JMP 0xffffffff81ec2fff *)
(* 18446744071594324345: JMP 0xffffffff81ec2fff *)
| 0xffffffff81ec3179 => Some (5,
	Jmp (Word 0xffffffff81ec2fff 64)
)

(* 0xffffffff81ec317e: MOV qword ptr [R8],RCX *)
(* 18446744071594324350: MOV qword ptr [R8],RCX *)
| 0xffffffff81ec317e => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_R8) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3181: RET *)
(* 18446744071594324353: RET *)
| 0xffffffff81ec3181 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec3182: MOV qword ptr [RCX + 0x10],RAX *)
(* 18446744071594324354: MOV qword ptr [RCX + 0x10],RAX *)
| 0xffffffff81ec3182 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3186: MOV RAX,RSI *)
(* 18446744071594324358: MOV RAX,RSI *)
| 0xffffffff81ec3186 => Some (3,
	Move R_RAX (Var R_RSI)
)

(* 0xffffffff81ec3189: JMP 0xffffffff81ec2faa *)
(* 18446744071594324361: JMP 0xffffffff81ec2faa *)
| 0xffffffff81ec3189 => Some (5,
	Jmp (Word 0xffffffff81ec2faa 64)
)

(* 0xffffffff81ec318e: MOV qword ptr [RDX + 0x10],RSI *)
(* 18446744071594324366: MOV qword ptr [RDX + 0x10],RSI *)
| 0xffffffff81ec318e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3192: JMP 0xffffffff81ec3105 *)
(* 18446744071594324370: JMP 0xffffffff81ec3105 *)
| 0xffffffff81ec3192 => Some (5,
	Jmp (Word 0xffffffff81ec3105 64)
)

(* 0xffffffff81ec3197: MOV qword ptr [R8],RAX *)
(* 18446744071594324375: MOV qword ptr [R8],RAX *)
| 0xffffffff81ec3197 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_R8) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec319a: MOV RAX,RSI *)
(* 18446744071594324378: MOV RAX,RSI *)
| 0xffffffff81ec319a => Some (3,
	Move R_RAX (Var R_RSI)
)

(* 0xffffffff81ec319d: JMP 0xffffffff81ec2fff *)
(* 18446744071594324381: JMP 0xffffffff81ec2fff *)
| 0xffffffff81ec319d => Some (5,
	Jmp (Word 0xffffffff81ec2fff 64)
)

(* 0xffffffff81ec31a2: MOV RSI,qword ptr [RCX + 0x8] *)
(* 18446744071594324386: MOV RSI,qword ptr [RCX + 0x8] *)
| 0xffffffff81ec31a2 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RSI (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec31a6: MOV qword ptr [RAX + 0x10],RSI *)
(* 18446744071594324390: MOV qword ptr [RAX + 0x10],RSI *)
| 0xffffffff81ec31a6 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec31aa: MOV qword ptr [RCX + 0x8],RAX *)
(* 18446744071594324394: MOV qword ptr [RCX + 0x8],RAX *)
| 0xffffffff81ec31aa => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec31ae: MOV qword ptr [RDX + 0x8],RCX *)
(* 18446744071594324398: MOV qword ptr [RDX + 0x8],RCX *)
| 0xffffffff81ec31ae => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec31b2: TEST RSI,RSI *)
(* 18446744071594324402: TEST RSI,RSI *)
| 0xffffffff81ec31b2 => Some (3,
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

(* 0xffffffff81ec31b5: JZ 0xffffffff81ec3211 *)
(* 18446744071594324405: JZ 0xffffffff81ec3211 *)
| 0xffffffff81ec31b5 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3211 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec31b7: LEA RDI,[RAX + 0x1] *)
(* 18446744071594324407: LEA RDI,[RAX + 0x1] *)
| 0xffffffff81ec31b7 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move R_RDI (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec31bb: MOV qword ptr [RSI],RDI *)
(* 18446744071594324411: MOV qword ptr [RSI],RDI *)
| 0xffffffff81ec31bb => Some (3,
	Move (V_TEMP 0xd500) (Var R_RDI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec31be: MOV RSI,RAX *)
(* 18446744071594324414: MOV RSI,RAX *)
| 0xffffffff81ec31be => Some (3,
	Move R_RSI (Var R_RAX)
)

(* 0xffffffff81ec31c1: MOV RAX,RCX *)
(* 18446744071594324417: MOV RAX,RCX *)
| 0xffffffff81ec31c1 => Some (3,
	Move R_RAX (Var R_RCX)
)

(* 0xffffffff81ec31c4: MOV RCX,qword ptr [RAX + 0x10] *)
(* 18446744071594324420: MOV RCX,qword ptr [RAX + 0x10] *)
| 0xffffffff81ec31c4 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec31c8: LEA RDI,[RAX + 0x1] *)
(* 18446744071594324424: LEA RDI,[RAX + 0x1] *)
| 0xffffffff81ec31c8 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move R_RDI (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec31cc: MOV qword ptr [RDX + 0x8],RCX *)
(* 18446744071594324428: MOV qword ptr [RDX + 0x8],RCX *)
| 0xffffffff81ec31cc => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec31d0: MOV qword ptr [RAX + 0x10],RDX *)
(* 18446744071594324432: MOV qword ptr [RAX + 0x10],RDX *)
| 0xffffffff81ec31d0 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec31d4: MOV qword ptr [RSI],RDI *)
(* 18446744071594324436: MOV qword ptr [RSI],RDI *)
| 0xffffffff81ec31d4 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RDI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec31d7: TEST RCX,RCX *)
(* 18446744071594324439: TEST RCX,RCX *)
| 0xffffffff81ec31d7 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5d00) (BinOp OP_AND (Var R_RCX) (Var R_RCX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5d00)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5d00)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec31da: JZ 0xffffffff81ec31e8 *)
(* 18446744071594324442: JZ 0xffffffff81ec31e8 *)
| 0xffffffff81ec31da => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec31e8 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec31dc: MOV RSI,qword ptr [RCX] *)
(* 18446744071594324444: MOV RSI,qword ptr [RCX] *)
| 0xffffffff81ec31dc => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RCX) LittleE 8) $;
	Move R_RSI (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec31df: AND ESI,0x1 *)
(* 18446744071594324447: AND ESI,0x1 *)
| 0xffffffff81ec31df => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0x1 32))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RSI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RSI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec31e2: ADD RSI,RDX *)
(* 18446744071594324450: ADD RSI,RDX *)
| 0xffffffff81ec31e2 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RSI) (Var R_RDX)) (Var R_RSI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RSI) (Var R_RDX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RSI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RSI (BinOp OP_PLUS (Var R_RSI) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RSI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RSI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RSI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec31e5: MOV qword ptr [RCX],RSI *)
(* 18446744071594324453: MOV qword ptr [RCX],RSI *)
| 0xffffffff81ec31e5 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RCX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec31e8: MOV RCX,qword ptr [RDX] *)
(* 18446744071594324456: MOV RCX,qword ptr [RDX] *)
| 0xffffffff81ec31e8 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDX) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec31eb: MOV qword ptr [RAX],RCX *)
(* 18446744071594324459: MOV qword ptr [RAX],RCX *)
| 0xffffffff81ec31eb => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec31ee: MOV qword ptr [RDX],RDI *)
(* 18446744071594324462: MOV qword ptr [RDX],RDI *)
| 0xffffffff81ec31ee => Some (3,
	Move (V_TEMP 0xd500) (Var R_RDI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec31f1: AND RCX,-0x4 *)
(* 18446744071594324465: AND RCX,-0x4 *)
| 0xffffffff81ec31f1 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (BinOp OP_AND (Var R_RCX) (Word 0xfffffffffffffffc 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RCX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RCX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RCX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec31f5: JNZ 0xffffffff81ec3078 *)
(* 18446744071594324469: JNZ 0xffffffff81ec3078 *)
| 0xffffffff81ec31f5 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec3078 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec31fb: MOV qword ptr [R8],RAX *)
(* 18446744071594324475: MOV qword ptr [R8],RAX *)
| 0xffffffff81ec31fb => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_R8) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec31fe: RET *)
(* 18446744071594324478: RET *)
| 0xffffffff81ec31fe => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec31ff: ADD RAX,0x1 *)
(* 18446744071594324479: ADD RAX,0x1 *)
| 0xffffffff81ec31ff => Some (4,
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

(* 0xffffffff81ec3203: MOV qword ptr [RDX],RAX *)
(* 18446744071594324483: MOV qword ptr [RDX],RAX *)
| 0xffffffff81ec3203 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3206: RET *)
(* 18446744071594324486: RET *)
| 0xffffffff81ec3206 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec3207: MOV qword ptr [RAX + 0x10],RCX *)
(* 18446744071594324487: MOV qword ptr [RAX + 0x10],RCX *)
| 0xffffffff81ec3207 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec320b: RET *)
(* 18446744071594324491: RET *)
| 0xffffffff81ec320b => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec320c: MOV qword ptr [RCX + 0x10],RAX *)
(* 18446744071594324492: MOV qword ptr [RCX + 0x10],RAX *)
| 0xffffffff81ec320c => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3210: RET *)
(* 18446744071594324496: RET *)
| 0xffffffff81ec3210 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec3211: MOV RSI,RAX *)
(* 18446744071594324497: MOV RSI,RAX *)
| 0xffffffff81ec3211 => Some (3,
	Move R_RSI (Var R_RAX)
)

(* 0xffffffff81ec3214: MOV RAX,RCX *)
(* 18446744071594324500: MOV RAX,RCX *)
| 0xffffffff81ec3214 => Some (3,
	Move R_RAX (Var R_RCX)
)

(* 0xffffffff81ec3217: JMP 0xffffffff81ec31c4 *)
(* 18446744071594324503: JMP 0xffffffff81ec31c4 *)
| 0xffffffff81ec3217 => Some (2,
	Jmp (Word 0xffffffff81ec31c4 64)
)

(* 0xffffffff81ec3219: MOV RSI,RAX *)
(* 18446744071594324505: MOV RSI,RAX *)
| 0xffffffff81ec3219 => Some (3,
	Move R_RSI (Var R_RAX)
)

(* 0xffffffff81ec321c: MOV RAX,RCX *)
(* 18446744071594324508: MOV RAX,RCX *)
| 0xffffffff81ec321c => Some (3,
	Move R_RAX (Var R_RCX)
)

(* 0xffffffff81ec321f: JMP 0xffffffff81ec3041 *)
(* 18446744071594324511: JMP 0xffffffff81ec3041 *)
| 0xffffffff81ec321f => Some (5,
	Jmp (Word 0xffffffff81ec3041 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx lk_rb_erase_amd64.
Proof. Picinae_typecheck. Qed.
