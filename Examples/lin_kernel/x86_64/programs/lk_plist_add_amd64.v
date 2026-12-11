(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: plist_add
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_plist_add_amd64 : program := fun _ a => match a with

(* 0xffffffff81ec1280: PUSH RBP *)
(* 18446744071594316416: PUSH RBP *)
| 0xffffffff81ec1280 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBP) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81ec1281: LEA R11,[RDI + 0x18] *)
(* 18446744071594316417: LEA R11,[RDI + 0x18] *)
| 0xffffffff81ec1281 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x18 64)) $;
	Move R_R11 (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec1285: MOV R8,RDI *)
(* 18446744071594316421: MOV R8,RDI *)
| 0xffffffff81ec1285 => Some (3,
	Move R_R8 (Var R_RDI)
)

(* 0xffffffff81ec1288: MOV R10,RSI *)
(* 18446744071594316424: MOV R10,RSI *)
| 0xffffffff81ec1288 => Some (3,
	Move R_R10 (Var R_RSI)
)

(* 0xffffffff81ec128b: PUSH RBX *)
(* 18446744071594316427: PUSH RBX *)
| 0xffffffff81ec128b => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff81ec128c: MOV RAX,qword ptr [RDI + 0x18] *)
(* 18446744071594316428: MOV RAX,qword ptr [RDI + 0x18] *)
| 0xffffffff81ec128c => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x18 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec1290: CMP R11,RAX *)
(* 18446744071594316432: CMP R11,RAX *)
| 0xffffffff81ec1290 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_R11) $;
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

(* 0xffffffff81ec1293: JNZ 0xffffffff81ec1351 *)
(* 18446744071594316435: JNZ 0xffffffff81ec1351 *)
| 0xffffffff81ec1293 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec1351 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec1299: MOV RAX,qword ptr [R8 + 0x8] *)
(* 18446744071594316441: MOV RAX,qword ptr [R8 + 0x8] *)
| 0xffffffff81ec1299 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R8) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec129d: LEA RBP,[R8 + 0x8] *)
(* 18446744071594316445: LEA RBP,[R8 + 0x8] *)
| 0xffffffff81ec129d => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R8) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec12a1: CMP RBP,RAX *)
(* 18446744071594316449: CMP RBP,RAX *)
| 0xffffffff81ec12a1 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RBP) $;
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

(* 0xffffffff81ec12a4: JNZ 0xffffffff81ec1348 *)
(* 18446744071594316452: JNZ 0xffffffff81ec1348 *)
| 0xffffffff81ec12a4 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec1348 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec12aa: MOV RAX,qword ptr [RSI] *)
(* 18446744071594316458: MOV RAX,qword ptr [RSI] *)
| 0xffffffff81ec12aa => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RSI) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec12ad: CMP RSI,RAX *)
(* 18446744071594316461: CMP RSI,RAX *)
| 0xffffffff81ec12ad => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RSI) $;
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

(* 0xffffffff81ec12b0: JZ 0xffffffff81ec131c *)
(* 18446744071594316464: JZ 0xffffffff81ec131c *)
| 0xffffffff81ec12b0 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec131c 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec12b2: MOV RAX,qword ptr [RSI] *)
(* 18446744071594316466: MOV RAX,qword ptr [RSI] *)
| 0xffffffff81ec12b2 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RSI) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec12b5: XOR R9D,R9D *)
(* 18446744071594316469: XOR R9D,R9D *)
| 0xffffffff81ec12b5 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_R9 (Concat (Extract 63 32 (Var R_R9)) (BinOp OP_XOR (Extract 31 0 (Var R_R9)) (Extract 31 0 (Var R_R9)))) $;
	Move R_R9 (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_R9))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_R9)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_R9)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_R9)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec12b8: MOV ESI,dword ptr [R8] *)
(* 18446744071594316472: MOV ESI,dword ptr [R8] *)
| 0xffffffff81ec12b8 => Some (3,
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var R_R8) LittleE 4) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Var (V_TEMP 0x23d00))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0xffffffff81ec12bb: MOV RBX,qword ptr [RAX + -0x8] *)
(* 18446744071594316475: MOV RBX,qword ptr [RAX + -0x8] *)
| 0xffffffff81ec12bb => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0xfffffffffffffff8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RBX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec12bf: LEA RDI,[RAX + -0x18] *)
(* 18446744071594316479: LEA RDI,[RAX + -0x18] *)
| 0xffffffff81ec12bf => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0xffffffffffffffe8 64)) $;
	Move R_RDI (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec12c3: MOV RCX,RDI *)
(* 18446744071594316483: MOV RCX,RDI *)
| 0xffffffff81ec12c3 => Some (3,
	Move R_RCX (Var R_RDI)
)

(* 0xffffffff81ec12c6: SUB RBX,0x8 *)
(* 18446744071594316486: SUB RBX,0x8 *)
| 0xffffffff81ec12c6 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RBX) (Word 0x8 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RBX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RBX) (Word 0x8 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RBX) (Word 0x8 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RBX (BinOp OP_MINUS (Var R_RBX) (Word 0x8 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RBX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RBX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RBX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec12ca: MOV RAX,RBX *)
(* 18446744071594316490: MOV RAX,RBX *)
| 0xffffffff81ec12ca => Some (3,
	Move R_RAX (Var R_RBX)
)

(* 0xffffffff81ec12cd: JMP 0xffffffff81ec12ee *)
(* 18446744071594316493: JMP 0xffffffff81ec12ee *)
| 0xffffffff81ec12cd => Some (2,
	Jmp (Word 0xffffffff81ec12ee 64)
)

(* 0xffffffff81ec12cf: CMP ESI,dword ptr [RAX] *)
(* 18446744071594316495: CMP ESI,dword ptr [RAX] *)
| 0xffffffff81ec12cf => Some (2,
	Move (V_TEMP 0xd400) (Load (Var V_MEM64) (Var R_RAX) LittleE 4) $;
	Move (V_TEMP 0x7ec00) (Var (V_TEMP 0xd400)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0x7ec00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RSI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0x7ec00))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0x7ec00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ec00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7ee00) (BinOp OP_MINUS (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0x7ec00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7ee00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7ee00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7ee00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec12d1: JGE 0xffffffff81ec1332 *)
(* 18446744071594316497: JGE 0xffffffff81ec1332 *)
| 0xffffffff81ec12d1 => Some (2,
	Move (V_TEMP 0x25c00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25c00))) (
		Jmp (Word 0xffffffff81ec1332 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec12d3: MOV RDX,qword ptr [RCX + 0x8] *)
(* 18446744071594316499: MOV RDX,qword ptr [RCX + 0x8] *)
| 0xffffffff81ec12d3 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec12d7: MOV RAX,qword ptr [RAX + 0x10] *)
(* 18446744071594316503: MOV RAX,qword ptr [RAX + 0x10] *)
| 0xffffffff81ec12d7 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec12db: MOV R9,RCX *)
(* 18446744071594316507: MOV R9,RCX *)
| 0xffffffff81ec12db => Some (3,
	Move R_R9 (Var R_RCX)
)

(* 0xffffffff81ec12de: SUB RDX,0x8 *)
(* 18446744071594316510: SUB RDX,0x8 *)
| 0xffffffff81ec12de => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Word 0x8 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x8 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Word 0x8 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Word 0x8 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec12e2: SUB RAX,0x8 *)
(* 18446744071594316514: SUB RAX,0x8 *)
| 0xffffffff81ec12e2 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Word 0x8 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Word 0x8 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Word 0x8 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Word 0x8 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec12e6: CMP RDX,RDI *)
(* 18446744071594316518: CMP RDX,RDI *)
| 0xffffffff81ec12e6 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RDX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDI)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDI)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDI)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec12e9: JZ 0xffffffff81ec12fc *)
(* 18446744071594316521: JZ 0xffffffff81ec12fc *)
| 0xffffffff81ec12e9 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec12fc 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec12eb: MOV RCX,RDX *)
(* 18446744071594316523: MOV RCX,RDX *)
| 0xffffffff81ec12eb => Some (3,
	Move R_RCX (Var R_RDX)
)

(* 0xffffffff81ec12ee: CMP ESI,dword ptr [RCX] *)
(* 18446744071594316526: CMP ESI,dword ptr [RCX] *)
| 0xffffffff81ec12ee => Some (2,
	Move (V_TEMP 0xd400) (Load (Var V_MEM64) (Var R_RCX) LittleE 4) $;
	Move (V_TEMP 0x7ec00) (Var (V_TEMP 0xd400)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0x7ec00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RSI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0x7ec00))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0x7ec00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ec00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7ee00) (BinOp OP_MINUS (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0x7ec00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7ee00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7ee00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7ee00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec12f0: JGE 0xffffffff81ec12cf *)
(* 18446744071594316528: JGE 0xffffffff81ec12cf *)
| 0xffffffff81ec12f0 => Some (2,
	Move (V_TEMP 0x25c00) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Cast CAST_UNSIGNED 8 (Var R_OF)) (Cast CAST_UNSIGNED 8 (Var R_SF)))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25c00))) (
		Jmp (Word 0xffffffff81ec12cf 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec12f2: LEA R10,[RCX + 0x18] *)
(* 18446744071594316530: LEA R10,[RCX + 0x18] *)
| 0xffffffff81ec12f2 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x18 64)) $;
	Move R_R10 (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec12f6: MOV RDI,RCX *)
(* 18446744071594316534: MOV RDI,RCX *)
| 0xffffffff81ec12f6 => Some (3,
	Move R_RDI (Var R_RCX)
)

(* 0xffffffff81ec12f9: MOV RCX,R9 *)
(* 18446744071594316537: MOV RCX,R9 *)
| 0xffffffff81ec12f9 => Some (3,
	Move R_RCX (Var R_R9)
)

(* 0xffffffff81ec12fc: TEST RCX,RCX *)
(* 18446744071594316540: TEST RCX,RCX *)
| 0xffffffff81ec12fc => Some (3,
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

(* 0xffffffff81ec12ff: JZ 0xffffffff81ec1305 *)
(* 18446744071594316543: JZ 0xffffffff81ec1305 *)
| 0xffffffff81ec12ff => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec1305 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec1301: CMP ESI,dword ptr [RCX] *)
(* 18446744071594316545: CMP ESI,dword ptr [RCX] *)
| 0xffffffff81ec1301 => Some (2,
	Move (V_TEMP 0xd400) (Load (Var V_MEM64) (Var R_RCX) LittleE 4) $;
	Move (V_TEMP 0x7ec00) (Var (V_TEMP 0xd400)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0x7ec00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RSI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0x7ec00))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0x7ec00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ec00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7ee00) (BinOp OP_MINUS (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0x7ec00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7ee00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7ee00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7ee00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec1303: JZ 0xffffffff81ec131c *)
(* 18446744071594316547: JZ 0xffffffff81ec131c *)
| 0xffffffff81ec1303 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec131c 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec1305: MOV RAX,qword ptr [RDI + 0x10] *)
(* 18446744071594316549: MOV RAX,qword ptr [RDI + 0x10] *)
| 0xffffffff81ec1305 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec1309: MOV qword ptr [RDI + 0x10],RBP *)
(* 18446744071594316553: MOV qword ptr [RDI + 0x10],RBP *)
| 0xffffffff81ec1309 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RBP) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec130d: ADD RDI,0x8 *)
(* 18446744071594316557: ADD RDI,0x8 *)
| 0xffffffff81ec130d => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec1311: MOV qword ptr [R8 + 0x8],RDI *)
(* 18446744071594316561: MOV qword ptr [R8 + 0x8],RDI *)
| 0xffffffff81ec1311 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R8) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec1315: MOV qword ptr [R8 + 0x10],RAX *)
(* 18446744071594316565: MOV qword ptr [R8 + 0x10],RAX *)
| 0xffffffff81ec1315 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R8) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec1319: MOV qword ptr [RAX],RBP *)
(* 18446744071594316569: MOV qword ptr [RAX],RBP *)
| 0xffffffff81ec1319 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RBP) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec131c: MOV RAX,qword ptr [R10 + 0x8] *)
(* 18446744071594316572: MOV RAX,qword ptr [R10 + 0x8] *)
| 0xffffffff81ec131c => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R10) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec1320: MOV qword ptr [R10 + 0x8],R11 *)
(* 18446744071594316576: MOV qword ptr [R10 + 0x8],R11 *)
| 0xffffffff81ec1320 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R10) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_R11) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec1324: MOV qword ptr [R8 + 0x18],R10 *)
(* 18446744071594316580: MOV qword ptr [R8 + 0x18],R10 *)
| 0xffffffff81ec1324 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R8) (Word 0x18 64)) $;
	Move (V_TEMP 0xd500) (Var R_R10) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec1328: MOV qword ptr [R8 + 0x20],RAX *)
(* 18446744071594316584: MOV qword ptr [R8 + 0x20],RAX *)
| 0xffffffff81ec1328 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R8) (Word 0x20 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec132c: MOV qword ptr [RAX],R11 *)
(* 18446744071594316588: MOV qword ptr [RAX],R11 *)
| 0xffffffff81ec132c => Some (3,
	Move (V_TEMP 0xd500) (Var R_R11) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec132f: POP RBX *)
(* 18446744071594316591: POP RBX *)
| 0xffffffff81ec132f => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81ec1330: POP RBP *)
(* 18446744071594316592: POP RBP *)
| 0xffffffff81ec1330 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0xffffffff81ec1331: RET *)
(* 18446744071594316593: RET *)
| 0xffffffff81ec1331 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec1332: MOV RDX,qword ptr [RAX + 0x8] *)
(* 18446744071594316594: MOV RDX,qword ptr [RAX + 0x8] *)
| 0xffffffff81ec1332 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec1336: LEA RDI,[RDX + -0x8] *)
(* 18446744071594316598: LEA RDI,[RDX + -0x8] *)
| 0xffffffff81ec1336 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffff8 64)) $;
	Move R_RDI (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec133a: CMP RAX,RBX *)
(* 18446744071594316602: CMP RAX,RBX *)
| 0xffffffff81ec133a => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RBX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RBX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RBX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RBX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RBX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec133d: JZ 0xffffffff81ec135a *)
(* 18446744071594316605: JZ 0xffffffff81ec135a *)
| 0xffffffff81ec133d => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec135a 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec133f: LEA R10,[RDX + 0x10] *)
(* 18446744071594316607: LEA R10,[RDX + 0x10] *)
| 0xffffffff81ec133f => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move R_R10 (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec1343: MOV RCX,RAX *)
(* 18446744071594316611: MOV RCX,RAX *)
| 0xffffffff81ec1343 => Some (3,
	Move R_RCX (Var R_RAX)
)

(* 0xffffffff81ec1346: JMP 0xffffffff81ec12fc *)
(* 18446744071594316614: JMP 0xffffffff81ec12fc *)
| 0xffffffff81ec1346 => Some (2,
	Jmp (Word 0xffffffff81ec12fc 64)
)

(* 0xffffffff81ec1348: NOP *)
(* 18446744071594316616: NOP *)
| 0xffffffff81ec1348 => Some (1,
	Nop
)

(* 0xffffffff81ec1349: UD2 *)
(* 18446744071594316617: UD2 *)
| 0xffffffff81ec1349 => Some (2,
	Exn 6 (* UD2 raises #UD; rewritten by lifter/postprocess.py *)
)

(* 0xffffffff81ec1351: NOP *)
(* 18446744071594316625: NOP *)
| 0xffffffff81ec1351 => Some (1,
	Nop
)

(* 0xffffffff81ec1352: UD2 *)
(* 18446744071594316626: UD2 *)
| 0xffffffff81ec1352 => Some (2,
	Exn 6 (* UD2 raises #UD; rewritten by lifter/postprocess.py *)
)

(* 0xffffffff81ec135a: MOV RCX,RAX *)
(* 18446744071594316634: MOV RCX,RAX *)
| 0xffffffff81ec135a => Some (3,
	Move R_RCX (Var R_RAX)
)

(* 0xffffffff81ec135d: JMP 0xffffffff81ec12fc *)
(* 18446744071594316637: JMP 0xffffffff81ec12fc *)
| 0xffffffff81ec135d => Some (2,
	Jmp (Word 0xffffffff81ec12fc 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx lk_plist_add_amd64.
Proof. Picinae_typecheck. Qed.
