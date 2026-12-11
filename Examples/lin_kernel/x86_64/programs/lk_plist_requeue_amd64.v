(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: plist_requeue
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_plist_requeue_amd64 : program := fun _ a => match a with

(* 0xffffffff81ec13d0: MOV RAX,qword ptr [RSI] *)
(* 18446744071594316752: MOV RAX,qword ptr [RSI] *)
| 0xffffffff81ec13d0 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RSI) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec13d3: MOV R9,RSI *)
(* 18446744071594316755: MOV R9,RSI *)
| 0xffffffff81ec13d3 => Some (3,
	Move R_R9 (Var R_RSI)
)

(* 0xffffffff81ec13d6: CMP RSI,RAX *)
(* 18446744071594316758: CMP RSI,RAX *)
| 0xffffffff81ec13d6 => Some (3,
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

(* 0xffffffff81ec13d9: JZ 0xffffffff81ec1468 *)
(* 18446744071594316761: JZ 0xffffffff81ec1468 *)
| 0xffffffff81ec13d9 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec1468 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec13df: MOV RAX,qword ptr [RDI + 0x18] *)
(* 18446744071594316767: MOV RAX,qword ptr [RDI + 0x18] *)
| 0xffffffff81ec13df => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x18 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec13e3: LEA R10,[RDI + 0x18] *)
(* 18446744071594316771: LEA R10,[RDI + 0x18] *)
| 0xffffffff81ec13e3 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x18 64)) $;
	Move R_R10 (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec13e7: CMP R10,RAX *)
(* 18446744071594316775: CMP R10,RAX *)
| 0xffffffff81ec13e7 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_R10) $;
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

(* 0xffffffff81ec13ea: JZ 0xffffffff81ec146b *)
(* 18446744071594316778: JZ 0xffffffff81ec146b *)
| 0xffffffff81ec13ea => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec146b 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec13ec: MOV RAX,qword ptr [RSI + 0x8] *)
(* 18446744071594316780: MOV RAX,qword ptr [RSI + 0x8] *)
| 0xffffffff81ec13ec => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec13f0: SUB RAX,0x18 *)
(* 18446744071594316784: SUB RAX,0x18 *)
| 0xffffffff81ec13f0 => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Word 0x18 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Word 0x18 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Word 0x18 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x18 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Word 0x18 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec13f4: CMP RDI,RAX *)
(* 18446744071594316788: CMP RDI,RAX *)
| 0xffffffff81ec13f4 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RDI) $;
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

(* 0xffffffff81ec13f7: JZ 0xffffffff81ec1405 *)
(* 18446744071594316791: JZ 0xffffffff81ec1405 *)
| 0xffffffff81ec13f7 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec1405 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec13f9: MOV R11,qword ptr [RDI + 0x18] *)
(* 18446744071594316793: MOV R11,qword ptr [RDI + 0x18] *)
| 0xffffffff81ec13f9 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x18 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_R11 (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec13fd: MOV EAX,dword ptr [R11 + -0x18] *)
(* 18446744071594316797: MOV EAX,dword ptr [R11 + -0x18] *)
| 0xffffffff81ec13fd => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R11) (Word 0xffffffffffffffe8 64)) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 4) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x23d00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0xffffffff81ec1401: CMP dword ptr [RDI],EAX *)
(* 18446744071594316801: CMP dword ptr [RDI],EAX *)
| 0xffffffff81ec1401 => Some (2,
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var R_RDI) LittleE 4) $;
	Move (V_TEMP 0x7dd00) (Var (V_TEMP 0x23d00)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RAX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7dd00)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RAX))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RAX)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7df00) (BinOp OP_MINUS (Var (V_TEMP 0x7dd00)) (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7df00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7df00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec1403: JZ 0xffffffff81ec1406 *)
(* 18446744071594316803: JZ 0xffffffff81ec1406 *)
| 0xffffffff81ec1403 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec1406 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec1405: RET *)
(* 18446744071594316805: RET *)
| 0xffffffff81ec1405 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec1406: CALL 0xffffffff81ec1360 *)
(* 18446744071594316806: CALL 0xffffffff81ec1360 *)
| 0xffffffff81ec1406 => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0xffffffff81ec140b 64) LittleE 8) $;
	Jmp (Word 0xffffffff81ec1360 64)
)

(* 0xffffffff81ec140b: MOV RDX,qword ptr [R11 + -0x10] *)
(* 18446744071594316811: MOV RDX,qword ptr [R11 + -0x10] *)
| 0xffffffff81ec140b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R11) (Word 0xfffffffffffffff0 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec140f: LEA RAX,[R11 + -0x10] *)
(* 18446744071594316815: LEA RAX,[R11 + -0x10] *)
| 0xffffffff81ec140f => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R11) (Word 0xfffffffffffffff0 64)) $;
	Move R_RAX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec1413: CMP RDX,RAX *)
(* 18446744071594316819: CMP RDX,RAX *)
| 0xffffffff81ec1413 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RDX) $;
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

(* 0xffffffff81ec1416: JZ 0xffffffff81ec1442 *)
(* 18446744071594316822: JZ 0xffffffff81ec1442 *)
| 0xffffffff81ec1416 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec1442 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec1418: MOV RAX,qword ptr [R9] *)
(* 18446744071594316824: MOV RAX,qword ptr [R9] *)
| 0xffffffff81ec1418 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_R9) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec141b: MOV RDX,qword ptr [R11 + -0x10] *)
(* 18446744071594316827: MOV RDX,qword ptr [R11 + -0x10] *)
| 0xffffffff81ec141b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R11) (Word 0xfffffffffffffff0 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec141f: SUB RAX,0x10 *)
(* 18446744071594316831: SUB RAX,0x10 *)
| 0xffffffff81ec141f => Some (4,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RAX) (Word 0x10 64)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RAX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Word 0x10 64)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RAX) (Word 0x10 64)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x10 64) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RAX (BinOp OP_MINUS (Var R_RAX) (Word 0x10 64)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec1423: LEA RCX,[RDX + 0x10] *)
(* 18446744071594316835: LEA RCX,[RDX + 0x10] *)
| 0xffffffff81ec1423 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move R_RCX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec1427: CMP RDX,RAX *)
(* 18446744071594316839: CMP RDX,RAX *)
| 0xffffffff81ec1427 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RDX) $;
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

(* 0xffffffff81ec142a: CMOVNZ R9,RCX *)
(* 18446744071594316842: CMOVNZ R9,RCX *)
| 0xffffffff81ec142a => Some (4,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	Move (V_TEMP 0x7b800) (Var R_RCX) $;
	Move (V_TEMP 0x7b900) (BinOp OP_XOR (Var (V_TEMP 0x24f00)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x7b900))) (
		Jmp (Word 0xffffffff81ec142e 64)
	) (* else *) (
		Nop
	) $;
	Move R_R9 (Var (V_TEMP 0x7b800))
)

(* 0xffffffff81ec142e: MOV RAX,qword ptr [R9 + 0x8] *)
(* 18446744071594316846: MOV RAX,qword ptr [R9 + 0x8] *)
| 0xffffffff81ec142e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R9) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec1432: MOV qword ptr [R9 + 0x8],R10 *)
(* 18446744071594316850: MOV qword ptr [R9 + 0x8],R10 *)
| 0xffffffff81ec1432 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_R9) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_R10) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec1436: MOV qword ptr [RDI + 0x18],R9 *)
(* 18446744071594316854: MOV qword ptr [RDI + 0x18],R9 *)
| 0xffffffff81ec1436 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x18 64)) $;
	Move (V_TEMP 0xd500) (Var R_R9) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec143a: MOV qword ptr [RDI + 0x20],RAX *)
(* 18446744071594316858: MOV qword ptr [RDI + 0x20],RAX *)
| 0xffffffff81ec143a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec143e: MOV qword ptr [RAX],R10 *)
(* 18446744071594316862: MOV qword ptr [RAX],R10 *)
| 0xffffffff81ec143e => Some (3,
	Move (V_TEMP 0xd500) (Var R_R10) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec1441: RET *)
(* 18446744071594316865: RET *)
| 0xffffffff81ec1441 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec1442: MOV RAX,qword ptr [R11] *)
(* 18446744071594316866: MOV RAX,qword ptr [R11] *)
| 0xffffffff81ec1442 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_R11) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec1445: LEA RDX,[RAX + -0x18] *)
(* 18446744071594316869: LEA RDX,[RAX + -0x18] *)
| 0xffffffff81ec1445 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0xffffffffffffffe8 64)) $;
	Move R_RDX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec1449: CMP R9,RAX *)
(* 18446744071594316873: CMP R9,RAX *)
| 0xffffffff81ec1449 => Some (3,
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

(* 0xffffffff81ec144c: JZ 0xffffffff81ec142e *)
(* 18446744071594316876: JZ 0xffffffff81ec142e *)
| 0xffffffff81ec144c => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec142e 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec144e: MOV ECX,dword ptr [RDI] *)
(* 18446744071594316878: MOV ECX,dword ptr [RDI] *)
| 0xffffffff81ec144e => Some (2,
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var R_RDI) LittleE 4) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x23d00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0xffffffff81ec1450: JMP 0xffffffff81ec145f *)
(* 18446744071594316880: JMP 0xffffffff81ec145f *)
| 0xffffffff81ec1450 => Some (2,
	Jmp (Word 0xffffffff81ec145f 64)
)

(* 0xffffffff81ec1452: MOV RAX,qword ptr [RDX + 0x18] *)
(* 18446744071594316882: MOV RAX,qword ptr [RDX + 0x18] *)
| 0xffffffff81ec1452 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x18 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec1456: LEA RDX,[RAX + -0x18] *)
(* 18446744071594316886: LEA RDX,[RAX + -0x18] *)
| 0xffffffff81ec1456 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0xffffffffffffffe8 64)) $;
	Move R_RDX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec145a: CMP RAX,R9 *)
(* 18446744071594316890: CMP RAX,R9 *)
| 0xffffffff81ec145a => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_R9)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R9)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R9)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R9) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R9)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec145d: JZ 0xffffffff81ec142e *)
(* 18446744071594316893: JZ 0xffffffff81ec142e *)
| 0xffffffff81ec145d => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec142e 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec145f: CMP ECX,dword ptr [RDX] *)
(* 18446744071594316895: CMP ECX,dword ptr [RDX] *)
| 0xffffffff81ec145f => Some (2,
	Move (V_TEMP 0xd400) (Load (Var V_MEM64) (Var R_RDX) LittleE 4) $;
	Move (V_TEMP 0x7ec00) (Var (V_TEMP 0xd400)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Extract 31 0 (Var R_RCX)) (Var (V_TEMP 0x7ec00))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RCX)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Var (V_TEMP 0x7ec00))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Var (V_TEMP 0x7ec00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7ec00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0x7ee00) (BinOp OP_MINUS (Extract 31 0 (Var R_RCX)) (Var (V_TEMP 0x7ec00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7ee00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7ee00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7ee00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec1461: JZ 0xffffffff81ec1452 *)
(* 18446744071594316897: JZ 0xffffffff81ec1452 *)
| 0xffffffff81ec1461 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec1452 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec1463: MOV R9,RAX *)
(* 18446744071594316899: MOV R9,RAX *)
| 0xffffffff81ec1463 => Some (3,
	Move R_R9 (Var R_RAX)
)

(* 0xffffffff81ec1466: JMP 0xffffffff81ec142e *)
(* 18446744071594316902: JMP 0xffffffff81ec142e *)
| 0xffffffff81ec1466 => Some (2,
	Jmp (Word 0xffffffff81ec142e 64)
)

(* 0xffffffff81ec1468: NOP *)
(* 18446744071594316904: NOP *)
| 0xffffffff81ec1468 => Some (1,
	Nop
)

(* 0xffffffff81ec1469: UD2 *)
(* 18446744071594316905: UD2 *)
| 0xffffffff81ec1469 => Some (2,
	Exn 6 (* UD2 raises #UD; rewritten by lifter/postprocess.py *)
)

(* 0xffffffff81ec146b: NOP *)
(* 18446744071594316907: NOP *)
| 0xffffffff81ec146b => Some (1,
	Nop
)

(* 0xffffffff81ec146c: UD2 *)
(* 18446744071594316908: UD2 *)
| 0xffffffff81ec146c => Some (2,
	Exn 6 (* UD2 raises #UD; rewritten by lifter/postprocess.py *)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx lk_plist_requeue_amd64.
Proof. Picinae_typecheck. Qed.
