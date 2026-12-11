(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: plist_del
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_plist_del_amd64 : program := fun _ a => match a with

(* 0xffffffff81ec1360: MOV RDX,qword ptr [RDI + 0x8] *)
(* 18446744071594316640: MOV RDX,qword ptr [RDI + 0x8] *)
| 0xffffffff81ec1360 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec1364: LEA RAX,[RDI + 0x8] *)
(* 18446744071594316644: LEA RAX,[RDI + 0x8] *)
| 0xffffffff81ec1364 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move R_RAX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec1368: CMP RAX,RDX *)
(* 18446744071594316648: CMP RAX,RDX *)
| 0xffffffff81ec1368 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RAX) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RDX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec136b: JZ 0xffffffff81ec139a *)
(* 18446744071594316651: JZ 0xffffffff81ec139a *)
| 0xffffffff81ec136b => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec139a 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec136d: MOV RDX,qword ptr [RDI + 0x18] *)
(* 18446744071594316653: MOV RDX,qword ptr [RDI + 0x18] *)
| 0xffffffff81ec136d => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x18 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec1371: MOV RCX,qword ptr [RDI + 0x8] *)
(* 18446744071594316657: MOV RCX,qword ptr [RDI + 0x8] *)
| 0xffffffff81ec1371 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec1375: CMP RSI,RDX *)
(* 18446744071594316661: CMP RSI,RDX *)
| 0xffffffff81ec1375 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RSI) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_RDX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_RDX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec1378: JZ 0xffffffff81ec1387 *)
(* 18446744071594316664: JZ 0xffffffff81ec1387 *)
| 0xffffffff81ec1378 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec1387 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec137a: MOV R8,qword ptr [RDX + -0x10] *)
(* 18446744071594316666: MOV R8,qword ptr [RDX + -0x10] *)
| 0xffffffff81ec137a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffff0 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_R8 (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec137e: LEA RSI,[RDX + -0x10] *)
(* 18446744071594316670: LEA RSI,[RDX + -0x10] *)
| 0xffffffff81ec137e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffff0 64)) $;
	Move R_RSI (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec1382: CMP RSI,R8 *)
(* 18446744071594316674: CMP RSI,R8 *)
| 0xffffffff81ec1382 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RSI) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7e000)) (Var R_R8)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7e000)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R8)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R8)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R8) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move (V_TEMP 0x7e200) (BinOp OP_MINUS (Var (V_TEMP 0x7e000)) (Var R_R8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7e200)) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7e200)) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec1385: JZ 0xffffffff81ec13b6 *)
(* 18446744071594316677: JZ 0xffffffff81ec13b6 *)
| 0xffffffff81ec1385 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec13b6 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec1387: MOV RDX,qword ptr [RDI + 0x10] *)
(* 18446744071594316679: MOV RDX,qword ptr [RDI + 0x10] *)
| 0xffffffff81ec1387 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec138b: MOV qword ptr [RCX + 0x8],RDX *)
(* 18446744071594316683: MOV qword ptr [RCX + 0x8],RDX *)
| 0xffffffff81ec138b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec138f: MOV qword ptr [RDX],RCX *)
(* 18446744071594316687: MOV qword ptr [RDX],RCX *)
| 0xffffffff81ec138f => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec1392: MOV qword ptr [RDI + 0x8],RAX *)
(* 18446744071594316690: MOV qword ptr [RDI + 0x8],RAX *)
| 0xffffffff81ec1392 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec1396: MOV qword ptr [RDI + 0x10],RAX *)
(* 18446744071594316694: MOV qword ptr [RDI + 0x10],RAX *)
| 0xffffffff81ec1396 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec139a: MOV RCX,qword ptr [RDI + 0x18] *)
(* 18446744071594316698: MOV RCX,qword ptr [RDI + 0x18] *)
| 0xffffffff81ec139a => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x18 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec139e: MOV RDX,qword ptr [RDI + 0x20] *)
(* 18446744071594316702: MOV RDX,qword ptr [RDI + 0x20] *)
| 0xffffffff81ec139e => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec13a2: LEA RAX,[RDI + 0x18] *)
(* 18446744071594316706: LEA RAX,[RDI + 0x18] *)
| 0xffffffff81ec13a2 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x18 64)) $;
	Move R_RAX (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec13a6: MOV qword ptr [RCX + 0x8],RDX *)
(* 18446744071594316710: MOV qword ptr [RCX + 0x8],RDX *)
| 0xffffffff81ec13a6 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec13aa: MOV qword ptr [RDX],RCX *)
(* 18446744071594316714: MOV qword ptr [RDX],RCX *)
| 0xffffffff81ec13aa => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec13ad: MOV qword ptr [RDI + 0x18],RAX *)
(* 18446744071594316717: MOV qword ptr [RDI + 0x18],RAX *)
| 0xffffffff81ec13ad => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x18 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec13b1: MOV qword ptr [RDI + 0x20],RAX *)
(* 18446744071594316721: MOV qword ptr [RDI + 0x20],RAX *)
| 0xffffffff81ec13b1 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x20 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec13b5: RET *)
(* 18446744071594316725: RET *)
| 0xffffffff81ec13b5 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec13b6: MOV qword ptr [RCX + 0x8],RSI *)
(* 18446744071594316726: MOV qword ptr [RCX + 0x8],RSI *)
| 0xffffffff81ec13b6 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec13ba: MOV qword ptr [RDX + -0x10],RCX *)
(* 18446744071594316730: MOV qword ptr [RDX + -0x10],RCX *)
| 0xffffffff81ec13ba => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffff0 64)) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec13be: MOV RCX,RSI *)
(* 18446744071594316734: MOV RCX,RSI *)
| 0xffffffff81ec13be => Some (3,
	Move R_RCX (Var R_RSI)
)

(* 0xffffffff81ec13c1: MOV qword ptr [RDX + -0x8],RAX *)
(* 18446744071594316737: MOV qword ptr [RDX + -0x8],RAX *)
| 0xffffffff81ec13c1 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0xfffffffffffffff8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec13c5: MOV qword ptr [RDI + 0x8],RSI *)
(* 18446744071594316741: MOV qword ptr [RDI + 0x8],RSI *)
| 0xffffffff81ec13c5 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RSI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec13c9: JMP 0xffffffff81ec1387 *)
(* 18446744071594316745: JMP 0xffffffff81ec1387 *)
| 0xffffffff81ec13c9 => Some (2,
	Jmp (Word 0xffffffff81ec1387 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx lk_plist_del_amd64.
Proof. Picinae_typecheck. Qed.
