(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: rb_insert_color
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_rb_insert_color_amd64 : program := fun _ a => match a with

(* 0xffffffff81ec33c0: MOV RAX,qword ptr [RDI] *)
(* 18446744071594324928: MOV RAX,qword ptr [RDI] *)
| 0xffffffff81ec33c0 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDI) LittleE 8) $;
	Move R_RAX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec33c3: TEST RAX,RAX *)
(* 18446744071594324931: TEST RAX,RAX *)
| 0xffffffff81ec33c3 => Some (3,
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

(* 0xffffffff81ec33c6: JZ 0xffffffff81ec3479 *)
(* 18446744071594324934: JZ 0xffffffff81ec3479 *)
| 0xffffffff81ec33c6 => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3479 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec33cc: MOV RDX,qword ptr [RAX] *)
(* 18446744071594324940: MOV RDX,qword ptr [RAX] *)
| 0xffffffff81ec33cc => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RAX) LittleE 8) $;
	Move R_RDX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec33cf: TEST DL,0x1 *)
(* 18446744071594324943: TEST DL,0x1 *)
| 0xffffffff81ec33cf => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe4f00) (BinOp OP_AND (Extract 7 0 (Var R_RDX)) (Word 0x1 8)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe4f00)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe4f00)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec33d2: JNZ 0xffffffff81ec342c *)
(* 18446744071594324946: JNZ 0xffffffff81ec342c *)
| 0xffffffff81ec33d2 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec342c 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec33d4: MOV RCX,qword ptr [RDX + 0x8] *)
(* 18446744071594324948: MOV RCX,qword ptr [RDX + 0x8] *)
| 0xffffffff81ec33d4 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec33d8: CMP RCX,RAX *)
(* 18446744071594324952: CMP RCX,RAX *)
| 0xffffffff81ec33d8 => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RCX) $;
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

(* 0xffffffff81ec33db: JZ 0xffffffff81ec342d *)
(* 18446744071594324955: JZ 0xffffffff81ec342d *)
| 0xffffffff81ec33db => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec342d 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec33dd: TEST RCX,RCX *)
(* 18446744071594324957: TEST RCX,RCX *)
| 0xffffffff81ec33dd => Some (3,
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

(* 0xffffffff81ec33e0: JZ 0xffffffff81ec33e7 *)
(* 18446744071594324960: JZ 0xffffffff81ec33e7 *)
| 0xffffffff81ec33e0 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec33e7 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec33e2: TEST byte ptr [RCX],0x1 *)
(* 18446744071594324962: TEST byte ptr [RCX],0x1 *)
| 0xffffffff81ec33e2 => Some (3,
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

(* 0xffffffff81ec33e5: JZ 0xffffffff81ec3456 *)
(* 18446744071594324965: JZ 0xffffffff81ec3456 *)
| 0xffffffff81ec33e5 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3456 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec33e7: MOV RCX,qword ptr [RAX + 0x8] *)
(* 18446744071594324967: MOV RCX,qword ptr [RAX + 0x8] *)
| 0xffffffff81ec33e7 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec33eb: CMP RCX,RDI *)
(* 18446744071594324971: CMP RCX,RDI *)
| 0xffffffff81ec33eb => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RCX) $;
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

(* 0xffffffff81ec33ee: JZ 0xffffffff81ec3481 *)
(* 18446744071594324974: JZ 0xffffffff81ec3481 *)
| 0xffffffff81ec33ee => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3481 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec33f4: MOV RDI,RAX *)
(* 18446744071594324980: MOV RDI,RAX *)
| 0xffffffff81ec33f4 => Some (3,
	Move R_RDI (Var R_RAX)
)

(* 0xffffffff81ec33f7: MOV qword ptr [RDX + 0x10],RCX *)
(* 18446744071594324983: MOV qword ptr [RDX + 0x10],RCX *)
| 0xffffffff81ec33f7 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec33fb: MOV qword ptr [RAX + 0x8],RDX *)
(* 18446744071594324987: MOV qword ptr [RAX + 0x8],RDX *)
| 0xffffffff81ec33fb => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec33ff: TEST RCX,RCX *)
(* 18446744071594324991: TEST RCX,RCX *)
| 0xffffffff81ec33ff => Some (3,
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

(* 0xffffffff81ec3402: JZ 0xffffffff81ec340b *)
(* 18446744071594324994: JZ 0xffffffff81ec340b *)
| 0xffffffff81ec3402 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec340b 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3404: LEA R8,[RDX + 0x1] *)
(* 18446744071594324996: LEA R8,[RDX + 0x1] *)
| 0xffffffff81ec3404 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) $;
	Move R_R8 (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec3408: MOV qword ptr [RCX],R8 *)
(* 18446744071594325000: MOV qword ptr [RCX],R8 *)
| 0xffffffff81ec3408 => Some (3,
	Move (V_TEMP 0xd500) (Var R_R8) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RCX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec340b: MOV RCX,qword ptr [RDX] *)
(* 18446744071594325003: MOV RCX,qword ptr [RDX] *)
| 0xffffffff81ec340b => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDX) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec340e: MOV qword ptr [RAX],RCX *)
(* 18446744071594325006: MOV qword ptr [RAX],RCX *)
| 0xffffffff81ec340e => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3411: MOV qword ptr [RDX],RDI *)
(* 18446744071594325009: MOV qword ptr [RDX],RDI *)
| 0xffffffff81ec3411 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RDI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3414: AND RCX,-0x4 *)
(* 18446744071594325012: AND RCX,-0x4 *)
| 0xffffffff81ec3414 => Some (4,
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

(* 0xffffffff81ec3418: JZ 0xffffffff81ec3429 *)
(* 18446744071594325016: JZ 0xffffffff81ec3429 *)
| 0xffffffff81ec3418 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3429 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec341a: CMP RDX,qword ptr [RCX + 0x10] *)
(* 18446744071594325018: CMP RDX,qword ptr [RCX + 0x10] *)
| 0xffffffff81ec341a => Some (4,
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

(* 0xffffffff81ec341e: JZ 0xffffffff81ec34cf *)
(* 18446744071594325022: JZ 0xffffffff81ec34cf *)
| 0xffffffff81ec341e => Some (6,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec34cf 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3424: MOV qword ptr [RCX + 0x8],RAX *)
(* 18446744071594325028: MOV qword ptr [RCX + 0x8],RAX *)
| 0xffffffff81ec3424 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3428: RET *)
(* 18446744071594325032: RET *)
| 0xffffffff81ec3428 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec3429: MOV qword ptr [RSI],RAX *)
(* 18446744071594325033: MOV qword ptr [RSI],RAX *)
| 0xffffffff81ec3429 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec342c: RET *)
(* 18446744071594325036: RET *)
| 0xffffffff81ec342c => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec342d: MOV RCX,qword ptr [RDX + 0x10] *)
(* 18446744071594325037: MOV RCX,qword ptr [RDX + 0x10] *)
| 0xffffffff81ec342d => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec3431: TEST RCX,RCX *)
(* 18446744071594325041: TEST RCX,RCX *)
| 0xffffffff81ec3431 => Some (3,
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

(* 0xffffffff81ec3434: JZ 0xffffffff81ec343b *)
(* 18446744071594325044: JZ 0xffffffff81ec343b *)
| 0xffffffff81ec3434 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec343b 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3436: TEST byte ptr [RCX],0x1 *)
(* 18446744071594325046: TEST byte ptr [RCX],0x1 *)
| 0xffffffff81ec3436 => Some (3,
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

(* 0xffffffff81ec3439: JZ 0xffffffff81ec3456 *)
(* 18446744071594325049: JZ 0xffffffff81ec3456 *)
| 0xffffffff81ec3439 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3456 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec343b: MOV RCX,qword ptr [RAX + 0x10] *)
(* 18446744071594325051: MOV RCX,qword ptr [RAX + 0x10] *)
| 0xffffffff81ec343b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec343f: CMP RCX,RDI *)
(* 18446744071594325055: CMP RCX,RDI *)
| 0xffffffff81ec343f => Some (3,
	Move (V_TEMP 0x7e000) (Var R_RCX) $;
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

(* 0xffffffff81ec3442: JZ 0xffffffff81ec34a8 *)
(* 18446744071594325058: JZ 0xffffffff81ec34a8 *)
| 0xffffffff81ec3442 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec34a8 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3444: MOV RDI,RAX *)
(* 18446744071594325060: MOV RDI,RAX *)
| 0xffffffff81ec3444 => Some (3,
	Move R_RDI (Var R_RAX)
)

(* 0xffffffff81ec3447: MOV qword ptr [RDX + 0x8],RCX *)
(* 18446744071594325063: MOV qword ptr [RDX + 0x8],RCX *)
| 0xffffffff81ec3447 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec344b: MOV qword ptr [RAX + 0x10],RDX *)
(* 18446744071594325067: MOV qword ptr [RAX + 0x10],RDX *)
| 0xffffffff81ec344b => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RDX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec344f: TEST RCX,RCX *)
(* 18446744071594325071: TEST RCX,RCX *)
| 0xffffffff81ec344f => Some (3,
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

(* 0xffffffff81ec3452: JNZ 0xffffffff81ec3404 *)
(* 18446744071594325074: JNZ 0xffffffff81ec3404 *)
| 0xffffffff81ec3452 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec3404 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3454: JMP 0xffffffff81ec340b *)
(* 18446744071594325076: JMP 0xffffffff81ec340b *)
| 0xffffffff81ec3454 => Some (2,
	Jmp (Word 0xffffffff81ec340b 64)
)

(* 0xffffffff81ec3456: LEA RDI,[RDX + 0x1] *)
(* 18446744071594325078: LEA RDI,[RDX + 0x1] *)
| 0xffffffff81ec3456 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDX) (Word 0x1 64)) $;
	Move R_RDI (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec345a: MOV qword ptr [RCX],RDI *)
(* 18446744071594325082: MOV qword ptr [RCX],RDI *)
| 0xffffffff81ec345a => Some (3,
	Move (V_TEMP 0xd500) (Var R_RDI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RCX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec345d: MOV qword ptr [RAX],RDI *)
(* 18446744071594325085: MOV qword ptr [RAX],RDI *)
| 0xffffffff81ec345d => Some (3,
	Move (V_TEMP 0xd500) (Var R_RDI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3460: MOV RCX,qword ptr [RDX] *)
(* 18446744071594325088: MOV RCX,qword ptr [RDX] *)
| 0xffffffff81ec3460 => Some (3,
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var R_RDX) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec3463: MOV RDI,RDX *)
(* 18446744071594325091: MOV RDI,RDX *)
| 0xffffffff81ec3463 => Some (3,
	Move R_RDI (Var R_RDX)
)

(* 0xffffffff81ec3466: AND RCX,-0x4 *)
(* 18446744071594325094: AND RCX,-0x4 *)
| 0xffffffff81ec3466 => Some (4,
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

(* 0xffffffff81ec346a: MOV qword ptr [RDX],RCX *)
(* 18446744071594325098: MOV qword ptr [RDX],RCX *)
| 0xffffffff81ec346a => Some (3,
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec346d: MOV RAX,RCX *)
(* 18446744071594325101: MOV RAX,RCX *)
| 0xffffffff81ec346d => Some (3,
	Move R_RAX (Var R_RCX)
)

(* 0xffffffff81ec3470: TEST RCX,RCX *)
(* 18446744071594325104: TEST RCX,RCX *)
| 0xffffffff81ec3470 => Some (3,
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

(* 0xffffffff81ec3473: JNZ 0xffffffff81ec33cc *)
(* 18446744071594325107: JNZ 0xffffffff81ec33cc *)
| 0xffffffff81ec3473 => Some (6,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec33cc 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3479: MOV qword ptr [RDI],0x1 *)
(* 18446744071594325113: MOV qword ptr [RDI],0x1 *)
| 0xffffffff81ec3479 => Some (7,
	Move (V_TEMP 0xd500) (Word 0x1 64) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3480: RET *)
(* 18446744071594325120: RET *)
| 0xffffffff81ec3480 => Some (1,
	Move R_RIP (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Jmp (Var R_RIP)
)

(* 0xffffffff81ec3481: MOV RCX,qword ptr [RDI + 0x10] *)
(* 18446744071594325121: MOV RCX,qword ptr [RDI + 0x10] *)
| 0xffffffff81ec3481 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec3485: MOV qword ptr [RAX + 0x8],RCX *)
(* 18446744071594325125: MOV qword ptr [RAX + 0x8],RCX *)
| 0xffffffff81ec3485 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3489: MOV qword ptr [RDI + 0x10],RAX *)
(* 18446744071594325129: MOV qword ptr [RDI + 0x10],RAX *)
| 0xffffffff81ec3489 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec348d: TEST RCX,RCX *)
(* 18446744071594325133: TEST RCX,RCX *)
| 0xffffffff81ec348d => Some (3,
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

(* 0xffffffff81ec3490: JZ 0xffffffff81ec3499 *)
(* 18446744071594325136: JZ 0xffffffff81ec3499 *)
| 0xffffffff81ec3490 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec3499 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec3492: LEA R8,[RAX + 0x1] *)
(* 18446744071594325138: LEA R8,[RAX + 0x1] *)
| 0xffffffff81ec3492 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move R_R8 (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec3496: MOV qword ptr [RCX],R8 *)
(* 18446744071594325142: MOV qword ptr [RCX],R8 *)
| 0xffffffff81ec3496 => Some (3,
	Move (V_TEMP 0xd500) (Var R_R8) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RCX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec3499: MOV qword ptr [RAX],RDI *)
(* 18446744071594325145: MOV qword ptr [RAX],RDI *)
| 0xffffffff81ec3499 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RDI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec349c: MOV RAX,RDI *)
(* 18446744071594325148: MOV RAX,RDI *)
| 0xffffffff81ec349c => Some (3,
	Move R_RAX (Var R_RDI)
)

(* 0xffffffff81ec349f: MOV RCX,qword ptr [RDI + 0x8] *)
(* 18446744071594325151: MOV RCX,qword ptr [RDI + 0x8] *)
| 0xffffffff81ec349f => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec34a3: JMP 0xffffffff81ec33f7 *)
(* 18446744071594325155: JMP 0xffffffff81ec33f7 *)
| 0xffffffff81ec34a3 => Some (5,
	Jmp (Word 0xffffffff81ec33f7 64)
)

(* 0xffffffff81ec34a8: MOV RCX,qword ptr [RDI + 0x8] *)
(* 18446744071594325160: MOV RCX,qword ptr [RDI + 0x8] *)
| 0xffffffff81ec34a8 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec34ac: MOV qword ptr [RAX + 0x10],RCX *)
(* 18446744071594325164: MOV qword ptr [RAX + 0x10],RCX *)
| 0xffffffff81ec34ac => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RCX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec34b0: MOV qword ptr [RDI + 0x8],RAX *)
(* 18446744071594325168: MOV qword ptr [RDI + 0x8],RAX *)
| 0xffffffff81ec34b0 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec34b4: TEST RCX,RCX *)
(* 18446744071594325172: TEST RCX,RCX *)
| 0xffffffff81ec34b4 => Some (3,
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

(* 0xffffffff81ec34b7: JZ 0xffffffff81ec34c0 *)
(* 18446744071594325175: JZ 0xffffffff81ec34c0 *)
| 0xffffffff81ec34b7 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec34c0 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec34b9: LEA R8,[RAX + 0x1] *)
(* 18446744071594325177: LEA R8,[RAX + 0x1] *)
| 0xffffffff81ec34b9 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move R_R8 (Var (V_TEMP 0x8f00))
)

(* 0xffffffff81ec34bd: MOV qword ptr [RCX],R8 *)
(* 18446744071594325181: MOV qword ptr [RCX],R8 *)
| 0xffffffff81ec34bd => Some (3,
	Move (V_TEMP 0xd500) (Var R_R8) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RCX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec34c0: MOV qword ptr [RAX],RDI *)
(* 18446744071594325184: MOV qword ptr [RAX],RDI *)
| 0xffffffff81ec34c0 => Some (3,
	Move (V_TEMP 0xd500) (Var R_RDI) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RAX) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec34c3: MOV RAX,RDI *)
(* 18446744071594325187: MOV RAX,RDI *)
| 0xffffffff81ec34c3 => Some (3,
	Move R_RAX (Var R_RDI)
)

(* 0xffffffff81ec34c6: MOV RCX,qword ptr [RDI + 0x10] *)
(* 18446744071594325190: MOV RCX,qword ptr [RDI + 0x10] *)
| 0xffffffff81ec34c6 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x10 64)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 8) $;
	Move R_RCX (Var (V_TEMP 0x23e00))
)

(* 0xffffffff81ec34ca: JMP 0xffffffff81ec3447 *)
(* 18446744071594325194: JMP 0xffffffff81ec3447 *)
| 0xffffffff81ec34ca => Some (5,
	Jmp (Word 0xffffffff81ec3447 64)
)

(* 0xffffffff81ec34cf: MOV qword ptr [RCX + 0x10],RAX *)
(* 18446744071594325199: MOV qword ptr [RCX + 0x10],RAX *)
| 0xffffffff81ec34cf => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RCX) (Word 0x10 64)) $;
	Move (V_TEMP 0xd500) (Var R_RAX) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd500)) LittleE 8)
)

(* 0xffffffff81ec34d3: RET *)
(* 18446744071594325203: RET *)
| 0xffffffff81ec34d3 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_rb_insert_color_amd64.
Proof. Picinae_typecheck. Qed.
