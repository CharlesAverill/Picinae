(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: strchrnul
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_strchrnul_amd64 : program := fun _ a => match a with

(* 0xffffffff81ec5580: MOVZX EDX,byte ptr [RDI] *)
(* 18446744071594333568: MOVZX EDX,byte ptr [RDI] *)
| 0xffffffff81ec5580 => Some (3,
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var R_RDI) LittleE 1) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0xffffffff81ec5583: MOV RAX,RDI *)
(* 18446744071594333571: MOV RAX,RDI *)
| 0xffffffff81ec5583 => Some (3,
	Move R_RAX (Var R_RDI)
)

(* 0xffffffff81ec5586: TEST DL,DL *)
(* 18446744071594333574: TEST DL,DL *)
| 0xffffffff81ec5586 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_RDX)) (Extract 7 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec5588: JNZ 0xffffffff81ec5598 *)
(* 18446744071594333576: JNZ 0xffffffff81ec5598 *)
| 0xffffffff81ec5588 => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec5598 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec558a: JMP 0xffffffff81ec559d *)
(* 18446744071594333578: JMP 0xffffffff81ec559d *)
| 0xffffffff81ec558a => Some (2,
	Jmp (Word 0xffffffff81ec559d 64)
)

(* 0xffffffff81ec558c: MOVZX EDX,byte ptr [RAX + 0x1] *)
(* 18446744071594333580: MOVZX EDX,byte ptr [RAX + 0x1] *)
| 0xffffffff81ec558c => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RAX) (Word 0x1 64)) $;
	Move (V_TEMP 0x23b00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 1) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0x23b00)))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0xffffffff81ec5590: ADD RAX,0x1 *)
(* 18446744071594333584: ADD RAX,0x1 *)
| 0xffffffff81ec5590 => Some (4,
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

(* 0xffffffff81ec5594: TEST DL,DL *)
(* 18446744071594333588: TEST DL,DL *)
| 0xffffffff81ec5594 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5700) (BinOp OP_AND (Extract 7 0 (Var R_RDX)) (Extract 7 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5700)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5700)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec5596: JZ 0xffffffff81ec559d *)
(* 18446744071594333590: JZ 0xffffffff81ec559d *)
| 0xffffffff81ec5596 => Some (2,
	If (Var R_ZF) (
		Jmp (Word 0xffffffff81ec559d 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec5598: CMP SIL,DL *)
(* 18446744071594333592: CMP SIL,DL *)
| 0xffffffff81ec5598 => Some (3,
	Move (V_TEMP 0x7d700) (Extract 7 0 (Var R_RSI)) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var (V_TEMP 0x7d700)) (Extract 7 0 (Var R_RDX))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x7d700)) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d700)) (Extract 7 0 (Var R_RDX))) (Word 7 8)) (Word 1 8))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x7d700)) (Extract 7 0 (Var R_RDX))) (Word 7 8)) (Word 1 8)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 7 0 (Var R_RDX)) (Word 7 8)) (Word 1 8))) (Word 1 8))))) $;
	Move (V_TEMP 0x7d900) (BinOp OP_MINUS (Var (V_TEMP 0x7d700)) (Extract 7 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x7d900)) (Word 0x0 8)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x7d900)) (Word 0x0 8)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0x7d900)) (Word 0xff 8)) $;
	Move (V_TEMP 0x58400) (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff81ec559b: JNZ 0xffffffff81ec558c *)
(* 18446744071594333595: JNZ 0xffffffff81ec558c *)
| 0xffffffff81ec559b => Some (2,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x24f00))) (
		Jmp (Word 0xffffffff81ec558c 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff81ec559d: RET *)
(* 18446744071594333597: RET *)
| 0xffffffff81ec559d => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx lk_strchrnul_amd64.
Proof. Picinae_typecheck. Qed.
