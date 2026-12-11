(* Automatically generated with pcode2coq
arch: amd64
file: vmlinux-6.18.67
SHA256: 2a27feaf2322ad23b4e966dbcd66b1fd16462b7119926b9d8b4fcde42fdcec4e
function: memcpy_and_pad
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition lk_memcpy_and_pad_amd64 : program := fun _ a => match a with

(* 0xffffffff816263b0: PUSH R12 *)
(* 18446744071585293232: PUSH R12 *)
| 0xffffffff816263b0 => Some (2,
	Move (V_TEMP 0x4f900) (Var R_R12) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff816263b2: MOV R12,RSI *)
(* 18446744071585293234: MOV R12,RSI *)
| 0xffffffff816263b2 => Some (3,
	Move R_R12 (Var R_RSI)
)

(* 0xffffffff816263b5: MOV RSI,RDX *)
(* 18446744071585293237: MOV RSI,RDX *)
| 0xffffffff816263b5 => Some (3,
	Move R_RSI (Var R_RDX)
)

(* 0xffffffff816263b8: PUSH RBP *)
(* 18446744071585293240: PUSH RBP *)
| 0xffffffff816263b8 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBP) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff816263b9: PUSH RBX *)
(* 18446744071585293241: PUSH RBX *)
| 0xffffffff816263b9 => Some (1,
	Move (V_TEMP 0x4f900) (Var R_RBX) $;
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Var (V_TEMP 0x4f900)) LittleE 8)
)

(* 0xffffffff816263ba: CMP R12,RCX *)
(* 18446744071585293242: CMP R12,RCX *)
| 0xffffffff816263ba => Some (3,
	Move (V_TEMP 0x7e000) (Var R_R12) $;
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

(* 0xffffffff816263bd: JBE 0xffffffff816263e4 *)
(* 18446744071585293245: JBE 0xffffffff816263e4 *)
| 0xffffffff816263bd => Some (2,
	Move (V_TEMP 0x25100) (BinOp OP_OR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x25100))) (
		Jmp (Word 0xffffffff816263e4 64)
	) (* else *) (
		Nop
	)
)

(* 0xffffffff816263bf: MOV RDX,RCX *)
(* 18446744071585293247: MOV RDX,RCX *)
| 0xffffffff816263bf => Some (3,
	Move R_RDX (Var R_RCX)
)

(* 0xffffffff816263c2: MOV RBX,RCX *)
(* 18446744071585293250: MOV RBX,RCX *)
| 0xffffffff816263c2 => Some (3,
	Move R_RBX (Var R_RCX)
)

(* 0xffffffff816263c5: MOV EBP,R8D *)
(* 18446744071585293253: MOV EBP,R8D *)
| 0xffffffff816263c5 => Some (3,
	Move R_RBP (Concat (Extract 63 32 (Var R_RBP)) (Extract 31 0 (Var R_R8))) $;
	Move R_RBP (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RBP)))
)

(* 0xffffffff816263c8: CALL 0xffffffff81ed6bd0 *)
(* 18446744071585293256: CALL 0xffffffff81ed6bd0 *)
| 0xffffffff816263c8 => Some (5,
	Move R_RSP (BinOp OP_MINUS (Var R_RSP) (Word 0x8 64)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RSP) (Word 0xffffffff816263cd 64) LittleE 8) $;
	Jmp (Word 0xffffffff81ed6bd0 64)
)

(* 0xffffffff816263cd: MOV RDX,R12 *)
(* 18446744071585293261: MOV RDX,R12 *)
| 0xffffffff816263cd => Some (3,
	Move R_RDX (Var R_R12)
)

(* 0xffffffff816263d0: MOV ESI,EBP *)
(* 18446744071585293264: MOV ESI,EBP *)
| 0xffffffff816263d0 => Some (2,
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Extract 31 0 (Var R_RBP))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0xffffffff816263d2: MOV RDI,RAX *)
(* 18446744071585293266: MOV RDI,RAX *)
| 0xffffffff816263d2 => Some (3,
	Move R_RDI (Var R_RAX)
)

(* 0xffffffff816263d5: SUB RDX,RBX *)
(* 18446744071585293269: SUB RDX,RBX *)
| 0xffffffff816263d5 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (Var R_RDX) (Var R_RBX)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDX) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RBX)) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_RDX) (Var R_RBX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RBX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDX (BinOp OP_MINUS (Var R_RDX) (Var R_RBX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816263d8: ADD RDI,RBX *)
(* 18446744071585293272: ADD RDI,RBX *)
| 0xffffffff816263d8 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Var R_RDI) (Var R_RBX)) (Var R_RDI)))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_RDI) (Var R_RBX)) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RDI) (Word 63 64)) (Word 1 64)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_RBX) (Word 63 64)) (Word 1 64))) (Word 1 64))))) $;
	Move R_RDI (BinOp OP_PLUS (Var R_RDI) (Var R_RBX)) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RDI) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RDI) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RDI) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0xffffffff816263db: POP RBX *)
(* 18446744071585293275: POP RBX *)
| 0xffffffff816263db => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff816263dc: POP RBP *)
(* 18446744071585293276: POP RBP *)
| 0xffffffff816263dc => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0xffffffff816263dd: POP R12 *)
(* 18446744071585293277: POP R12 *)
| 0xffffffff816263dd => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff816263df: JMP 0xffffffff81ed6e90 *)
(* 18446744071585293279: JMP 0xffffffff81ed6e90 *)
| 0xffffffff816263df => Some (5,
	Jmp (Word 0xffffffff81ed6e90 64)
)

(* 0xffffffff816263e4: POP RBX *)
(* 18446744071585293284: POP RBX *)
| 0xffffffff816263e4 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBX (Var (V_TEMP 0xafc00))
)

(* 0xffffffff816263e5: MOV RDX,R12 *)
(* 18446744071585293285: MOV RDX,R12 *)
| 0xffffffff816263e5 => Some (3,
	Move R_RDX (Var R_R12)
)

(* 0xffffffff816263e8: POP RBP *)
(* 18446744071585293288: POP RBP *)
| 0xffffffff816263e8 => Some (1,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_RBP (Var (V_TEMP 0xafc00))
)

(* 0xffffffff816263e9: POP R12 *)
(* 18446744071585293289: POP R12 *)
| 0xffffffff816263e9 => Some (2,
	Move (V_TEMP 0xafc00) (Word 0x0 64) $;
	Move (V_TEMP 0xafc00) (Load (Var V_MEM64) (Var R_RSP) LittleE 8) $;
	Move R_RSP (BinOp OP_PLUS (Var R_RSP) (Word 0x8 64)) $;
	Move R_R12 (Var (V_TEMP 0xafc00))
)

(* 0xffffffff816263eb: JMP 0xffffffff81ed6bd0 *)
(* 18446744071585293291: JMP 0xffffffff81ed6bd0 *)
| 0xffffffff816263eb => Some (5,
	Jmp (Word 0xffffffff81ed6bd0 64)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog x64typctx lk_memcpy_and_pad_amd64.
Proof. Picinae_typecheck. Qed.
