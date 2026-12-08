(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: __sigismember
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition __sigismember_amd64 : program := fun _ a => match a with

(* 0x00298ea0: ENDBR64 *)
(*    2723488: ENDBR64 *)
| 0x298ea0 => Some (4,
	Nop
)

(* 0x00298ea4: LEA ECX,[RSI + -0x1] *)
(*    2723492: LEA ECX,[RSI + -0x1] *)
| 0x298ea4 => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RSI) (Word 0xffffffffffffffff 64)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Extract 31 0 (Var (V_TEMP 0x8f00)))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x00298ea7: MOV EAX,0x1 *)
(*    2723495: MOV EAX,0x1 *)
| 0x298ea7 => Some (5,
	Move R_RAX (Word 0x1 64)
)

(* 0x00298eac: ADD ESI,0x3e *)
(*    2723500: ADD ESI,0x3e *)
| 0x298eac => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_LT (BinOp OP_PLUS (Extract 31 0 (Var R_RSI)) (Word 0x3e 32)) (Extract 31 0 (Var R_RSI))))) $;
	Move R_OF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Extract 31 0 (Var R_RSI)) (Word 0x3e 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RSI)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Extract 31 0 (Var R_RSI)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x3e 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (BinOp OP_PLUS (Extract 31 0 (Var R_RSI)) (Word 0x3e 32))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RSI)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RSI)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x00298eaf: SHL RAX,CL *)
(*    2723503: SHL RAX,CL *)
| 0x298eaf => Some (3,
	Move (V_TEMP 0xd9f00) (BinOp OP_AND (Extract 7 0 (Var R_RCX)) (Word 0x3f 8)) $;
	Move (V_TEMP 0xda000) (Var R_RAX) $;
	Move R_RAX (BinOp OP_LSHIFT (Var R_RAX) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0xd9f00)))) $;
	Move (V_TEMP 0x5cb00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd9f00)) (Word 0x0 8))) $;
	Move (V_TEMP 0x5cc00) (BinOp OP_MINUS (Var (V_TEMP 0xd9f00)) (Word 0x1 8)) $;
	Move (V_TEMP 0x5cd00) (BinOp OP_LSHIFT (Var (V_TEMP 0xda000)) (Cast CAST_UNSIGNED 64 (Var (V_TEMP 0x5cc00)))) $;
	Move (V_TEMP 0x5cf00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0x5cd00)) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d000) (BinOp OP_XOR (Var (V_TEMP 0x5cb00)) (Word 1 8)) $;
	Move (V_TEMP 0x5d100) (BinOp OP_AND (Var (V_TEMP 0x5d000)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5d200) (BinOp OP_AND (Var (V_TEMP 0x5cb00)) (Var (V_TEMP 0x5cf00))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5d100)) (Var (V_TEMP 0x5d200)))) $;
	Move (V_TEMP 0x5d500) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd9f00)) (Word 0x1 8))) $;
	Move (V_TEMP 0x5d600) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x5d800) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_CF)) (Var (V_TEMP 0x5d600))) $;
	Move (V_TEMP 0x5d900) (BinOp OP_XOR (Var (V_TEMP 0x5d500)) (Word 1 8)) $;
	Move (V_TEMP 0x5da00) (BinOp OP_AND (Var (V_TEMP 0x5d900)) (Cast CAST_UNSIGNED 8 (Var R_OF))) $;
	Move (V_TEMP 0x5db00) (BinOp OP_AND (Var (V_TEMP 0x5d500)) (Var (V_TEMP 0x5d800))) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5da00)) (Var (V_TEMP 0x5db00)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd9f00)) (Word 0x0 8))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x00298eb2: TEST ECX,ECX *)
(*    2723506: TEST ECX,ECX *)
| 0x298eb2 => Some (2,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0xe5b00) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xe5b00)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var (V_TEMP 0xe5b00)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x00298eb4: CMOVNS ESI,ECX *)
(*    2723508: CMOVNS ESI,ECX *)
| 0x298eb4 => Some (3,
	Move (V_TEMP 0x25600) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_SF)) (Word 1 8)) $;
	Move (V_TEMP 0x7b600) (Extract 31 0 (Var R_RCX)) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI))) $;
	Move (V_TEMP 0x7b700) (BinOp OP_XOR (Var (V_TEMP 0x25600)) (Word 1 8)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x7b700))) (
		Jmp (Word 0x298eb7 64)
	) (* else *) (
		Nop
	) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (Var (V_TEMP 0x7b600)))
)

(* 0x00298eb7: SAR ESI,0x6 *)
(*    2723511: SAR ESI,0x6 *)
| 0x298eb7 => Some (3,
	Move (V_TEMP 0xd5d00) (BinOp OP_AND (Word 0x6 32) (Word 0x1f 32)) $;
	Move (V_TEMP 0xd5e00) (Extract 31 0 (Var R_RSI)) $;
	Move R_RSI (Concat (Extract 63 32 (Var R_RSI)) (BinOp OP_ARSHIFT (Extract 31 0 (Var R_RSI)) (Var (V_TEMP 0xd5d00)))) $;
	Move R_RSI (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RSI))) $;
	Move (V_TEMP 0x5de00) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd5d00)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5df00) (BinOp OP_MINUS (Var (V_TEMP 0xd5d00)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5e000) (BinOp OP_ARSHIFT (Var (V_TEMP 0xd5e00)) (Var (V_TEMP 0x5df00))) $;
	Move (V_TEMP 0x5e100) (BinOp OP_AND (Var (V_TEMP 0x5e000)) (Word 0x1 32)) $;
	Move (V_TEMP 0x5e300) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0x5e100)) (Word 0x0 32))) $;
	Move (V_TEMP 0x5e400) (BinOp OP_XOR (Var (V_TEMP 0x5de00)) (Word 1 8)) $;
	Move (V_TEMP 0x5e500) (BinOp OP_AND (Var (V_TEMP 0x5e400)) (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0x5e600) (BinOp OP_AND (Var (V_TEMP 0x5de00)) (Var (V_TEMP 0x5e300))) $;
	Move R_CF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x5e500)) (Var (V_TEMP 0x5e600)))) $;
	Move (V_TEMP 0x5e900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0xd5d00)) (Word 0x1 32))) $;
	Move (V_TEMP 0x5ea00) (BinOp OP_XOR (Var (V_TEMP 0x5e900)) (Word 1 8)) $;
	Move R_OF (Cast CAST_LOW 1 (BinOp OP_AND (Var (V_TEMP 0x5ea00)) (Cast CAST_UNSIGNED 8 (Var R_OF)))) $;
	Move (V_TEMP 0x58800) (Cast CAST_UNSIGNED 8 (BinOp OP_NEQ (Var (V_TEMP 0xd5d00)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58a00) (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RSI)) (Word 0x0 32))) $;
	Move (V_TEMP 0x58b00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x58c00) (BinOp OP_AND (Var (V_TEMP 0x58b00)) (Cast CAST_UNSIGNED 8 (Var R_SF))) $;
	Move (V_TEMP 0x58d00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x58a00))) $;
	Move R_SF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x58c00)) (Var (V_TEMP 0x58d00)))) $;
	Move (V_TEMP 0x59000) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RSI)) (Word 0x0 32))) $;
	Move (V_TEMP 0x59100) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59200) (BinOp OP_AND (Var (V_TEMP 0x59100)) (Cast CAST_UNSIGNED 8 (Var R_ZF))) $;
	Move (V_TEMP 0x59300) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59000))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59200)) (Var (V_TEMP 0x59300)))) $;
	Move (V_TEMP 0x59500) (BinOp OP_AND (Extract 31 0 (Var R_RSI)) (Word 0xff 32)) $;
	Move (V_TEMP 0x59600) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x59500)))) $;
	Move (V_TEMP 0x59700) (BinOp OP_AND (Var (V_TEMP 0x59600)) (Word 0x1 8)) $;
	Move (V_TEMP 0x59900) (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x59700)) (Word 0x0 8))) $;
	Move (V_TEMP 0x59a00) (BinOp OP_XOR (Var (V_TEMP 0x58800)) (Word 1 8)) $;
	Move (V_TEMP 0x59b00) (BinOp OP_AND (Var (V_TEMP 0x59a00)) (Cast CAST_UNSIGNED 8 (Var R_PF))) $;
	Move (V_TEMP 0x59c00) (BinOp OP_AND (Var (V_TEMP 0x58800)) (Var (V_TEMP 0x59900))) $;
	Move R_PF (Cast CAST_LOW 1 (BinOp OP_OR (Var (V_TEMP 0x59b00)) (Var (V_TEMP 0x59c00))))
)

(* 0x00298eba: MOVSXD RSI,ESI *)
(*    2723514: MOVSXD RSI,ESI *)
| 0x298eba => Some (3,
	Move R_RSI (Cast CAST_SIGNED 64 (Extract 31 0 (Var R_RSI)))
)

(* 0x00298ebd: AND RAX,qword ptr [RDI + RSI*0x8] *)
(*    2723517: AND RAX,qword ptr [RDI + RSI*0x8] *)
| 0x298ebd => Some (4,
	Move (V_TEMP 0x9300) (BinOp OP_TIMES (Var R_RSI) (Word 0x8 64)) $;
	Move (V_TEMP 0x9500) (BinOp OP_PLUS (Var R_RDI) (Var (V_TEMP 0x9300))) $;
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move (V_TEMP 0x23e00) (Load (Var V_MEM64) (Var (V_TEMP 0x9500)) LittleE 8) $;
	Move R_RAX (BinOp OP_AND (Var R_RAX) (Var (V_TEMP 0x23e00))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Var R_RAX) (Word 0x0 64)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var R_RAX) (Word 0x0 64)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Var R_RAX) (Word 0xff 64)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x00298ec1: SETNZ AL *)
(*    2723521: SETNZ AL *)
| 0x298ec1 => Some (3,
	Move (V_TEMP 0x24f00) (BinOp OP_XOR (Cast CAST_UNSIGNED 8 (Var R_ZF)) (Word 1 8)) $;
	Move R_RAX (Concat (Extract 63 8 (Var R_RAX)) (Var (V_TEMP 0x24f00)))
)

(* 0x00298ec4: MOVZX EAX,AL *)
(*    2723524: MOVZX EAX,AL *)
| 0x298ec4 => Some (3,
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Cast CAST_UNSIGNED 32 (Extract 7 0 (Var R_RAX)))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x00298ec7: RET *)
(*    2723527: RET *)
| 0x298ec7 => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx __sigismember_amd64.
Proof. Picinae_typecheck. Qed.
