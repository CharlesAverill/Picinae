(* Automatically generated with pcode2coq
arch: amd64
file: libc.so.6
SHA256: 4f94bc931ad2a03c82ad610dd734eed17f627197068898d04a71862d5ad45207
function: cfmakeraw
*)

Require Import Picinae_amd64.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition cfmakeraw_amd64 : program := fun _ a => match a with

(* 0x0022b350: ENDBR64 *)
(*    2274128: ENDBR64 *)
| 0x22b350 => Some (4,
	Nop
)

(* 0x0022b354: MOV EAX,dword ptr [RDI] *)
(*    2274132: MOV EAX,dword ptr [RDI] *)
| 0x22b354 => Some (2,
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var R_RDI) LittleE 4) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x23d00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0022b356: MOV EDX,dword ptr [RDI + 0x4] *)
(*    2274134: MOV EDX,dword ptr [RDI + 0x4] *)
| 0x22b356 => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x4 64)) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 4) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (Var (V_TEMP 0x23d00))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX)))
)

(* 0x0022b359: MOV ECX,dword ptr [RDI + 0xc] *)
(*    2274137: MOV ECX,dword ptr [RDI + 0xc] *)
| 0x22b359 => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0xc 64)) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 4) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (Var (V_TEMP 0x23d00))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX)))
)

(* 0x0022b35c: AND EAX,0xfffffa14 *)
(*    2274140: AND EAX,0xfffffa14 *)
| 0x22b35c => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xfffffa14 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0022b361: AND EDX,0xfffffffe *)
(*    2274145: AND EDX,0xfffffffe *)
| 0x22b361 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RDX (Concat (Extract 63 32 (Var R_RDX)) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xfffffffe 32))) $;
	Move R_RDX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RDX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RDX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RDX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0022b364: MOVD XMM0,EAX *)
(*    2274148: MOVD XMM0,EAX *)
| 0x22b364 => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_RAX))))
)

(* 0x0022b368: MOV EAX,dword ptr [RDI + 0x8] *)
(*    2274152: MOV EAX,dword ptr [RDI + 0x8] *)
| 0x22b368 => Some (3,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x8 64)) $;
	Move (V_TEMP 0x23d00) (Load (Var V_MEM64) (Var (V_TEMP 0x8f00)) LittleE 4) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (Var (V_TEMP 0x23d00))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX)))
)

(* 0x0022b36b: AND ECX,0xffff7fb4 *)
(*    2274155: AND ECX,0xffff7fb4 *)
| 0x22b36b => Some (6,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RCX (Concat (Extract 63 32 (Var R_RCX)) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xffff7fb4 32))) $;
	Move R_RCX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RCX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RCX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RCX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0022b371: MOVD XMM3,EDX *)
(*    2274161: MOVD XMM3,EDX *)
| 0x22b371 => Some (4,
	Move R_YMM3 (Concat (Extract 255 128 (Var R_YMM3)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_RDX))))
)

(* 0x0022b375: MOVD XMM2,ECX *)
(*    2274165: MOVD XMM2,ECX *)
| 0x22b375 => Some (4,
	Move R_YMM2 (Concat (Extract 255 128 (Var R_YMM2)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_RCX))))
)

(* 0x0022b379: PUNPCKLDQ XMM0,XMM3 *)
(*    2274169: PUNPCKLDQ XMM0,XMM3 *)
| 0x22b379 => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 63 32 (Var R_YMM3)) (Extract 95 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 96 (Var R_YMM0)) (Concat (Extract 63 32 (Var R_YMM0)) (Extract 63 0 (Var R_YMM0)))) $;
	Move R_YMM0 (Concat (Extract 255 64 (Var R_YMM0)) (Concat (Extract 31 0 (Var R_YMM3)) (Extract 31 0 (Var R_YMM0))))
)

(* 0x0022b37d: AND EAX,0xfffffecf *)
(*    2274173: AND EAX,0xfffffecf *)
| 0x22b37d => Some (5,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xfffffecf 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0022b382: OR EAX,0x30 *)
(*    2274178: OR EAX,0x30 *)
| 0x22b382 => Some (3,
	Move R_CF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_OF (Cast CAST_LOW 1 (Word 0x0 8)) $;
	Move R_RAX (Concat (Extract 63 32 (Var R_RAX)) (BinOp OP_OR (Extract 31 0 (Var R_RAX)) (Word 0x30 32))) $;
	Move R_RAX (Cast CAST_UNSIGNED 64 (Extract 31 0 (Var R_RAX))) $;
	Move R_SF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_SLT (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Extract 31 0 (Var R_RAX)) (Word 0x0 32)))) $;
	Move (V_TEMP 0x58300) (BinOp OP_AND (Extract 31 0 (Var R_RAX)) (Word 0xff 32)) $;
	Move (V_TEMP 0x58400) (Cast CAST_LOW 8 (UnOp OP_POPCOUNT (Var (V_TEMP 0x58300)))) $;
	Move (V_TEMP 0x58500) (BinOp OP_AND (Var (V_TEMP 0x58400)) (Word 0x1 8)) $;
	Move R_PF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_EQ (Var (V_TEMP 0x58500)) (Word 0x0 8))))
)

(* 0x0022b385: MOVD XMM1,EAX *)
(*    2274181: MOVD XMM1,EAX *)
| 0x22b385 => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Cast CAST_UNSIGNED 128 (Extract 31 0 (Var R_RAX))))
)

(* 0x0022b389: MOV EAX,0x100 *)
(*    2274185: MOV EAX,0x100 *)
| 0x22b389 => Some (5,
	Move R_RAX (Word 0x100 64)
)

(* 0x0022b38e: PUNPCKLDQ XMM1,XMM2 *)
(*    2274190: PUNPCKLDQ XMM1,XMM2 *)
| 0x22b38e => Some (4,
	Move R_YMM1 (Concat (Extract 255 128 (Var R_YMM1)) (Concat (Extract 63 32 (Var R_YMM2)) (Extract 95 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 96 (Var R_YMM1)) (Concat (Extract 63 32 (Var R_YMM1)) (Extract 63 0 (Var R_YMM1)))) $;
	Move R_YMM1 (Concat (Extract 255 64 (Var R_YMM1)) (Concat (Extract 31 0 (Var R_YMM2)) (Extract 31 0 (Var R_YMM1))))
)

(* 0x0022b392: MOV word ptr [RDI + 0x16],AX *)
(*    2274194: MOV word ptr [RDI + 0x16],AX *)
| 0x22b392 => Some (4,
	Move (V_TEMP 0x8f00) (BinOp OP_PLUS (Var R_RDI) (Word 0x16 64)) $;
	Move (V_TEMP 0xd300) (Extract 15 0 (Var R_RAX)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var (V_TEMP 0x8f00)) (Var (V_TEMP 0xd300)) LittleE 2)
)

(* 0x0022b396: PUNPCKLQDQ XMM0,XMM1 *)
(*    2274198: PUNPCKLQDQ XMM0,XMM1 *)
| 0x22b396 => Some (4,
	Move R_YMM0 (Concat (Extract 255 128 (Var R_YMM0)) (Concat (Extract 63 0 (Var R_YMM1)) (Extract 63 0 (Var R_YMM0))))
)

(* 0x0022b39a: MOVUPS xmmword ptr [RDI],XMM0 *)
(*    2274202: MOVUPS xmmword ptr [RDI],XMM0 *)
| 0x22b39a => Some (3,
	Move (V_TEMP 0xd700) (Extract 127 0 (Var R_YMM0)) $;
	Move V_MEM64 (Store (Var V_MEM64) (Var R_RDI) (Var (V_TEMP 0xd700)) LittleE 16)
)

(* 0x0022b39d: RET *)
(*    2274205: RET *)
| 0x22b39d => Some (1,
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

Theorem welltyped: welltyped_prog x64typctx cfmakeraw_amd64.
Proof. Picinae_typecheck. Qed.
