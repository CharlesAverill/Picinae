(* Automatically generated with pcode2coq
arch: armv7
file: ld-musl-armhf.so.1
SHA256: 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
function: memset
*)

Require Import Picinae_armv7.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition memset_armv7 : program := fun _ a => match a with

(* 0x0005b4c6: cmp r2,#0x0 *)
(*     373958: cmp r2,#0x0 *)
| 0x5b4c6 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x0 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x0 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x0 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6d00) (BinOp OP_MINUS (Var R_R2) (Word 0x0 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005b4c8: beq 0x0005b57c *)
(*     373960: beq 0x0005b57c *)
| 0x5b4c8 => Some (2,
	Move (V_TEMP 0x93a00) (BinOp OP_NEQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93a00))) (
		Jmp (Word 0x5b57c 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005b4ca: uxtb r1,r1 *)
(*     373962: uxtb r1,r1 *)
| 0x5b4ca => Some (2,
	Move (V_TEMP 0xe5d80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R1) (Word 0 32))) $;
	Move R_R1 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xe5d80)))
)

(* 0x0005b4cc: add.w r12,r0,r2 *)
(*     373964: add.w r12,r0,r2 *)
| 0x5b4cc => Some (4,
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xa3c00) (Var R_R2) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R0) (Var (V_TEMP 0xa3c00))) (Var R_R0))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R0) (Var (V_TEMP 0xa3c00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R0) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R0) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xa3c00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R12 (BinOp OP_PLUS (Var R_R0) (Var (V_TEMP 0xa3c00))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R12) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R12) (Word 0x0 32)))
)

(* 0x0005b4d0: cmp r2,#0x2 *)
(*     373968: cmp r2,#0x2 *)
| 0x5b4d0 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x2 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x2 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x2 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x2 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6d00) (BinOp OP_MINUS (Var R_R2) (Word 0x2 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005b4d2: strb r1,[r0,#0x0] *)
(*     373970: strb r1,[r0,#0x0] *)
| 0x5b4d2 => Some (2,
	Move (V_TEMP 0xa2880) (BinOp OP_PLUS (Var R_R0) (Word 0x0 32)) $;
	Move (V_TEMP 0xd2200) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R1) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa2880)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2200))) LittleE 1)
)

(* 0x0005b4d4: strb.w r1,[r12,#-0x1] *)
(*     373972: strb.w r1,[r12,#-0x1] *)
| 0x5b4d4 => Some (4,
	Move (V_TEMP 0xa1d80) (BinOp OP_MINUS (Var R_R12) (Word 0x1 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R1) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1d80)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005b4d8: bls 0x0005b57c *)
(*     373976: bls 0x0005b57c *)
| 0x5b4d8 => Some (2,
	Move (V_TEMP 0x94300) (UnOp OP_NOT (Var R_CF)) $;
	Move (V_TEMP 0x94400) (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Var (V_TEMP 0x94300)) (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x94400))) (
		Jmp (Word 0x5b57c 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005b4da: mov.w r3,#0x0 *)
(*     373978: mov.w r3,#0x0 *)
| 0x5b4da => Some (4,
	Move (V_TEMP 0x97780) (Word 0x0 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_R3 (Var (V_TEMP 0x97780)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005b4de: bfi r3,r1,#0x0,#0x8 *)
(*     373982: bfi r3,r1,#0x0,#0x8 *)
| 0x5b4de => Some (4,
	Move (V_TEMP 0x97f00) (Word 0x8 32) $;
	Move (V_TEMP 0x97d80) (Word 0x0 32) $;
	Move (V_TEMP 0xa5080) (BinOp OP_LSHIFT (Word 0x1 32) (Var (V_TEMP 0x97f00))) $;
	Move (V_TEMP 0xa5180) (BinOp OP_MINUS (Var (V_TEMP 0xa5080)) (Word 0x1 32)) $;
	Move (V_TEMP 0xa5200) (BinOp OP_LSHIFT (Var (V_TEMP 0xa5180)) (Var (V_TEMP 0x97d80))) $;
	Move (V_TEMP 0xa5300) (UnOp OP_NOT (Var (V_TEMP 0xa5200))) $;
	Move (V_TEMP 0xa5380) (BinOp OP_AND (Var R_R1) (Var (V_TEMP 0xa5180))) $;
	Move (V_TEMP 0xa5480) (BinOp OP_LSHIFT (Var (V_TEMP 0xa5380)) (Var (V_TEMP 0x97d80))) $;
	Move (V_TEMP 0xa5500) (BinOp OP_AND (Var R_R3) (Var (V_TEMP 0xa5300))) $;
	Move R_R3 (BinOp OP_OR (Var (V_TEMP 0xa5500)) (Var (V_TEMP 0xa5480)))
)

(* 0x0005b4e2: bfi r3,r1,#0x8,#0x8 *)
(*     373986: bfi r3,r1,#0x8,#0x8 *)
| 0x5b4e2 => Some (4,
	Move (V_TEMP 0x97f00) (Word 0x8 32) $;
	Move (V_TEMP 0x97d80) (Word 0x8 32) $;
	Move (V_TEMP 0xa5080) (BinOp OP_LSHIFT (Word 0x1 32) (Var (V_TEMP 0x97f00))) $;
	Move (V_TEMP 0xa5180) (BinOp OP_MINUS (Var (V_TEMP 0xa5080)) (Word 0x1 32)) $;
	Move (V_TEMP 0xa5200) (BinOp OP_LSHIFT (Var (V_TEMP 0xa5180)) (Var (V_TEMP 0x97d80))) $;
	Move (V_TEMP 0xa5300) (UnOp OP_NOT (Var (V_TEMP 0xa5200))) $;
	Move (V_TEMP 0xa5380) (BinOp OP_AND (Var R_R1) (Var (V_TEMP 0xa5180))) $;
	Move (V_TEMP 0xa5480) (BinOp OP_LSHIFT (Var (V_TEMP 0xa5380)) (Var (V_TEMP 0x97d80))) $;
	Move (V_TEMP 0xa5500) (BinOp OP_AND (Var R_R3) (Var (V_TEMP 0xa5300))) $;
	Move R_R3 (BinOp OP_OR (Var (V_TEMP 0xa5500)) (Var (V_TEMP 0xa5480)))
)

(* 0x0005b4e6: cmp r2,#0x6 *)
(*     373990: cmp r2,#0x6 *)
| 0x5b4e6 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x6 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x6 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x6 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x6 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6d00) (BinOp OP_MINUS (Var R_R2) (Word 0x6 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005b4e8: strh.w r3,[r0,#0x1] *)
(*     373992: strh.w r3,[r0,#0x1] *)
| 0x5b4e8 => Some (4,
	Move (V_TEMP 0xa1a80) (BinOp OP_PLUS (Var R_R0) (Word 0x1 32)) $;
	Move (V_TEMP 0xd3100) (Cast CAST_LOW 16 (BinOp OP_RSHIFT (Var R_R3) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1a80)) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0xd3100))) LittleE 2)
)

(* 0x0005b4ec: strh r3,[r12,#-0x3] *)
(*     373996: strh r3,[r12,#-0x3] *)
| 0x5b4ec => Some (4,
	Move (V_TEMP 0xa1d80) (BinOp OP_MINUS (Var R_R12) (Word 0x3 32)) $;
	Move (V_TEMP 0xd3200) (Cast CAST_LOW 16 (BinOp OP_RSHIFT (Var R_R3) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1d80)) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0xd3200))) LittleE 2)
)

(* 0x0005b4f0: bls 0x0005b57c *)
(*     374000: bls 0x0005b57c *)
| 0x5b4f0 => Some (2,
	Move (V_TEMP 0x94300) (UnOp OP_NOT (Var R_CF)) $;
	Move (V_TEMP 0x94400) (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Var (V_TEMP 0x94300)) (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x94400))) (
		Jmp (Word 0x5b57c 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005b4f2: cmp r2,#0x8 *)
(*     374002: cmp r2,#0x8 *)
| 0x5b4f2 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x8 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x8 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x8 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x8 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6d00) (BinOp OP_MINUS (Var R_R2) (Word 0x8 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005b4f4: strb r1,[r0,#0x3] *)
(*     374004: strb r1,[r0,#0x3] *)
| 0x5b4f4 => Some (2,
	Move (V_TEMP 0xa2880) (BinOp OP_PLUS (Var R_R0) (Word 0x3 32)) $;
	Move (V_TEMP 0xd2200) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R1) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa2880)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2200))) LittleE 1)
)

(* 0x0005b4f6: strb.w r1,[r12,#-0x4] *)
(*     374006: strb.w r1,[r12,#-0x4] *)
| 0x5b4f6 => Some (4,
	Move (V_TEMP 0xa1d80) (BinOp OP_MINUS (Var R_R12) (Word 0x4 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R1) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1d80)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005b4fa: bls 0x0005b57c *)
(*     374010: bls 0x0005b57c *)
| 0x5b4fa => Some (2,
	Move (V_TEMP 0x94300) (UnOp OP_NOT (Var R_CF)) $;
	Move (V_TEMP 0x94400) (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Var (V_TEMP 0x94300)) (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x94400))) (
		Jmp (Word 0x5b57c 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005b4fc: push {lr} *)
(*     374012: push {lr} *)
| 0x5b4fc => Some (2,
	Move R_MULT_ADDR (Var R_SP) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_LR)) LittleE 4) $;
	Move R_SP (Var R_MULT_ADDR)
)

(* 0x0005b4fe: rsb.w lr,r0,#0x0 *)
(*     374014: rsb.w lr,r0,#0x0 *)
| 0x5b4fe => Some (4,
	Move (V_TEMP 0x97780) (Word 0x0 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var R_R0) (Var (V_TEMP 0x97780)))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R0)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R0)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R0) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_LR (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R0)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_LR) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_LR) (Word 0x0 32)))
)

(* 0x0005b502: and lr,lr,#0x3 *)
(*     374018: and lr,lr,#0x3 *)
| 0x5b502 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x3 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_LR (BinOp OP_AND (Var R_LR) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_LR) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_LR) (Word 0x0 32)))
)

(* 0x0005b506: add.w r1,r1,r1, lsl #0x8 *)
(*     374022: add.w r1,r1,r1, lsl #0x8 *)
| 0x5b506 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x8 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R1) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R1) (Word 0x8 32)) $;
	Move (V_TEMP 0xa3c00) (Var (V_TEMP 0x98280)) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R1) (Var (V_TEMP 0xa3c00))) (Var R_R1))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R1) (Var (V_TEMP 0xa3c00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R1) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R1) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xa3c00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Var (V_TEMP 0xa3c00))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R1) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R1) (Word 0x0 32)))
)

(* 0x0005b50a: sub.w r2,r2,lr *)
(*     374026: sub.w r2,r2,lr *)
| 0x5b50a => Some (4,
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xd4680) (Var R_LR) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var (V_TEMP 0xd4680)) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0xd4680))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0xd4680))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xd4680)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0xd4680))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32)))
)

(* 0x0005b50e: add.w r3,r1,r1, lsl #0x10 *)
(*     374030: add.w r3,r1,r1, lsl #0x10 *)
| 0x5b50e => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x10 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R1) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R1) (Word 0x10 32)) $;
	Move (V_TEMP 0xa3c00) (Var (V_TEMP 0x98280)) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R1) (Var (V_TEMP 0xa3c00))) (Var R_R1))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R1) (Var (V_TEMP 0xa3c00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R1) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R1) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xa3c00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R3 (BinOp OP_PLUS (Var R_R1) (Var (V_TEMP 0xa3c00))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005b512: bic r12,r2,#0x3 *)
(*     374034: bic r12,r2,#0x3 *)
| 0x5b512 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x3 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xa5700) (UnOp OP_NOT (Var (V_TEMP 0x97780))) $;
	Move R_R12 (BinOp OP_AND (Var R_R2) (Var (V_TEMP 0xa5700))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R12) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R12) (Word 0x0 32)))
)

(* 0x0005b516: add.w r1,r0,lr *)
(*     374038: add.w r1,r0,lr *)
| 0x5b516 => Some (4,
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xa3c00) (Var R_LR) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R0) (Var (V_TEMP 0xa3c00))) (Var R_R0))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R0) (Var (V_TEMP 0xa3c00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R0) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R0) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xa3c00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R0) (Var (V_TEMP 0xa3c00))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R1) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R1) (Word 0x0 32)))
)

(* 0x0005b51a: add.w r2,r1,r12 *)
(*     374042: add.w r2,r1,r12 *)
| 0x5b51a => Some (4,
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xa3c00) (Var R_R12) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R1) (Var (V_TEMP 0xa3c00))) (Var R_R1))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R1) (Var (V_TEMP 0xa3c00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R1) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R1) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xa3c00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_PLUS (Var R_R1) (Var (V_TEMP 0xa3c00))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32)))
)

(* 0x0005b51e: cmp.w r12,#0x8 *)
(*     374046: cmp.w r12,#0x8 *)
| 0x5b51e => Some (4,
	Move (V_TEMP 0x97780) (Word 0x8 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var (V_TEMP 0x97780)) (Var R_R12))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R12) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R12) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R12) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6e00) (BinOp OP_MINUS (Var R_R12) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6e00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6e00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005b522: str.w r3,[r0,lr] *)
(*     374050: str.w r3,[r0,lr] *)
| 0x5b522 => Some (4,
	Move (V_TEMP 0xd2700) (BinOp OP_PLUS (Var R_R0) (Var R_LR)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2700)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005b526: str.w r3,[r2,#-0x4] *)
(*     374054: str.w r3,[r2,#-0x4] *)
| 0x5b526 => Some (4,
	Move (V_TEMP 0xa1d80) (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1d80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005b52a: bls 0x0005b57a *)
(*     374058: bls 0x0005b57a *)
| 0x5b52a => Some (2,
	Move (V_TEMP 0x94300) (UnOp OP_NOT (Var R_CF)) $;
	Move (V_TEMP 0x94400) (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Var (V_TEMP 0x94300)) (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x94400))) (
		Jmp (Word 0x5b57a 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005b52c: cmp.w r12,#0x18 *)
(*     374060: cmp.w r12,#0x18 *)
| 0x5b52c => Some (4,
	Move (V_TEMP 0x97780) (Word 0x18 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var (V_TEMP 0x97780)) (Var R_R12))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R12) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R12) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R12) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6e00) (BinOp OP_MINUS (Var R_R12) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6e00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6e00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005b530: strd r3,r3,[r1,#0x4] *)
(*     374064: strd r3,r3,[r1,#0x4] *)
| 0x5b530 => Some (4,
	Move (V_TEMP 0xa2480) (BinOp OP_PLUS (Var R_R1) (Word 0x4 32)) $;
	Move (V_TEMP 0xd2f80) (Var (V_TEMP 0xa2480)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move (V_TEMP 0xd2f80) (BinOp OP_PLUS (Var (V_TEMP 0xd2f80)) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005b534: strd r3,r3,[r2,#-0xc] *)
(*     374068: strd r3,r3,[r2,#-0xc] *)
| 0x5b534 => Some (4,
	Move (V_TEMP 0xa2280) (BinOp OP_MINUS (Var R_R2) (Word 0xc 32)) $;
	Move (V_TEMP 0xd2f80) (Var (V_TEMP 0xa2280)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move (V_TEMP 0xd2f80) (BinOp OP_PLUS (Var (V_TEMP 0xd2f80)) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005b538: bls 0x0005b57a *)
(*     374072: bls 0x0005b57a *)
| 0x5b538 => Some (2,
	Move (V_TEMP 0x94300) (UnOp OP_NOT (Var R_CF)) $;
	Move (V_TEMP 0x94400) (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Var (V_TEMP 0x94300)) (Var R_ZF))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x94400))) (
		Jmp (Word 0x5b57a 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005b53a: and lr,r1,#0x4 *)
(*     374074: and lr,r1,#0x4 *)
| 0x5b53a => Some (4,
	Move (V_TEMP 0x97780) (Word 0x4 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_LR (BinOp OP_AND (Var R_R1) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_LR) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_LR) (Word 0x0 32)))
)

(* 0x0005b53e: add.w lr,lr,#0x18 *)
(*     374078: add.w lr,lr,#0x18 *)
| 0x5b53e => Some (4,
	Move (V_TEMP 0x97780) (Word 0x18 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_LR) (Var (V_TEMP 0x97780))) (Var R_LR))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_LR) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_LR) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_LR) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_LR (BinOp OP_PLUS (Var R_LR) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_LR) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_LR) (Word 0x0 32)))
)

(* 0x0005b542: strd r3,r3,[r1,#0xc] *)
(*     374082: strd r3,r3,[r1,#0xc] *)
| 0x5b542 => Some (4,
	Move (V_TEMP 0xa2480) (BinOp OP_PLUS (Var R_R1) (Word 0xc 32)) $;
	Move (V_TEMP 0xd2f80) (Var (V_TEMP 0xa2480)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move (V_TEMP 0xd2f80) (BinOp OP_PLUS (Var (V_TEMP 0xd2f80)) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005b546: strd r3,r3,[r1,#0x14] *)
(*     374086: strd r3,r3,[r1,#0x14] *)
| 0x5b546 => Some (4,
	Move (V_TEMP 0xa2480) (BinOp OP_PLUS (Var R_R1) (Word 0x14 32)) $;
	Move (V_TEMP 0xd2f80) (Var (V_TEMP 0xa2480)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move (V_TEMP 0xd2f80) (BinOp OP_PLUS (Var (V_TEMP 0xd2f80)) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005b54a: strd r3,r3,[r2,#-0x1c] *)
(*     374090: strd r3,r3,[r2,#-0x1c] *)
| 0x5b54a => Some (4,
	Move (V_TEMP 0xa2280) (BinOp OP_MINUS (Var R_R2) (Word 0x1c 32)) $;
	Move (V_TEMP 0xd2f80) (Var (V_TEMP 0xa2280)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move (V_TEMP 0xd2f80) (BinOp OP_PLUS (Var (V_TEMP 0xd2f80)) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005b54e: strd r3,r3,[r2,#-0x14] *)
(*     374094: strd r3,r3,[r2,#-0x14] *)
| 0x5b54e => Some (4,
	Move (V_TEMP 0xa2280) (BinOp OP_MINUS (Var R_R2) (Word 0x14 32)) $;
	Move (V_TEMP 0xd2f80) (Var (V_TEMP 0xa2280)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move (V_TEMP 0xd2f80) (BinOp OP_PLUS (Var (V_TEMP 0xd2f80)) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005b552: add.w r2,r1,lr *)
(*     374098: add.w r2,r1,lr *)
| 0x5b552 => Some (4,
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xa3c00) (Var R_LR) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R1) (Var (V_TEMP 0xa3c00))) (Var R_R1))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R1) (Var (V_TEMP 0xa3c00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R1) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R1) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xa3c00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_PLUS (Var R_R1) (Var (V_TEMP 0xa3c00))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32)))
)

(* 0x0005b556: sub.w r1,r12,lr *)
(*     374102: sub.w r1,r12,lr *)
| 0x5b556 => Some (4,
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xd4680) (Var R_LR) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var (V_TEMP 0xd4680)) (Var R_R12))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R12) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R12) (Var (V_TEMP 0xd4680))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R12) (Var (V_TEMP 0xd4680))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xd4680)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R1 (BinOp OP_MINUS (Var R_R12) (Var (V_TEMP 0xd4680))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R1) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R1) (Word 0x0 32)))
)

(* 0x0005b55a: bic r1,r1,#0x1f *)
(*     374106: bic r1,r1,#0x1f *)
| 0x5b55a => Some (4,
	Move (V_TEMP 0x97780) (Word 0x1f 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xa5700) (UnOp OP_NOT (Var (V_TEMP 0x97780))) $;
	Move R_R1 (BinOp OP_AND (Var R_R1) (Var (V_TEMP 0xa5700))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R1) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R1) (Word 0x0 32)))
)

(* 0x0005b55e: adds r2,#0x20 *)
(*     374110: adds r2,#0x20 *)
| 0x5b55e => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R2) (Word 0x20 32)) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_PLUS (Var R_R2) (Word 0x20 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005b560: add r1,r2 *)
(*     374112: add r1,r2 *)
| 0x5b560 => Some (2,
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Var R_R2))
)

(* 0x0005b562: b 0x0005b576 *)
(*     374114: b 0x0005b576 *)
| 0x5b562 => Some (2,
	Jmp (Word 0x5b576 32)
)

(* 0x0005b564: strd r3,r3,[r2,#-0x20] *)
(*     374116: strd r3,r3,[r2,#-0x20] *)
| 0x5b564 => Some (4,
	Move (V_TEMP 0xa2280) (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) $;
	Move (V_TEMP 0xd2f80) (Var (V_TEMP 0xa2280)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move (V_TEMP 0xd2f80) (BinOp OP_PLUS (Var (V_TEMP 0xd2f80)) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005b568: strd r3,r3,[r2,#-0x18] *)
(*     374120: strd r3,r3,[r2,#-0x18] *)
| 0x5b568 => Some (4,
	Move (V_TEMP 0xa2280) (BinOp OP_MINUS (Var R_R2) (Word 0x18 32)) $;
	Move (V_TEMP 0xd2f80) (Var (V_TEMP 0xa2280)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move (V_TEMP 0xd2f80) (BinOp OP_PLUS (Var (V_TEMP 0xd2f80)) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005b56c: strd r3,r3,[r2,#-0x10] *)
(*     374124: strd r3,r3,[r2,#-0x10] *)
| 0x5b56c => Some (4,
	Move (V_TEMP 0xa2280) (BinOp OP_MINUS (Var R_R2) (Word 0x10 32)) $;
	Move (V_TEMP 0xd2f80) (Var (V_TEMP 0xa2280)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move (V_TEMP 0xd2f80) (BinOp OP_PLUS (Var (V_TEMP 0xd2f80)) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005b570: strd r3,r3,[r2,#-0x8] *)
(*     374128: strd r3,r3,[r2,#-0x8] *)
| 0x5b570 => Some (4,
	Move (V_TEMP 0xa2280) (BinOp OP_MINUS (Var R_R2) (Word 0x8 32)) $;
	Move (V_TEMP 0xd2f80) (Var (V_TEMP 0xa2280)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move (V_TEMP 0xd2f80) (BinOp OP_PLUS (Var (V_TEMP 0xd2f80)) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xd2f80)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005b574: adds r2,#0x20 *)
(*     374132: adds r2,#0x20 *)
| 0x5b574 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R2) (Word 0x20 32)) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_PLUS (Var R_R2) (Word 0x20 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005b576: cmp r2,r1 *)
(*     374134: cmp r2,r1 *)
| 0x5b576 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var R_R1) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var R_R1)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var R_R1)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R1) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa7000) (BinOp OP_MINUS (Var R_R2) (Var R_R1)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa7000)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa7000)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005b578: bne 0x0005b564 *)
(*     374136: bne 0x0005b564 *)
| 0x5b578 => Some (2,
	Move (V_TEMP 0x93b00) (BinOp OP_EQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93b00))) (
		Jmp (Word 0x5b564 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005b57a: pop {pc} *)
(*     374138: pop {pc} *)
| 0x5b57a => Some (2,
	Move R_MULT_ADDR (Var R_SP) $;
	Move R_PC (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_SP (Var R_MULT_ADDR) $;
	Move (V_TEMP 0x0) (BinOp OP_AND (Var R_PC) (Word 0x1 32)) $;
	Move R_T (Cast CAST_LOW 1 (BinOp OP_NEQ (Var (V_TEMP 0x0)) (Word 0x0 32))) $;
	Move R_T (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_T))) $;
	Nop (* Unmodeled Op: CALLOTHER *) $;
	Move R_PC (BinOp OP_AND (Var R_PC) (Word 0xfffffffe 32)) $;
	Jmp (Var R_PC)
)

(* 0x0005b57c: bx lr *)
(*     374140: bx lr *)
| 0x5b57c => Some (2,
	Move (V_TEMP 0x0) (BinOp OP_AND (Var R_LR) (Word 0x1 32)) $;
	Move R_T (Cast CAST_LOW 1 (BinOp OP_NEQ (Var (V_TEMP 0x0)) (Word 0x0 32))) $;
	Move R_T (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_T))) $;
	Nop (* Unmodeled Op: CALLOTHER *) $;
	Move R_PC (BinOp OP_AND (Var R_LR) (Word 0xfffffffe 32)) $;
	Jmp (Var R_PC)
)

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm7typctx memset_armv7.
Proof. Picinae_typecheck. Qed.
