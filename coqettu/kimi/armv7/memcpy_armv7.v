(* Automatically generated with pcode2coq
arch: armv7
file: ld-musl-armhf.so.1
SHA256: 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
function: memcpy
*)

Require Import Picinae_armv7.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition memcpy_armv7 : program := fun _ a => match a with

(* 0x0005aca6: push {r0,r4,lr} *)
(*     371878: push {r0,r4,lr} *)
| 0x5aca6 => Some (2,
	Move R_MULT_ADDR (Var R_SP) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_LR)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R4)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R0)) LittleE 4) $;
	Move R_SP (Var R_MULT_ADDR)
)

(* 0x0005aca8: sub sp,#0x1c *)
(*     371880: sub sp,#0x1c *)
| 0x5aca8 => Some (2,
	Move (V_TEMP 0x97380) (Word 0x1c 32) $;
	Move R_SP (BinOp OP_MINUS (Var R_SP) (Var (V_TEMP 0x97380)))
)

(* 0x0005acaa: cmp r2,#0x4 *)
(*     371882: cmp r2,#0x4 *)
| 0x5acaa => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x4 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6d00) (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005acac: bcc.w 0x0005af56 *)
(*     371884: bcc.w 0x0005af56 *)
| 0x5acac => Some (4,
	Move (V_TEMP 0x94d80) (BinOp OP_EQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x94d80))) (
		Jmp (Word 0x5af56 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005acb0: rsb.w r3,r1,#0x0 *)
(*     371888: rsb.w r3,r1,#0x0 *)
| 0x5acb0 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x0 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var R_R1) (Var (V_TEMP 0x97780)))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R1)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R1)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R1) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R3 (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R1)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005acb4: ands r3,r3,#0x3 *)
(*     371892: ands r3,r3,#0x3 *)
| 0x5acb4 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x3 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_R3 (BinOp OP_AND (Var R_R3) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF)))
)

(* 0x0005acb8: beq 0x0005ace2 *)
(*     371896: beq 0x0005ace2 *)
| 0x5acb8 => Some (2,
	Move (V_TEMP 0x93a00) (BinOp OP_NEQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93a00))) (
		Jmp (Word 0x5ace2 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005acba: lsls.w r12,r3,#0x1f *)
(*     371898: lsls.w r12,r3,#0x1f *)
| 0x5acba => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x1f 32) $;
	Move (V_TEMP 0xac100) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac180) (BinOp OP_LSHIFT (Var R_R3) (Var (V_TEMP 0xac100))) $;
	Move (V_TEMP 0xac280) (BinOp OP_AND (Var (V_TEMP 0xac180)) (Word 0x80000000 32)) $;
	Move (V_TEMP 0xac300) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac300)) (Var R_CF))) $;
	Move (V_TEMP 0xac400) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac480) (BinOp OP_NEQ (Var (V_TEMP 0xac280)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac400)) (Var (V_TEMP 0xac480)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xac380))) (Cast CAST_LOW 1 (Var (V_TEMP 0xac500)))))) $;
	Move R_R12 (BinOp OP_LSHIFT (Var R_R3) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R12) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R12) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF)))
)

(* 0x0005acbe: sub.w r2,r2,r3 *)
(*     371902: sub.w r2,r2,r3 *)
| 0x5acbe => Some (4,
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xd4680) (Var R_R3) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var (V_TEMP 0xd4680)) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0xd4680))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0xd4680))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xd4680)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0xd4680))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32)))
)

(* 0x0005acc2: it mi *)
(*     371906: it mi *)
| 0x5acc2 => Some (2,
	Move (V_TEMP 0x95f00) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005acc4: ldrb.mi.w r3,[r1],#0x1 *)
(*     371908: ldrb.mi.w r3,[r1],#0x1 *)
| 0x5acc4 => Some (4,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5acc8 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x1 32)) $;
	Move (V_TEMP 0xa9080) (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 1) $;
	Move R_R3 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xa9080)))
)

(* 0x0005acc8: itt cs *)
(*     371912: itt cs *)
| 0x5acc8 => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005acca: ldrb.cs.w r4,[r1],#0x1 *)
(*     371914: ldrb.cs.w r4,[r1],#0x1 *)
| 0x5acca => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5acce 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x1 32)) $;
	Move (V_TEMP 0xa9080) (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 1) $;
	Move R_R4 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xa9080)))
)

(* 0x0005acce: ldrb.cs.w r12,[r1],#0x1 *)
(*     371918: ldrb.cs.w r12,[r1],#0x1 *)
| 0x5acce => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5acd2 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x1 32)) $;
	Move (V_TEMP 0xa9080) (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 1) $;
	Move R_R12 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xa9080)))
)

(* 0x0005acd2: it mi *)
(*     371922: it mi *)
| 0x5acd2 => Some (2,
	Move (V_TEMP 0x95f00) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005acd4: strb.mi.w r3,[r0],#0x1 *)
(*     371924: strb.mi.w r3,[r0],#0x1 *)
| 0x5acd4 => Some (4,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5acd8 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x1 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R3) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005acd8: itt cs *)
(*     371928: itt cs *)
| 0x5acd8 => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005acda: strb.cs.w r4,[r0],#0x1 *)
(*     371930: strb.cs.w r4,[r0],#0x1 *)
| 0x5acda => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5acde 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x1 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R4) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005acde: strb.cs.w r12,[r0],#0x1 *)
(*     371934: strb.cs.w r12,[r0],#0x1 *)
| 0x5acde => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ace2 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x1 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R12) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005ace2: eor.w r12,r0,r1 *)
(*     371938: eor.w r12,r0,r1 *)
| 0x5ace2 => Some (4,
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_R12 (BinOp OP_XOR (Var R_R0) (Var R_R1)) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R12) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R12) (Word 0x0 32)))
)

(* 0x0005ace6: tst r12,#0x3 *)
(*     371942: tst r12,#0x3 *)
| 0x5ace6 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x3 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xd9680) (BinOp OP_AND (Var R_R12) (Var (V_TEMP 0x97780))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xd9680)) (Word 0x0 32))) $;
	Move R_NF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xd9680)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF)))
)

(* 0x0005acea: bne 0x0005ad8e *)
(*     371946: bne 0x0005ad8e *)
| 0x5acea => Some (2,
	Move (V_TEMP 0x93b00) (BinOp OP_EQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93b00))) (
		Jmp (Word 0x5ad8e 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005acec: stm sp,{r5,r6,r7,r8,r9,r10,r11} *)
(*     371948: stm sp,{r5,r6,r7,r8,r9,r10,r11} *)
| 0x5acec => Some (4,
	Move R_MULT_ADDR (Var R_SP) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R5)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R6)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R7)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R8)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R9)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R10)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R11)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32))
)

(* 0x0005acf0: rsb.w r3,r0,#0x0 *)
(*     371952: rsb.w r3,r0,#0x0 *)
| 0x5acf0 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x0 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var R_R0) (Var (V_TEMP 0x97780)))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R0)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R0)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R0) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R3 (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R0)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005acf4: ands r3,r3,#0x1c *)
(*     371956: ands r3,r3,#0x1c *)
| 0x5acf4 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x1c 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_R3 (BinOp OP_AND (Var R_R3) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF)))
)

(* 0x0005acf8: beq 0x0005ad2c *)
(*     371960: beq 0x0005ad2c *)
| 0x5acf8 => Some (2,
	Move (V_TEMP 0x93a00) (BinOp OP_NEQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93a00))) (
		Jmp (Word 0x5ad2c 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005acfa: cmp r3,r2 *)
(*     371962: cmp r3,r2 *)
| 0x5acfa => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var R_R2) (Var R_R3))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R3) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R3) (Var R_R2)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R3) (Var R_R2)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa7000) (BinOp OP_MINUS (Var R_R3) (Var R_R2)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa7000)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa7000)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005acfc: it hi *)
(*     371964: it hi *)
| 0x5acfc => Some (2,
	Move (V_TEMP 0x96280) (UnOp OP_NOT (Var R_ZF)) $;
	Move (V_TEMP 0x96380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var R_CF) (Var (V_TEMP 0x96280))))
)

(* 0x0005acfe: and.hi r3,r2,#0x1c *)
(*     371966: and.hi r3,r2,#0x1c *)
| 0x5acfe => Some (4,
	Move (V_TEMP 0xa00) (UnOp OP_NOT (Var R_ZF)) $;
	Move (V_TEMP 0xb00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var R_CF) (Var (V_TEMP 0xa00)))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0xb00))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad02 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0x97780) (Word 0x1c 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_R3 (BinOp OP_AND (Var R_R2) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005ad02: lsls.w r12,r3,#0x1c *)
(*     371970: lsls.w r12,r3,#0x1c *)
| 0x5ad02 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x1c 32) $;
	Move (V_TEMP 0xac100) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac180) (BinOp OP_LSHIFT (Var R_R3) (Var (V_TEMP 0xac100))) $;
	Move (V_TEMP 0xac280) (BinOp OP_AND (Var (V_TEMP 0xac180)) (Word 0x80000000 32)) $;
	Move (V_TEMP 0xac300) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac300)) (Var R_CF))) $;
	Move (V_TEMP 0xac400) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac480) (BinOp OP_NEQ (Var (V_TEMP 0xac280)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac400)) (Var (V_TEMP 0xac480)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xac380))) (Cast CAST_LOW 1 (Var (V_TEMP 0xac500)))))) $;
	Move R_R12 (BinOp OP_LSHIFT (Var R_R3) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R12) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R12) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF)))
)

(* 0x0005ad06: it cs *)
(*     371974: it cs *)
| 0x5ad06 => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad08: ldmia.cs r1!,{r4,r5,r6,r7} *)
(*     371976: ldmia.cs r1!,{r4,r5,r6,r7} *)
| 0x5ad08 => Some (2,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad0a 32)
	) (* else *) (
		Nop
	) $;
	Move R_MULT_ADDR (Var R_R1) $;
	Move R_R4 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R5 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R6 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R7 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R1 (Var R_MULT_ADDR)
)

(* 0x0005ad0a: it mi *)
(*     371978: it mi *)
| 0x5ad0a => Some (2,
	Move (V_TEMP 0x95f00) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad0c: ldm.mi.w r1!,{r8,r9} *)
(*     371980: ldm.mi.w r1!,{r8,r9} *)
| 0x5ad0c => Some (4,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad10 32)
	) (* else *) (
		Nop
	) $;
	Move R_MULT_ADDR (Var R_R1) $;
	Move R_R8 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R9 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R1 (Var R_MULT_ADDR)
)

(* 0x0005ad10: it cs *)
(*     371984: it cs *)
| 0x5ad10 => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad12: stmia.cs r0!,{r4,r5,r6,r7} *)
(*     371986: stmia.cs r0!,{r4,r5,r6,r7} *)
| 0x5ad12 => Some (2,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad14 32)
	) (* else *) (
		Nop
	) $;
	Move R_MULT_ADDR (Var R_R0) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R4)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R5)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R6)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R7)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R0 (Var R_MULT_ADDR)
)

(* 0x0005ad14: it mi *)
(*     371988: it mi *)
| 0x5ad14 => Some (2,
	Move (V_TEMP 0x95f00) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad16: stm.mi.w r0!,{r8,r9} *)
(*     371990: stm.mi.w r0!,{r8,r9} *)
| 0x5ad16 => Some (4,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad1a 32)
	) (* else *) (
		Nop
	) $;
	Move R_MULT_ADDR (Var R_R0) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R8)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R9)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R0 (Var R_MULT_ADDR)
)

(* 0x0005ad1a: tst r3,#0x4 *)
(*     371994: tst r3,#0x4 *)
| 0x5ad1a => Some (4,
	Move (V_TEMP 0x97780) (Word 0x4 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xd9680) (BinOp OP_AND (Var R_R3) (Var (V_TEMP 0x97780))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xd9680)) (Word 0x0 32))) $;
	Move R_NF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xd9680)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF)))
)

(* 0x0005ad1e: itt ne *)
(*     371998: itt ne *)
| 0x5ad1e => Some (2,
	Move (V_TEMP 0x95c00) (BinOp OP_NEQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad20: ldr.ne.w r10,[r1],#0x4 *)
(*     372000: ldr.ne.w r10,[r1],#0x4 *)
| 0x5ad20 => Some (4,
	Move (V_TEMP 0x380) (BinOp OP_EQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x380))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5ad24 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x4 32)) $;
	Move R_R10 (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 4)
)

(* 0x0005ad24: str.w.ne r10,[r0],#0x4 *)
(*     372004: str.w.ne r10,[r0],#0x4 *)
| 0x5ad24 => Some (4,
	Move (V_TEMP 0x380) (BinOp OP_EQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x380))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad28 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 32 (Var R_R10)) LittleE 4)
)

(* 0x0005ad28: sub.w r2,r2,r3 *)
(*     372008: sub.w r2,r2,r3 *)
| 0x5ad28 => Some (4,
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xd4680) (Var R_R3) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var (V_TEMP 0xd4680)) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0xd4680))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0xd4680))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xd4680)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0xd4680))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32)))
)

(* 0x0005ad2c: subs r2,#0x20 *)
(*     372012: subs r2,#0x20 *)
| 0x5ad2c => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x20 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005ad2e: bcc 0x0005ad40 *)
(*     372014: bcc 0x0005ad40 *)
| 0x5ad2e => Some (2,
	Move (V_TEMP 0x93d00) (BinOp OP_EQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93d00))) (
		Jmp (Word 0x5ad40 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005ad30: ldm.w r1!,{r4,r5,r6,r7,r8,r9,r10,r11} *)
(*     372016: ldm.w r1!,{r4,r5,r6,r7,r8,r9,r10,r11} *)
| 0x5ad30 => Some (4,
	Move R_MULT_ADDR (Var R_R1) $;
	Move R_R4 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R5 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R6 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R7 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R8 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R9 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R10 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R11 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R1 (Var R_MULT_ADDR)
)

(* 0x0005ad34: subs r2,#0x20 *)
(*     372020: subs r2,#0x20 *)
| 0x5ad34 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x20 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005ad36: stm.w r0!,{r4,r5,r6,r7,r8,r9,r10,r11} *)
(*     372022: stm.w r0!,{r4,r5,r6,r7,r8,r9,r10,r11} *)
| 0x5ad36 => Some (4,
	Move R_MULT_ADDR (Var R_R0) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R4)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R5)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R6)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R7)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R8)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R9)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R10)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R11)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R0 (Var R_MULT_ADDR)
)

(* 0x0005ad3a: bcs 0x0005ad30 *)
(*     372026: bcs 0x0005ad30 *)
| 0x5ad3a => Some (2,
	Move (V_TEMP 0x93c00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93c00))) (
		Jmp (Word 0x5ad30 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005ad3c: add.w r2,r2,#0x20 *)
(*     372028: add.w r2,r2,#0x20 *)
| 0x5ad3c => Some (4,
	Move (V_TEMP 0x97780) (Word 0x20 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R2) (Var (V_TEMP 0x97780))) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R2) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_PLUS (Var R_R2) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32)))
)

(* 0x0005ad40: tst r2,#0x1f *)
(*     372032: tst r2,#0x1f *)
| 0x5ad40 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x1f 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xd9680) (BinOp OP_AND (Var R_R2) (Var (V_TEMP 0x97780))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xd9680)) (Word 0x0 32))) $;
	Move R_NF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xd9680)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF)))
)

(* 0x0005ad44: beq 0x0005ad84 *)
(*     372036: beq 0x0005ad84 *)
| 0x5ad44 => Some (2,
	Move (V_TEMP 0x93a00) (BinOp OP_NEQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93a00))) (
		Jmp (Word 0x5ad84 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005ad46: lsls.w r12,r2,#0x1c *)
(*     372038: lsls.w r12,r2,#0x1c *)
| 0x5ad46 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x1c 32) $;
	Move (V_TEMP 0xac100) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac180) (BinOp OP_LSHIFT (Var R_R2) (Var (V_TEMP 0xac100))) $;
	Move (V_TEMP 0xac280) (BinOp OP_AND (Var (V_TEMP 0xac180)) (Word 0x80000000 32)) $;
	Move (V_TEMP 0xac300) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac300)) (Var R_CF))) $;
	Move (V_TEMP 0xac400) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac480) (BinOp OP_NEQ (Var (V_TEMP 0xac280)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac400)) (Var (V_TEMP 0xac480)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xac380))) (Cast CAST_LOW 1 (Var (V_TEMP 0xac500)))))) $;
	Move R_R12 (BinOp OP_LSHIFT (Var R_R2) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R12) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R12) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF)))
)

(* 0x0005ad4a: it cs *)
(*     372042: it cs *)
| 0x5ad4a => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad4c: ldmia.cs r1!,{r4,r5,r6,r7} *)
(*     372044: ldmia.cs r1!,{r4,r5,r6,r7} *)
| 0x5ad4c => Some (2,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad4e 32)
	) (* else *) (
		Nop
	) $;
	Move R_MULT_ADDR (Var R_R1) $;
	Move R_R4 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R5 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R6 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R7 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R1 (Var R_MULT_ADDR)
)

(* 0x0005ad4e: it mi *)
(*     372046: it mi *)
| 0x5ad4e => Some (2,
	Move (V_TEMP 0x95f00) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad50: ldm.mi.w r1!,{r8,r9} *)
(*     372048: ldm.mi.w r1!,{r8,r9} *)
| 0x5ad50 => Some (4,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad54 32)
	) (* else *) (
		Nop
	) $;
	Move R_MULT_ADDR (Var R_R1) $;
	Move R_R8 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R9 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R1 (Var R_MULT_ADDR)
)

(* 0x0005ad54: it cs *)
(*     372052: it cs *)
| 0x5ad54 => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad56: stmia.cs r0!,{r4,r5,r6,r7} *)
(*     372054: stmia.cs r0!,{r4,r5,r6,r7} *)
| 0x5ad56 => Some (2,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad58 32)
	) (* else *) (
		Nop
	) $;
	Move R_MULT_ADDR (Var R_R0) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R4)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R5)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R6)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R7)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R0 (Var R_MULT_ADDR)
)

(* 0x0005ad58: it mi *)
(*     372056: it mi *)
| 0x5ad58 => Some (2,
	Move (V_TEMP 0x95f00) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad5a: stm.mi.w r0!,{r8,r9} *)
(*     372058: stm.mi.w r0!,{r8,r9} *)
| 0x5ad5a => Some (4,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad5e 32)
	) (* else *) (
		Nop
	) $;
	Move R_MULT_ADDR (Var R_R0) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R8)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R9)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R0 (Var R_MULT_ADDR)
)

(* 0x0005ad5e: lsls.w r12,r2,#0x1e *)
(*     372062: lsls.w r12,r2,#0x1e *)
| 0x5ad5e => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x1e 32) $;
	Move (V_TEMP 0xac100) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac180) (BinOp OP_LSHIFT (Var R_R2) (Var (V_TEMP 0xac100))) $;
	Move (V_TEMP 0xac280) (BinOp OP_AND (Var (V_TEMP 0xac180)) (Word 0x80000000 32)) $;
	Move (V_TEMP 0xac300) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac300)) (Var R_CF))) $;
	Move (V_TEMP 0xac400) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac480) (BinOp OP_NEQ (Var (V_TEMP 0xac280)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac400)) (Var (V_TEMP 0xac480)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xac380))) (Cast CAST_LOW 1 (Var (V_TEMP 0xac500)))))) $;
	Move R_R12 (BinOp OP_LSHIFT (Var R_R2) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R12) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R12) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF)))
)

(* 0x0005ad62: it cs *)
(*     372066: it cs *)
| 0x5ad62 => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad64: ldr.cs.w r3,[r1],#0x4 *)
(*     372068: ldr.cs.w r3,[r1],#0x4 *)
| 0x5ad64 => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad68 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x4 32)) $;
	Move R_R3 (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 4)
)

(* 0x0005ad68: it mi *)
(*     372072: it mi *)
| 0x5ad68 => Some (2,
	Move (V_TEMP 0x95f00) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad6a: ldrh.mi.w r4,[r1],#0x2 *)
(*     372074: ldrh.mi.w r4,[r1],#0x2 *)
| 0x5ad6a => Some (4,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad6e 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x2 32)) $;
	Move (V_TEMP 0xaa180) (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 2) $;
	Move R_R4 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xaa180)))
)

(* 0x0005ad6e: it cs *)
(*     372078: it cs *)
| 0x5ad6e => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad70: str.w.cs r3,[r0],#0x4 *)
(*     372080: str.w.cs r3,[r0],#0x4 *)
| 0x5ad70 => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad74 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4)
)

(* 0x0005ad74: it mi *)
(*     372084: it mi *)
| 0x5ad74 => Some (2,
	Move (V_TEMP 0x95f00) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad76: strh.mi r4,[r0],#0x2 *)
(*     372086: strh.mi r4,[r0],#0x2 *)
| 0x5ad76 => Some (4,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad7a 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x2 32)) $;
	Move (V_TEMP 0xd3200) (Cast CAST_LOW 16 (BinOp OP_RSHIFT (Var R_R4) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 16 (Var (V_TEMP 0xd3200))) LittleE 2)
)

(* 0x0005ad7a: tst r2,#0x1 *)
(*     372090: tst r2,#0x1 *)
| 0x5ad7a => Some (4,
	Move (V_TEMP 0x97780) (Word 0x1 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xd9680) (BinOp OP_AND (Var R_R2) (Var (V_TEMP 0x97780))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xd9680)) (Word 0x0 32))) $;
	Move R_NF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xd9680)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF)))
)

(* 0x0005ad7e: itt ne *)
(*     372094: itt ne *)
| 0x5ad7e => Some (2,
	Move (V_TEMP 0x95c00) (BinOp OP_NEQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ad80: ldrb.ne r3,[r1,#0x0] *)
(*     372096: ldrb.ne r3,[r1,#0x0] *)
| 0x5ad80 => Some (2,
	Move (V_TEMP 0x380) (BinOp OP_EQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x380))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5ad82 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa2880) (BinOp OP_PLUS (Var R_R1) (Word 0x0 32)) $;
	Move (V_TEMP 0xa7980) (Load (Var V_MEM32) (Var (V_TEMP 0xa2880)) LittleE 1) $;
	Move R_R3 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xa7980)))
)

(* 0x0005ad82: strb.ne r3,[r0,#0x0] *)
(*     372098: strb.ne r3,[r0,#0x0] *)
| 0x5ad82 => Some (2,
	Move (V_TEMP 0xa2880) (BinOp OP_PLUS (Var R_R0) (Word 0x0 32)) $;
	Move (V_TEMP 0x380) (BinOp OP_EQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x380))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ad84 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xd2200) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R3) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa2880)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2200))) LittleE 1)
)

(* 0x0005ad84: pop.w {r5,r6,r7,r8,r9,r10,r11} *)
(*     372100: pop.w {r5,r6,r7,r8,r9,r10,r11} *)
| 0x5ad84 => Some (4,
	Move R_MULT_ADDR (Var R_SP) $;
	Move R_R5 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R6 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R7 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R8 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R9 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R10 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R11 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_SP (Var R_MULT_ADDR)
)

(* 0x0005ad88: pop.w {r0,r4,lr} *)
(*     372104: pop.w {r0,r4,lr} *)
| 0x5ad88 => Some (4,
	Move R_MULT_ADDR (Var R_SP) $;
	Move R_R0 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R4 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_LR (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_SP (Var R_MULT_ADDR)
)

(* 0x0005ad8c: bx lr *)
(*     372108: bx lr *)
| 0x5ad8c => Some (2,
	Move (V_TEMP 0x0) (BinOp OP_AND (Var R_LR) (Word 0x1 32)) $;
	Move R_T (Cast CAST_LOW 1 (BinOp OP_NEQ (Var (V_TEMP 0x0)) (Word 0x0 32))) $;
	Move R_T (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_T))) $;
	Nop (* Unmodeled Op: CALLOTHER *) $;
	Move R_PC (BinOp OP_AND (Var R_LR) (Word 0xfffffffe 32)) $;
	Jmp (Var R_PC)
)

(* 0x0005ad8e: cmp r2,#0x4 *)
(*     372110: cmp r2,#0x4 *)
| 0x5ad8e => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x4 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6d00) (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005ad90: bcc.w 0x0005af56 *)
(*     372112: bcc.w 0x0005af56 *)
| 0x5ad90 => Some (4,
	Move (V_TEMP 0x94d80) (BinOp OP_EQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x94d80))) (
		Jmp (Word 0x5af56 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005ad94: stm sp,{r5,r6,r7,r8,r9,r10,r11} *)
(*     372116: stm sp,{r5,r6,r7,r8,r9,r10,r11} *)
| 0x5ad94 => Some (4,
	Move R_MULT_ADDR (Var R_SP) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R5)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R6)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R7)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R8)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R9)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R10)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R11)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32))
)

(* 0x0005ad98: rsb.w r5,r0,#0x0 *)
(*     372120: rsb.w r5,r0,#0x0 *)
| 0x5ad98 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x0 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var R_R0) (Var (V_TEMP 0x97780)))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R0)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R0)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R0) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R5 (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R0)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R5) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R5) (Word 0x0 32)))
)

(* 0x0005ad9c: and r5,r5,#0x3 *)
(*     372124: and r5,r5,#0x3 *)
| 0x5ad9c => Some (4,
	Move (V_TEMP 0x97780) (Word 0x3 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_R5 (BinOp OP_AND (Var R_R5) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R5) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R5) (Word 0x0 32)))
)

(* 0x0005ada0: lsl.w r12,r5,#0x3 *)
(*     372128: lsl.w r12,r5,#0x3 *)
| 0x5ada0 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x3 32) $;
	Move (V_TEMP 0xac100) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac180) (BinOp OP_LSHIFT (Var R_R5) (Var (V_TEMP 0xac100))) $;
	Move (V_TEMP 0xac280) (BinOp OP_AND (Var (V_TEMP 0xac180)) (Word 0x80000000 32)) $;
	Move (V_TEMP 0xac300) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac300)) (Var R_CF))) $;
	Move (V_TEMP 0xac400) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac480) (BinOp OP_NEQ (Var (V_TEMP 0xac280)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac400)) (Var (V_TEMP 0xac480)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xac380))) (Cast CAST_LOW 1 (Var (V_TEMP 0xac500)))))) $;
	Move R_R12 (BinOp OP_LSHIFT (Var R_R5) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R12) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R12) (Word 0x0 32)))
)

(* 0x0005ada4: rsb.w lr,r12,#0x20 *)
(*     372132: rsb.w lr,r12,#0x20 *)
| 0x5ada4 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x20 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var R_R12) (Var (V_TEMP 0x97780)))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R12)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R12)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R12) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_LR (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_R12)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_LR) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_LR) (Word 0x0 32)))
)

(* 0x0005ada8: ldr.w r3,[r1],#0x4 *)
(*     372136: ldr.w r3,[r1],#0x4 *)
| 0x5ada8 => Some (4,
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x4 32)) $;
	Move R_R3 (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 4)
)

(* 0x0005adac: sub.w r2,r2,#0x4 *)
(*     372140: sub.w r2,r2,#0x4 *)
| 0x5adac => Some (4,
	Move (V_TEMP 0x97780) (Word 0x4 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var (V_TEMP 0x97780)) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32)))
)

(* 0x0005adb0: lsls r5,r5,#0x1f *)
(*     372144: lsls r5,r5,#0x1f *)
| 0x5adb0 => Some (2,
	Move (V_TEMP 0xac100) (BinOp OP_MINUS (Word 0x1f 32) (Word 0x1 32)) $;
	Move (V_TEMP 0xac180) (BinOp OP_LSHIFT (Var R_R5) (Var (V_TEMP 0xac100))) $;
	Move (V_TEMP 0xac280) (BinOp OP_AND (Var (V_TEMP 0xac180)) (Word 0x80000000 32)) $;
	Move (V_TEMP 0xac300) (BinOp OP_EQ (Word 0x1f 32) (Word 0x0 32)) $;
	Move (V_TEMP 0xac380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac300)) (Var R_CF))) $;
	Move (V_TEMP 0xac400) (BinOp OP_NEQ (Word 0x1f 32) (Word 0x0 32)) $;
	Move (V_TEMP 0xac480) (BinOp OP_NEQ (Var (V_TEMP 0xac280)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac400)) (Var (V_TEMP 0xac480)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xac380))) (Cast CAST_LOW 1 (Var (V_TEMP 0xac500)))))) $;
	Move R_R5 (BinOp OP_LSHIFT (Var R_R5) (Word 0x1f 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R5) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R5) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF)))
)

(* 0x0005adb2: itt mi *)
(*     372146: itt mi *)
| 0x5adb2 => Some (2,
	Move (V_TEMP 0x95f00) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005adb4: strb.mi.w r3,[r0],#0x1 *)
(*     372148: strb.mi.w r3,[r0],#0x1 *)
| 0x5adb4 => Some (4,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5adb8 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x1 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R3) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005adb8: lsr.mi r3,r3,#0x8 *)
(*     372152: lsr.mi r3,r3,#0x8 *)
| 0x5adb8 => Some (2,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5adba 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xacd80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0xacd80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R3) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0xacd80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0xacd80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R3 (BinOp OP_RSHIFT (Var R_R3) (Word 0x8 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005adba: itttt cs *)
(*     372154: itttt cs *)
| 0x5adba => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005adbc: strb.cs.w r3,[r0],#0x1 *)
(*     372156: strb.cs.w r3,[r0],#0x1 *)
| 0x5adbc => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5adc0 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x1 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R3) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005adc0: lsr.cs r3,r3,#0x8 *)
(*     372160: lsr.cs r3,r3,#0x8 *)
| 0x5adc0 => Some (2,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5adc2 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xacd80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0xacd80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R3) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0xacd80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0xacd80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R3 (BinOp OP_RSHIFT (Var R_R3) (Word 0x8 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005adc2: strb.cs.w r3,[r0],#0x1 *)
(*     372162: strb.cs.w r3,[r0],#0x1 *)
| 0x5adc2 => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5adc6 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x1 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R3) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005adc6: lsr.cs r3,r3,#0x8 *)
(*     372166: lsr.cs r3,r3,#0x8 *)
| 0x5adc6 => Some (2,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5adc8 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xacd80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0xacd80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R3) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0xacd80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0xacd80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R3 (BinOp OP_RSHIFT (Var R_R3) (Word 0x8 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005adc8: cmp r2,#0x4 *)
(*     372168: cmp r2,#0x4 *)
| 0x5adc8 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x4 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6d00) (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005adca: bcc.w 0x0005af3a *)
(*     372170: bcc.w 0x0005af3a *)
| 0x5adca => Some (4,
	Move (V_TEMP 0x94d80) (BinOp OP_EQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x94d80))) (
		Jmp (Word 0x5af3a 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005adce: tst r0,#0x1c *)
(*     372174: tst r0,#0x1c *)
| 0x5adce => Some (4,
	Move (V_TEMP 0x97780) (Word 0x1c 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xd9680) (BinOp OP_AND (Var R_R0) (Var (V_TEMP 0x97780))) $;
	Move R_ZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xd9680)) (Word 0x0 32))) $;
	Move R_NF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xd9680)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF)))
)

(* 0x0005add2: beq 0x0005adf4 *)
(*     372178: beq 0x0005adf4 *)
| 0x5add2 => Some (2,
	Move (V_TEMP 0x93a00) (BinOp OP_NEQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93a00))) (
		Jmp (Word 0x5adf4 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005add4: ldr.w r5,[r1],#0x4 *)
(*     372180: ldr.w r5,[r1],#0x4 *)
| 0x5add4 => Some (4,
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x4 32)) $;
	Move R_R5 (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 4)
)

(* 0x0005add8: sub.w r2,r2,#0x4 *)
(*     372184: sub.w r2,r2,#0x4 *)
| 0x5add8 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x4 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var (V_TEMP 0x97780)) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32)))
)

(* 0x0005addc: lsl.w r4,r5,lr *)
(*     372188: lsl.w r4,r5,lr *)
| 0x5addc => Some (4,
	Move (V_TEMP 0xad180) (BinOp OP_AND (Var R_LR) (Word 0xff 32)) $;
	Move (V_TEMP 0xac100) (BinOp OP_MINUS (Var (V_TEMP 0xad180)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac180) (BinOp OP_LSHIFT (Var R_R5) (Var (V_TEMP 0xac100))) $;
	Move (V_TEMP 0xac280) (BinOp OP_AND (Var (V_TEMP 0xac180)) (Word 0x80000000 32)) $;
	Move (V_TEMP 0xac300) (BinOp OP_EQ (Var (V_TEMP 0xad180)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac300)) (Var R_CF))) $;
	Move (V_TEMP 0xac400) (BinOp OP_NEQ (Var (V_TEMP 0xad180)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac480) (BinOp OP_NEQ (Var (V_TEMP 0xac280)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac400)) (Var (V_TEMP 0xac480)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xac380))) (Cast CAST_LOW 1 (Var (V_TEMP 0xac500)))))) $;
	Move R_R4 (BinOp OP_LSHIFT (Var R_R5) (Var (V_TEMP 0xad180))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R4) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R4) (Word 0x0 32)))
)

(* 0x0005ade0: orr.w r4,r4,r3 *)
(*     372192: orr.w r4,r4,r3 *)
| 0x5ade0 => Some (4,
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_R4 (BinOp OP_OR (Var R_R4) (Var R_R3)) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R4) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R4) (Word 0x0 32)))
)

(* 0x0005ade4: lsr.w r3,r5,r12 *)
(*     372196: lsr.w r3,r5,r12 *)
| 0x5ade4 => Some (4,
	Move (V_TEMP 0xad380) (BinOp OP_AND (Var R_R12) (Word 0xff 32)) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0xad380)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0xad380)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0xad380)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R3 (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0xad380))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005ade8: str.w r4,[r0],#0x4 *)
(*     372200: str.w r4,[r0],#0x4 *)
| 0x5ade8 => Some (4,
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 32 (Var R_R4)) LittleE 4)
)

(* 0x0005adec: cmp r2,#0x4 *)
(*     372204: cmp r2,#0x4 *)
| 0x5adec => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x4 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6d00) (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005adee: bcs 0x0005adce *)
(*     372206: bcs 0x0005adce *)
| 0x5adee => Some (2,
	Move (V_TEMP 0x93c00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93c00))) (
		Jmp (Word 0x5adce 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005adf0: bcc.w 0x0005af3a *)
(*     372208: bcc.w 0x0005af3a *)
| 0x5adf0 => Some (4,
	Move (V_TEMP 0x94d80) (BinOp OP_EQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x94d80))) (
		Jmp (Word 0x5af3a 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005adf4: subs r2,#0x20 *)
(*     372212: subs r2,#0x20 *)
| 0x5adf4 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x20 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005adf6: bcc.w 0x0005af12 *)
(*     372214: bcc.w 0x0005af12 *)
| 0x5adf6 => Some (4,
	Move (V_TEMP 0x94d80) (BinOp OP_EQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x94d80))) (
		Jmp (Word 0x5af12 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005adfa: cmp.w r12,#0x18 *)
(*     372218: cmp.w r12,#0x18 *)
| 0x5adfa => Some (4,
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

(* 0x0005adfe: beq 0x0005aeba *)
(*     372222: beq 0x0005aeba *)
| 0x5adfe => Some (2,
	Move (V_TEMP 0x93a00) (BinOp OP_NEQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93a00))) (
		Jmp (Word 0x5aeba 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005ae00: cmp.w r12,#0x8 *)
(*     372224: cmp.w r12,#0x8 *)
| 0x5ae00 => Some (4,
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

(* 0x0005ae04: beq 0x0005ae60 *)
(*     372228: beq 0x0005ae60 *)
| 0x5ae04 => Some (2,
	Move (V_TEMP 0x93a00) (BinOp OP_NEQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93a00))) (
		Jmp (Word 0x5ae60 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005ae06: ldr.w r12,[r1],#0x4 *)
(*     372230: ldr.w r12,[r1],#0x4 *)
| 0x5ae06 => Some (4,
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x4 32)) $;
	Move R_R12 (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 4)
)

(* 0x0005ae0a: mov r4,r12 *)
(*     372234: mov r4,r12 *)
| 0x5ae0a => Some (2,
	Move R_R4 (Var R_R12)
)

(* 0x0005ae0c: ldm.w r1!,{r5,r6,r7,r8,r9,r10,r11} *)
(*     372236: ldm.w r1!,{r5,r6,r7,r8,r9,r10,r11} *)
| 0x5ae0c => Some (4,
	Move R_MULT_ADDR (Var R_R1) $;
	Move R_R5 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R6 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R7 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R8 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R9 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R10 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R11 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R1 (Var R_MULT_ADDR)
)

(* 0x0005ae10: subs r2,#0x20 *)
(*     372240: subs r2,#0x20 *)
| 0x5ae10 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x20 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005ae12: it cs *)
(*     372242: it cs *)
| 0x5ae12 => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ae14: ldr.cs.w r12,[r1],#0x4 *)
(*     372244: ldr.cs.w r12,[r1],#0x4 *)
| 0x5ae14 => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ae18 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x4 32)) $;
	Move R_R12 (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 4)
)

(* 0x0005ae18: orr.w r3,r3,r4, lsl #0x10 *)
(*     372248: orr.w r3,r3,r4, lsl #0x10 *)
| 0x5ae18 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x10 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R4) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R4) (Word 0x10 32)) $;
	Move R_R3 (BinOp OP_OR (Var R_R3) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005ae1c: lsr.w r4,r4,#0x10 *)
(*     372252: lsr.w r4,r4,#0x10 *)
| 0x5ae1c => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x10 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R4) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R4 (BinOp OP_RSHIFT (Var R_R4) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R4) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R4) (Word 0x0 32)))
)

(* 0x0005ae20: orr.w r4,r4,r5, lsl #0x10 *)
(*     372256: orr.w r4,r4,r5, lsl #0x10 *)
| 0x5ae20 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x10 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R5) (Word 0x10 32)) $;
	Move R_R4 (BinOp OP_OR (Var R_R4) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R4) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R4) (Word 0x0 32)))
)

(* 0x0005ae24: lsr.w r5,r5,#0x10 *)
(*     372260: lsr.w r5,r5,#0x10 *)
| 0x5ae24 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x10 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R5 (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R5) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R5) (Word 0x0 32)))
)

(* 0x0005ae28: orr.w r5,r5,r6, lsl #0x10 *)
(*     372264: orr.w r5,r5,r6, lsl #0x10 *)
| 0x5ae28 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x10 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R6) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R6) (Word 0x10 32)) $;
	Move R_R5 (BinOp OP_OR (Var R_R5) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R5) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R5) (Word 0x0 32)))
)

(* 0x0005ae2c: lsr.w r6,r6,#0x10 *)
(*     372268: lsr.w r6,r6,#0x10 *)
| 0x5ae2c => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x10 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R6) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R6 (BinOp OP_RSHIFT (Var R_R6) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R6) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R6) (Word 0x0 32)))
)

(* 0x0005ae30: orr.w r6,r6,r7, lsl #0x10 *)
(*     372272: orr.w r6,r6,r7, lsl #0x10 *)
| 0x5ae30 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x10 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R7) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R7) (Word 0x10 32)) $;
	Move R_R6 (BinOp OP_OR (Var R_R6) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R6) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R6) (Word 0x0 32)))
)

(* 0x0005ae34: lsr.w r7,r7,#0x10 *)
(*     372276: lsr.w r7,r7,#0x10 *)
| 0x5ae34 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x10 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R7) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R7 (BinOp OP_RSHIFT (Var R_R7) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R7) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R7) (Word 0x0 32)))
)

(* 0x0005ae38: orr.w r7,r7,r8, lsl #0x10 *)
(*     372280: orr.w r7,r7,r8, lsl #0x10 *)
| 0x5ae38 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x10 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R8) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R8) (Word 0x10 32)) $;
	Move R_R7 (BinOp OP_OR (Var R_R7) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R7) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R7) (Word 0x0 32)))
)

(* 0x0005ae3c: lsr.w r8,r8,#0x10 *)
(*     372284: lsr.w r8,r8,#0x10 *)
| 0x5ae3c => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x10 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R8) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R8 (BinOp OP_RSHIFT (Var R_R8) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R8) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R8) (Word 0x0 32)))
)

(* 0x0005ae40: orr.w r8,r8,r9, lsl #0x10 *)
(*     372288: orr.w r8,r8,r9, lsl #0x10 *)
| 0x5ae40 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x10 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R9) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R9) (Word 0x10 32)) $;
	Move R_R8 (BinOp OP_OR (Var R_R8) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R8) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R8) (Word 0x0 32)))
)

(* 0x0005ae44: lsr.w r9,r9,#0x10 *)
(*     372292: lsr.w r9,r9,#0x10 *)
| 0x5ae44 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x10 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R9) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R9 (BinOp OP_RSHIFT (Var R_R9) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R9) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R9) (Word 0x0 32)))
)

(* 0x0005ae48: orr.w r9,r9,r10, lsl #0x10 *)
(*     372296: orr.w r9,r9,r10, lsl #0x10 *)
| 0x5ae48 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x10 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R10) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R10) (Word 0x10 32)) $;
	Move R_R9 (BinOp OP_OR (Var R_R9) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R9) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R9) (Word 0x0 32)))
)

(* 0x0005ae4c: lsr.w r10,r10,#0x10 *)
(*     372300: lsr.w r10,r10,#0x10 *)
| 0x5ae4c => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x10 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R10) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R10 (BinOp OP_RSHIFT (Var R_R10) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R10) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R10) (Word 0x0 32)))
)

(* 0x0005ae50: orr.w r10,r10,r11, lsl #0x10 *)
(*     372304: orr.w r10,r10,r11, lsl #0x10 *)
| 0x5ae50 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x10 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R11) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R11) (Word 0x10 32)) $;
	Move R_R10 (BinOp OP_OR (Var R_R10) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R10) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R10) (Word 0x0 32)))
)

(* 0x0005ae54: stm.w r0!,{r3,r4,r5,r6,r7,r8,r9,r10} *)
(*     372308: stm.w r0!,{r3,r4,r5,r6,r7,r8,r9,r10} *)
| 0x5ae54 => Some (4,
	Move R_MULT_ADDR (Var R_R0) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R4)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R5)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R6)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R7)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R8)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R9)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R10)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R0 (Var R_MULT_ADDR)
)

(* 0x0005ae58: lsr.w r3,r11,#0x10 *)
(*     372312: lsr.w r3,r11,#0x10 *)
| 0x5ae58 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x10 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R11) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R3 (BinOp OP_RSHIFT (Var R_R11) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005ae5c: bcs 0x0005ae0a *)
(*     372316: bcs 0x0005ae0a *)
| 0x5ae5c => Some (2,
	Move (V_TEMP 0x93c00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93c00))) (
		Jmp (Word 0x5ae0a 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005ae5e: b 0x0005af12 *)
(*     372318: b 0x0005af12 *)
| 0x5ae5e => Some (2,
	Jmp (Word 0x5af12 32)
)

(* 0x0005ae60: ldr.w r12,[r1],#0x4 *)
(*     372320: ldr.w r12,[r1],#0x4 *)
| 0x5ae60 => Some (4,
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x4 32)) $;
	Move R_R12 (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 4)
)

(* 0x0005ae64: mov r4,r12 *)
(*     372324: mov r4,r12 *)
| 0x5ae64 => Some (2,
	Move R_R4 (Var R_R12)
)

(* 0x0005ae66: ldm.w r1!,{r5,r6,r7,r8,r9,r10,r11} *)
(*     372326: ldm.w r1!,{r5,r6,r7,r8,r9,r10,r11} *)
| 0x5ae66 => Some (4,
	Move R_MULT_ADDR (Var R_R1) $;
	Move R_R5 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R6 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R7 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R8 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R9 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R10 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R11 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R1 (Var R_MULT_ADDR)
)

(* 0x0005ae6a: subs r2,#0x20 *)
(*     372330: subs r2,#0x20 *)
| 0x5ae6a => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x20 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005ae6c: it cs *)
(*     372332: it cs *)
| 0x5ae6c => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005ae6e: ldr.cs.w r12,[r1],#0x4 *)
(*     372334: ldr.cs.w r12,[r1],#0x4 *)
| 0x5ae6e => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5ae72 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x4 32)) $;
	Move R_R12 (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 4)
)

(* 0x0005ae72: orr.w r3,r3,r4, lsl #0x18 *)
(*     372338: orr.w r3,r3,r4, lsl #0x18 *)
| 0x5ae72 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x18 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R4) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R4) (Word 0x18 32)) $;
	Move R_R3 (BinOp OP_OR (Var R_R3) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005ae76: lsr.w r4,r4,#0x8 *)
(*     372342: lsr.w r4,r4,#0x8 *)
| 0x5ae76 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R4) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R4 (BinOp OP_RSHIFT (Var R_R4) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R4) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R4) (Word 0x0 32)))
)

(* 0x0005ae7a: orr.w r4,r4,r5, lsl #0x18 *)
(*     372346: orr.w r4,r4,r5, lsl #0x18 *)
| 0x5ae7a => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x18 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R5) (Word 0x18 32)) $;
	Move R_R4 (BinOp OP_OR (Var R_R4) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R4) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R4) (Word 0x0 32)))
)

(* 0x0005ae7e: lsr.w r5,r5,#0x8 *)
(*     372350: lsr.w r5,r5,#0x8 *)
| 0x5ae7e => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R5 (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R5) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R5) (Word 0x0 32)))
)

(* 0x0005ae82: orr.w r5,r5,r6, lsl #0x18 *)
(*     372354: orr.w r5,r5,r6, lsl #0x18 *)
| 0x5ae82 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x18 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R6) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R6) (Word 0x18 32)) $;
	Move R_R5 (BinOp OP_OR (Var R_R5) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R5) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R5) (Word 0x0 32)))
)

(* 0x0005ae86: lsr.w r6,r6,#0x8 *)
(*     372358: lsr.w r6,r6,#0x8 *)
| 0x5ae86 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R6) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R6 (BinOp OP_RSHIFT (Var R_R6) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R6) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R6) (Word 0x0 32)))
)

(* 0x0005ae8a: orr.w r6,r6,r7, lsl #0x18 *)
(*     372362: orr.w r6,r6,r7, lsl #0x18 *)
| 0x5ae8a => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x18 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R7) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R7) (Word 0x18 32)) $;
	Move R_R6 (BinOp OP_OR (Var R_R6) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R6) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R6) (Word 0x0 32)))
)

(* 0x0005ae8e: lsr.w r7,r7,#0x8 *)
(*     372366: lsr.w r7,r7,#0x8 *)
| 0x5ae8e => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R7) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R7 (BinOp OP_RSHIFT (Var R_R7) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R7) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R7) (Word 0x0 32)))
)

(* 0x0005ae92: orr.w r7,r7,r8, lsl #0x18 *)
(*     372370: orr.w r7,r7,r8, lsl #0x18 *)
| 0x5ae92 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x18 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R8) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R8) (Word 0x18 32)) $;
	Move R_R7 (BinOp OP_OR (Var R_R7) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R7) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R7) (Word 0x0 32)))
)

(* 0x0005ae96: lsr.w r8,r8,#0x8 *)
(*     372374: lsr.w r8,r8,#0x8 *)
| 0x5ae96 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R8) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R8 (BinOp OP_RSHIFT (Var R_R8) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R8) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R8) (Word 0x0 32)))
)

(* 0x0005ae9a: orr.w r8,r8,r9, lsl #0x18 *)
(*     372378: orr.w r8,r8,r9, lsl #0x18 *)
| 0x5ae9a => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x18 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R9) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R9) (Word 0x18 32)) $;
	Move R_R8 (BinOp OP_OR (Var R_R8) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R8) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R8) (Word 0x0 32)))
)

(* 0x0005ae9e: lsr.w r9,r9,#0x8 *)
(*     372382: lsr.w r9,r9,#0x8 *)
| 0x5ae9e => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R9) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R9 (BinOp OP_RSHIFT (Var R_R9) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R9) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R9) (Word 0x0 32)))
)

(* 0x0005aea2: orr.w r9,r9,r10, lsl #0x18 *)
(*     372386: orr.w r9,r9,r10, lsl #0x18 *)
| 0x5aea2 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x18 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R10) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R10) (Word 0x18 32)) $;
	Move R_R9 (BinOp OP_OR (Var R_R9) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R9) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R9) (Word 0x0 32)))
)

(* 0x0005aea6: lsr.w r10,r10,#0x8 *)
(*     372390: lsr.w r10,r10,#0x8 *)
| 0x5aea6 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R10) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R10 (BinOp OP_RSHIFT (Var R_R10) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R10) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R10) (Word 0x0 32)))
)

(* 0x0005aeaa: orr.w r10,r10,r11, lsl #0x18 *)
(*     372394: orr.w r10,r10,r11, lsl #0x18 *)
| 0x5aeaa => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x18 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R11) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R11) (Word 0x18 32)) $;
	Move R_R10 (BinOp OP_OR (Var R_R10) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R10) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R10) (Word 0x0 32)))
)

(* 0x0005aeae: stm.w r0!,{r3,r4,r5,r6,r7,r8,r9,r10} *)
(*     372398: stm.w r0!,{r3,r4,r5,r6,r7,r8,r9,r10} *)
| 0x5aeae => Some (4,
	Move R_MULT_ADDR (Var R_R0) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R4)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R5)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R6)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R7)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R8)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R9)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R10)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R0 (Var R_MULT_ADDR)
)

(* 0x0005aeb2: lsr.w r3,r11,#0x8 *)
(*     372402: lsr.w r3,r11,#0x8 *)
| 0x5aeb2 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R11) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R3 (BinOp OP_RSHIFT (Var R_R11) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005aeb6: bcs 0x0005ae64 *)
(*     372406: bcs 0x0005ae64 *)
| 0x5aeb6 => Some (2,
	Move (V_TEMP 0x93c00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93c00))) (
		Jmp (Word 0x5ae64 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005aeb8: b 0x0005af12 *)
(*     372408: b 0x0005af12 *)
| 0x5aeb8 => Some (2,
	Jmp (Word 0x5af12 32)
)

(* 0x0005aeba: ldr.w r12,[r1],#0x4 *)
(*     372410: ldr.w r12,[r1],#0x4 *)
| 0x5aeba => Some (4,
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x4 32)) $;
	Move R_R12 (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 4)
)

(* 0x0005aebe: mov r4,r12 *)
(*     372414: mov r4,r12 *)
| 0x5aebe => Some (2,
	Move R_R4 (Var R_R12)
)

(* 0x0005aec0: ldm.w r1!,{r5,r6,r7,r8,r9,r10,r11} *)
(*     372416: ldm.w r1!,{r5,r6,r7,r8,r9,r10,r11} *)
| 0x5aec0 => Some (4,
	Move R_MULT_ADDR (Var R_R1) $;
	Move R_R5 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R6 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R7 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R8 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R9 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R10 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R11 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R1 (Var R_MULT_ADDR)
)

(* 0x0005aec4: subs r2,#0x20 *)
(*     372420: subs r2,#0x20 *)
| 0x5aec4 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x20 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x20 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_MINUS (Var R_R2) (Word 0x20 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005aec6: it cs *)
(*     372422: it cs *)
| 0x5aec6 => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005aec8: ldr.cs.w r12,[r1],#0x4 *)
(*     372424: ldr.cs.w r12,[r1],#0x4 *)
| 0x5aec8 => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5aecc 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x4 32)) $;
	Move R_R12 (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 4)
)

(* 0x0005aecc: orr.w r3,r3,r4, lsl #0x8 *)
(*     372428: orr.w r3,r3,r4, lsl #0x8 *)
| 0x5aecc => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x8 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R4) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R4) (Word 0x8 32)) $;
	Move R_R3 (BinOp OP_OR (Var R_R3) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005aed0: lsr.w r4,r4,#0x18 *)
(*     372432: lsr.w r4,r4,#0x18 *)
| 0x5aed0 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x18 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R4) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R4 (BinOp OP_RSHIFT (Var R_R4) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R4) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R4) (Word 0x0 32)))
)

(* 0x0005aed4: orr.w r4,r4,r5, lsl #0x8 *)
(*     372436: orr.w r4,r4,r5, lsl #0x8 *)
| 0x5aed4 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x8 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R5) (Word 0x8 32)) $;
	Move R_R4 (BinOp OP_OR (Var R_R4) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R4) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R4) (Word 0x0 32)))
)

(* 0x0005aed8: lsr.w r5,r5,#0x18 *)
(*     372440: lsr.w r5,r5,#0x18 *)
| 0x5aed8 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x18 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R5 (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R5) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R5) (Word 0x0 32)))
)

(* 0x0005aedc: orr.w r5,r5,r6, lsl #0x8 *)
(*     372444: orr.w r5,r5,r6, lsl #0x8 *)
| 0x5aedc => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x8 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R6) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R6) (Word 0x8 32)) $;
	Move R_R5 (BinOp OP_OR (Var R_R5) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R5) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R5) (Word 0x0 32)))
)

(* 0x0005aee0: lsr.w r6,r6,#0x18 *)
(*     372448: lsr.w r6,r6,#0x18 *)
| 0x5aee0 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x18 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R6) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R6 (BinOp OP_RSHIFT (Var R_R6) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R6) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R6) (Word 0x0 32)))
)

(* 0x0005aee4: orr.w r6,r6,r7, lsl #0x8 *)
(*     372452: orr.w r6,r6,r7, lsl #0x8 *)
| 0x5aee4 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x8 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R7) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R7) (Word 0x8 32)) $;
	Move R_R6 (BinOp OP_OR (Var R_R6) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R6) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R6) (Word 0x0 32)))
)

(* 0x0005aee8: lsr.w r7,r7,#0x18 *)
(*     372456: lsr.w r7,r7,#0x18 *)
| 0x5aee8 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x18 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R7) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R7 (BinOp OP_RSHIFT (Var R_R7) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R7) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R7) (Word 0x0 32)))
)

(* 0x0005aeec: orr.w r7,r7,r8, lsl #0x8 *)
(*     372460: orr.w r7,r7,r8, lsl #0x8 *)
| 0x5aeec => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x8 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R8) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R8) (Word 0x8 32)) $;
	Move R_R7 (BinOp OP_OR (Var R_R7) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R7) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R7) (Word 0x0 32)))
)

(* 0x0005aef0: lsr.w r8,r8,#0x18 *)
(*     372464: lsr.w r8,r8,#0x18 *)
| 0x5aef0 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x18 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R8) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R8 (BinOp OP_RSHIFT (Var R_R8) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R8) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R8) (Word 0x0 32)))
)

(* 0x0005aef4: orr.w r8,r8,r9, lsl #0x8 *)
(*     372468: orr.w r8,r8,r9, lsl #0x8 *)
| 0x5aef4 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x8 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R9) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R9) (Word 0x8 32)) $;
	Move R_R8 (BinOp OP_OR (Var R_R8) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R8) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R8) (Word 0x0 32)))
)

(* 0x0005aef8: lsr.w r9,r9,#0x18 *)
(*     372472: lsr.w r9,r9,#0x18 *)
| 0x5aef8 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x18 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R9) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R9 (BinOp OP_RSHIFT (Var R_R9) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R9) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R9) (Word 0x0 32)))
)

(* 0x0005aefc: orr.w r9,r9,r10, lsl #0x8 *)
(*     372476: orr.w r9,r9,r10, lsl #0x8 *)
| 0x5aefc => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x8 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R10) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R10) (Word 0x8 32)) $;
	Move R_R9 (BinOp OP_OR (Var R_R9) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R9) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R9) (Word 0x0 32)))
)

(* 0x0005af00: lsr.w r10,r10,#0x18 *)
(*     372480: lsr.w r10,r10,#0x18 *)
| 0x5af00 => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x18 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R10) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R10 (BinOp OP_RSHIFT (Var R_R10) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R10) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R10) (Word 0x0 32)))
)

(* 0x0005af04: orr.w r10,r10,r11, lsl #0x8 *)
(*     372484: orr.w r10,r10,r11, lsl #0x8 *)
| 0x5af04 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x8 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R11) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R11) (Word 0x8 32)) $;
	Move R_R10 (BinOp OP_OR (Var R_R10) (Var (V_TEMP 0x98280))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R10) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R10) (Word 0x0 32)))
)

(* 0x0005af08: stm.w r0!,{r3,r4,r5,r6,r7,r8,r9,r10} *)
(*     372488: stm.w r0!,{r3,r4,r5,r6,r7,r8,r9,r10} *)
| 0x5af08 => Some (4,
	Move R_MULT_ADDR (Var R_R0) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R3)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R4)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R5)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R6)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R7)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R8)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R9)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R10)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R0 (Var R_MULT_ADDR)
)

(* 0x0005af0c: lsr.w r3,r11,#0x18 *)
(*     372492: lsr.w r3,r11,#0x18 *)
| 0x5af0c => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x18 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R11) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R3 (BinOp OP_RSHIFT (Var R_R11) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005af10: bcs 0x0005aebe *)
(*     372496: bcs 0x0005aebe *)
| 0x5af10 => Some (2,
	Move (V_TEMP 0x93c00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93c00))) (
		Jmp (Word 0x5aebe 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005af12: rsb.w r12,lr,#0x20 *)
(*     372498: rsb.w r12,lr,#0x20 *)
| 0x5af12 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x20 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var R_LR) (Var (V_TEMP 0x97780)))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_LR)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_LR)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_LR) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R12 (BinOp OP_MINUS (Var (V_TEMP 0x97780)) (Var R_LR)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R12) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R12) (Word 0x0 32)))
)

(* 0x0005af16: add.w r2,r2,#0x20 *)
(*     372502: add.w r2,r2,#0x20 *)
| 0x5af16 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x20 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R2) (Var (V_TEMP 0x97780))) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R2) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_PLUS (Var R_R2) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32)))
)

(* 0x0005af1a: cmp r2,#0x4 *)
(*     372506: cmp r2,#0x4 *)
| 0x5af1a => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x4 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6d00) (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005af1c: bcc 0x0005af3a *)
(*     372508: bcc 0x0005af3a *)
| 0x5af1c => Some (2,
	Move (V_TEMP 0x93d00) (BinOp OP_EQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93d00))) (
		Jmp (Word 0x5af3a 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005af1e: ldr.w r5,[r1],#0x4 *)
(*     372510: ldr.w r5,[r1],#0x4 *)
| 0x5af1e => Some (4,
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x4 32)) $;
	Move R_R5 (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 4)
)

(* 0x0005af22: sub.w r2,r2,#0x4 *)
(*     372514: sub.w r2,r2,#0x4 *)
| 0x5af22 => Some (4,
	Move (V_TEMP 0x97780) (Word 0x4 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var (V_TEMP 0x97780)) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0x97780))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97780)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R2 (BinOp OP_MINUS (Var R_R2) (Var (V_TEMP 0x97780))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32)))
)

(* 0x0005af26: lsl.w r4,r5,lr *)
(*     372518: lsl.w r4,r5,lr *)
| 0x5af26 => Some (4,
	Move (V_TEMP 0xad180) (BinOp OP_AND (Var R_LR) (Word 0xff 32)) $;
	Move (V_TEMP 0xac100) (BinOp OP_MINUS (Var (V_TEMP 0xad180)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac180) (BinOp OP_LSHIFT (Var R_R5) (Var (V_TEMP 0xac100))) $;
	Move (V_TEMP 0xac280) (BinOp OP_AND (Var (V_TEMP 0xac180)) (Word 0x80000000 32)) $;
	Move (V_TEMP 0xac300) (BinOp OP_EQ (Var (V_TEMP 0xad180)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac300)) (Var R_CF))) $;
	Move (V_TEMP 0xac400) (BinOp OP_NEQ (Var (V_TEMP 0xad180)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac480) (BinOp OP_NEQ (Var (V_TEMP 0xac280)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac400)) (Var (V_TEMP 0xac480)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xac380))) (Cast CAST_LOW 1 (Var (V_TEMP 0xac500)))))) $;
	Move R_R4 (BinOp OP_LSHIFT (Var R_R5) (Var (V_TEMP 0xad180))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R4) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R4) (Word 0x0 32)))
)

(* 0x0005af2a: orr.w r4,r4,r3 *)
(*     372522: orr.w r4,r4,r3 *)
| 0x5af2a => Some (4,
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_R4 (BinOp OP_OR (Var R_R4) (Var R_R3)) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_SHIFTCF))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_VF))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R4) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R4) (Word 0x0 32)))
)

(* 0x0005af2e: lsr.w r3,r5,r12 *)
(*     372526: lsr.w r3,r5,r12 *)
| 0x5af2e => Some (4,
	Move (V_TEMP 0xad380) (BinOp OP_AND (Var R_R12) (Word 0xff 32)) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0xad380)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0xad380)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0xad380)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R3 (BinOp OP_RSHIFT (Var R_R5) (Var (V_TEMP 0xad380))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005af32: str.w r4,[r0],#0x4 *)
(*     372530: str.w r4,[r0],#0x4 *)
| 0x5af32 => Some (4,
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 32 (Var R_R4)) LittleE 4)
)

(* 0x0005af36: cmp r2,#0x4 *)
(*     372534: cmp r2,#0x4 *)
| 0x5af36 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x4 32) (Var R_R2))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R2) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6d00) (BinOp OP_MINUS (Var R_R2) (Word 0x4 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005af38: bcs 0x0005af1e *)
(*     372536: bcs 0x0005af1e *)
| 0x5af38 => Some (2,
	Move (V_TEMP 0x93c00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93c00))) (
		Jmp (Word 0x5af1e 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005af3a: lsls.w r5,lr,#0x1c *)
(*     372538: lsls.w r5,lr,#0x1c *)
| 0x5af3a => Some (4,
	Move (V_TEMP 0x97d80) (Word 0x1c 32) $;
	Move (V_TEMP 0xac100) (BinOp OP_MINUS (Var (V_TEMP 0x97d80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac180) (BinOp OP_LSHIFT (Var R_LR) (Var (V_TEMP 0xac100))) $;
	Move (V_TEMP 0xac280) (BinOp OP_AND (Var (V_TEMP 0xac180)) (Word 0x80000000 32)) $;
	Move (V_TEMP 0xac300) (BinOp OP_EQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac300)) (Var R_CF))) $;
	Move (V_TEMP 0xac400) (BinOp OP_NEQ (Var (V_TEMP 0x97d80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac480) (BinOp OP_NEQ (Var (V_TEMP 0xac280)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac400)) (Var (V_TEMP 0xac480)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xac380))) (Cast CAST_LOW 1 (Var (V_TEMP 0xac500)))))) $;
	Move R_R5 (BinOp OP_LSHIFT (Var R_LR) (Var (V_TEMP 0x97d80))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R5) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R5) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF)))
)

(* 0x0005af3e: itt mi *)
(*     372542: itt mi *)
| 0x5af3e => Some (2,
	Move (V_TEMP 0x95f00) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005af40: strb.mi.w r3,[r0],#0x1 *)
(*     372544: strb.mi.w r3,[r0],#0x1 *)
| 0x5af40 => Some (4,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5af44 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x1 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R3) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005af44: lsr.mi r3,r3,#0x8 *)
(*     372548: lsr.mi r3,r3,#0x8 *)
| 0x5af44 => Some (2,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5af46 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xacd80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0xacd80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R3) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0xacd80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0xacd80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R3 (BinOp OP_RSHIFT (Var R_R3) (Word 0x8 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005af46: ittt cs *)
(*     372550: ittt cs *)
| 0x5af46 => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005af48: strb.cs.w r3,[r0],#0x1 *)
(*     372552: strb.cs.w r3,[r0],#0x1 *)
| 0x5af48 => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5af4c 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x1 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R3) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005af4c: lsr.cs r3,r3,#0x8 *)
(*     372556: lsr.cs r3,r3,#0x8 *)
| 0x5af4c => Some (2,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5af4e 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xacd80) (Word 0x8 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0xacd80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R3) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0xacd80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0xacd80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R3 (BinOp OP_RSHIFT (Var R_R3) (Word 0x8 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32)))
)

(* 0x0005af4e: strb.cs.w r3,[r0],#0x1 *)
(*     372558: strb.cs.w r3,[r0],#0x1 *)
| 0x5af4e => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5af52 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x1 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R3) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005af52: ldm.w sp,{r5,r6,r7,r8,r9,r10,r11} *)
(*     372562: ldm.w sp,{r5,r6,r7,r8,r9,r10,r11} *)
| 0x5af52 => Some (4,
	Move R_MULT_ADDR (Var R_SP) $;
	Move R_R5 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R6 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R7 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R8 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R9 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R10 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R11 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32))
)

(* 0x0005af56: lsls r2,r2,#0x1f *)
(*     372566: lsls r2,r2,#0x1f *)
| 0x5af56 => Some (2,
	Move (V_TEMP 0xac100) (BinOp OP_MINUS (Word 0x1f 32) (Word 0x1 32)) $;
	Move (V_TEMP 0xac180) (BinOp OP_LSHIFT (Var R_R2) (Var (V_TEMP 0xac100))) $;
	Move (V_TEMP 0xac280) (BinOp OP_AND (Var (V_TEMP 0xac180)) (Word 0x80000000 32)) $;
	Move (V_TEMP 0xac300) (BinOp OP_EQ (Word 0x1f 32) (Word 0x0 32)) $;
	Move (V_TEMP 0xac380) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac300)) (Var R_CF))) $;
	Move (V_TEMP 0xac400) (BinOp OP_NEQ (Word 0x1f 32) (Word 0x0 32)) $;
	Move (V_TEMP 0xac480) (BinOp OP_NEQ (Var (V_TEMP 0xac280)) (Word 0x0 32)) $;
	Move (V_TEMP 0xac500) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xac400)) (Var (V_TEMP 0xac480)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xac380))) (Cast CAST_LOW 1 (Var (V_TEMP 0xac500)))))) $;
	Move R_R2 (BinOp OP_LSHIFT (Var R_R2) (Word 0x1f 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R2) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R2) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF)))
)

(* 0x0005af58: it mi *)
(*     372568: it mi *)
| 0x5af58 => Some (2,
	Move (V_TEMP 0x95f00) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005af5a: ldrb.mi.w r2,[r1],#0x1 *)
(*     372570: ldrb.mi.w r2,[r1],#0x1 *)
| 0x5af5a => Some (4,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5af5e 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x1 32)) $;
	Move (V_TEMP 0xa9080) (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 1) $;
	Move R_R2 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xa9080)))
)

(* 0x0005af5e: itt cs *)
(*     372574: itt cs *)
| 0x5af5e => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005af60: ldrb.cs.w r3,[r1],#0x1 *)
(*     372576: ldrb.cs.w r3,[r1],#0x1 *)
| 0x5af60 => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5af64 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R1) $;
	Move R_R1 (BinOp OP_PLUS (Var R_R1) (Word 0x1 32)) $;
	Move (V_TEMP 0xa9080) (Load (Var V_MEM32) (Var (V_TEMP 0xa1c00)) LittleE 1) $;
	Move R_R3 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xa9080)))
)

(* 0x0005af64: ldrb.cs.w r12,[r1,#0x0] *)
(*     372580: ldrb.cs.w r12,[r1,#0x0] *)
| 0x5af64 => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5af68 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1a80) (BinOp OP_PLUS (Var R_R1) (Word 0x0 32)) $;
	Move (V_TEMP 0xa8f00) (Load (Var V_MEM32) (Var (V_TEMP 0xa1a80)) LittleE 1) $;
	Move R_R12 (Cast CAST_UNSIGNED 32 (Var (V_TEMP 0xa8f00)))
)

(* 0x0005af68: it mi *)
(*     372584: it mi *)
| 0x5af68 => Some (2,
	Move (V_TEMP 0x95f00) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005af6a: strb.mi.w r2,[r0],#0x1 *)
(*     372586: strb.mi.w r2,[r0],#0x1 *)
| 0x5af6a => Some (4,
	Move (V_TEMP 0x680) (BinOp OP_NEQ (Var R_NF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x680))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5af6e 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x1 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R2) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005af6e: itt cs *)
(*     372590: itt cs *)
| 0x5af6e => Some (2,
	Move (V_TEMP 0x95d00) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8)))
)

(* 0x0005af70: strb.cs.w r3,[r0],#0x1 *)
(*     372592: strb.cs.w r3,[r0],#0x1 *)
| 0x5af70 => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1300) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1300))) (
		Jmp (Word 0x5af74 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1c00) (Var R_R0) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R0) (Word 0x1 32)) $;
	Move (V_TEMP 0xd2a80) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R3) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1c00)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2a80))) LittleE 1)
)

(* 0x0005af74: strb.cs.w r12,[r0,#0x0] *)
(*     372596: strb.cs.w r12,[r0,#0x0] *)
| 0x5af74 => Some (4,
	Move (V_TEMP 0x480) (BinOp OP_NEQ (Var R_CF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	Move (V_TEMP 0x1380) (UnOp OP_NOT (Var (V_TEMP 0x480))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x1380))) (
		Jmp (Word 0x5af78 32)
	) (* else *) (
		Nop
	) $;
	Move (V_TEMP 0xa1a80) (BinOp OP_PLUS (Var R_R0) (Word 0x0 32)) $;
	Move (V_TEMP 0xd2980) (Cast CAST_LOW 8 (BinOp OP_RSHIFT (Var R_R12) (Word 0 32))) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa1a80)) (Cast CAST_UNSIGNED 8 (Var (V_TEMP 0xd2980))) LittleE 1)
)

(* 0x0005af78: add sp,#0x1c *)
(*     372600: add sp,#0x1c *)
| 0x5af78 => Some (2,
	Move (V_TEMP 0x97380) (Word 0x1c 32) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Var (V_TEMP 0x97380)))
)

(* 0x0005af7a: pop.w {r0,r4,lr} *)
(*     372602: pop.w {r0,r4,lr} *)
| 0x5af7a => Some (4,
	Move R_MULT_ADDR (Var R_SP) $;
	Move R_R0 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_R4 (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_LR (Load (Var V_MEM32) (Var R_MULT_ADDR) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_SP (Var R_MULT_ADDR)
)

(* 0x0005af7e: bx lr *)
(*     372606: bx lr *)
| 0x5af7e => Some (2,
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

Theorem welltyped: welltyped_prog arm7typctx memcpy_armv7.
Proof. Picinae_typecheck. Qed.
