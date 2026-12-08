(* Automatically generated with pcode2coq
arch: armv7
file: ld-musl-armhf.so.1
SHA256: 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
function: wcschr
*)

Require Import Picinae_armv7.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition wcschr_armv7 : program := fun _ a => match a with

(* 0x0005bffa: mov r3,r0 *)
(*     376826: mov r3,r0 *)
| 0x5bffa => Some (2,
	Move R_R3 (Var R_R0)
)

(* 0x0005bffc: cbz r1,0x0005c00c *)
(*     376828: cbz r1,0x0005c00c *)
| 0x5bffc => Some (2,
	Move (V_TEMP 0xa6380) (BinOp OP_EQ (Var R_R1) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xa6380))) (
		Jmp (Word 0x5c00c 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005bffe: ldr r2,[r3,#0x0] *)
(*     376830: ldr r2,[r3,#0x0] *)
| 0x5bffe => Some (2,
	Move (V_TEMP 0xa2680) (BinOp OP_PLUS (Var R_R3) (Word 0x0 32)) $;
	Move R_R2 (Load (Var V_MEM32) (Var (V_TEMP 0xa2680)) LittleE 4)
)

(* 0x0005c000: mov r0,r3 *)
(*     376832: mov r0,r3 *)
| 0x5c000 => Some (2,
	Move R_R0 (Var R_R3)
)

(* 0x0005c002: adds r3,#0x4 *)
(*     376834: adds r3,#0x4 *)
| 0x5c002 => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R3) (Word 0x4 32)) (Var R_R3))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R3) (Word 0x4 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R3) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R3) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x4 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R3 (BinOp OP_PLUS (Var R_R3) (Word 0x4 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R3) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R3) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005c004: cbz r2,0x0005c020 *)
(*     376836: cbz r2,0x0005c020 *)
| 0x5c004 => Some (2,
	Move (V_TEMP 0xa6380) (BinOp OP_EQ (Var R_R2) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xa6380))) (
		Jmp (Word 0x5c020 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005c006: cmp r2,r1 *)
(*     376838: cmp r2,r1 *)
| 0x5c006 => Some (2,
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

(* 0x0005c008: bne 0x0005bffe *)
(*     376840: bne 0x0005bffe *)
| 0x5c008 => Some (2,
	Move (V_TEMP 0x93b00) (BinOp OP_EQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93b00))) (
		Jmp (Word 0x5bffe 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005c00a: bx lr *)
(*     376842: bx lr *)
| 0x5c00a => Some (2,
	Move (V_TEMP 0x0) (BinOp OP_AND (Var R_LR) (Word 0x1 32)) $;
	Move R_T (Cast CAST_LOW 1 (BinOp OP_NEQ (Var (V_TEMP 0x0)) (Word 0x0 32))) $;
	Move R_T (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_T))) $;
	Nop (* Unmodeled Op: CALLOTHER *) $;
	Move R_PC (BinOp OP_AND (Var R_LR) (Word 0xfffffffe 32)) $;
	Jmp (Var R_PC)
)

(* 0x0005c00c: push {lr} *)
(*     376844: push {lr} *)
| 0x5c00c => Some (2,
	Move R_MULT_ADDR (Var R_SP) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_LR)) LittleE 4) $;
	Move R_SP (Var R_MULT_ADDR)
)

(* 0x0005c00e: sub sp,#0xc *)
(*     376846: sub sp,#0xc *)
| 0x5c00e => Some (2,
	Move (V_TEMP 0x97380) (Word 0xc 32) $;
	Move R_SP (BinOp OP_MINUS (Var R_SP) (Var (V_TEMP 0x97380)))
)

(* 0x0005c010: str r0,[sp,#0x4] *)
(*     376848: str r0,[sp,#0x4] *)
| 0x5c010 => Some (2,
	Move (V_TEMP 0xa2b00) (BinOp OP_PLUS (Var R_SP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var (V_TEMP 0xa2b00)) (Cast CAST_UNSIGNED 32 (Var R_R0)) LittleE 4)
)

(* 0x0005c012: bl 0x0005c0c2 *)
(*     376850: bl 0x0005c0c2 *)
| 0x5c012 => Some (4,
	Move R_LR (BinOp OP_OR (Word 0x5c016 32) (Word 0x1 32)) $;
	Move R_T (Cast CAST_LOW 1 (Word 0x1 8)) $;
	Move R_T (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_T))) $;
	Nop (* Unmodeled Op: CALLOTHER *) $;
	Jmp (Word 0x5c0c2 32)
)

(* 0x0005c016: ldr r3,[sp,#0x4] *)
(*     376854: ldr r3,[sp,#0x4] *)
| 0x5c016 => Some (2,
	Move (V_TEMP 0xa2b00) (BinOp OP_PLUS (Var R_SP) (Word 0x4 32)) $;
	Move R_R3 (Load (Var V_MEM32) (Var (V_TEMP 0xa2b00)) LittleE 4)
)

(* 0x0005c018: add.w r0,r3,r0, lsl #0x2 *)
(*     376856: add.w r0,r3,r0, lsl #0x2 *)
| 0x5c018 => Some (4,
	Move (V_TEMP 0x97f80) (BinOp OP_MINUS (Word 0x20 32) (Word 0x2 32)) $;
	Move (V_TEMP 0x98000) (BinOp OP_RSHIFT (Var R_R0) (Var (V_TEMP 0x97f80))) $;
	Move (V_TEMP 0x98100) (BinOp OP_AND (Var (V_TEMP 0x98000)) (Word 0x1 32)) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (BinOp OP_RSHIFT (Var (V_TEMP 0x98100)) (Word 0 32))) $;
	Move (V_TEMP 0x98280) (BinOp OP_LSHIFT (Var R_R0) (Word 0x2 32)) $;
	Move (V_TEMP 0xa3c00) (Var (V_TEMP 0x98280)) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R3) (Var (V_TEMP 0xa3c00))) (Var R_R3))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R3) (Var (V_TEMP 0xa3c00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R3) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R3) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xa3c00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R0 (BinOp OP_PLUS (Var R_R3) (Var (V_TEMP 0xa3c00))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R0) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R0) (Word 0x0 32)))
)

(* 0x0005c01c: add sp,#0xc *)
(*     376860: add sp,#0xc *)
| 0x5c01c => Some (2,
	Move (V_TEMP 0x97380) (Word 0xc 32) $;
	Move R_SP (BinOp OP_PLUS (Var R_SP) (Var (V_TEMP 0x97380)))
)

(* 0x0005c01e: pop {pc} *)
(*     376862: pop {pc} *)
| 0x5c01e => Some (2,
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

(* 0x0005c020: mov r0,r2 *)
(*     376864: mov r0,r2 *)
| 0x5c020 => Some (2,
	Move R_R0 (Var R_R2)
)

(* 0x0005c022: bx lr *)
(*     376866: bx lr *)
| 0x5c022 => Some (2,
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

Theorem welltyped: welltyped_prog arm7typctx wcschr_armv7.
Proof. Picinae_typecheck. Qed.
