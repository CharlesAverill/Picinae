(* Automatically generated with pcode2coq
arch: armv7
file: ld-musl-armhf.so.1
SHA256: 30ad527c462b535e1b83932f70f1b6f3b00d999f95683fc1c3a877d0ac8e779e
function: bsearch
*)

Require Import Picinae_armv7.
Require Import NArith.
Require Import Picinae_numbers.
Require Import Lia.
Open Scope N.

Definition bsearch_armv7 : program := fun _ a => match a with

(* 0x0005a57c: push {r4,r5,r6,r7,r8,r9,r10,lr} *)
(*     370044: push {r4,r5,r6,r7,r8,r9,r10,lr} *)
| 0x5a57c => Some (4,
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_SP) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_LR)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R10)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R9)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R8)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R7)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R6)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R5)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move V_MEM32 (Store (Var V_MEM32) (Var R_MULT_ADDR) (Cast CAST_UNSIGNED 32 (Var R_R4)) LittleE 4) $;
	Move R_MULT_ADDR (BinOp OP_MINUS (Var R_MULT_ADDR) (Word 0x4 32)) $;
	Move R_SP (BinOp OP_PLUS (Var R_MULT_ADDR) (Word 0x4 32))
)

(* 0x0005a580: ldr.w r8,[sp,#0x20] *)
(*     370048: ldr.w r8,[sp,#0x20] *)
| 0x5a580 => Some (4,
	Move (V_TEMP 0xa1a80) (BinOp OP_PLUS (Var R_SP) (Word 0x20 32)) $;
	Move R_R8 (Load (Var V_MEM32) (Var (V_TEMP 0xa1a80)) LittleE 4)
)

(* 0x0005a584: mov r9,r0 *)
(*     370052: mov r9,r0 *)
| 0x5a584 => Some (2,
	Move R_R9 (Var R_R0)
)

(* 0x0005a586: mov r7,r3 *)
(*     370054: mov r7,r3 *)
| 0x5a586 => Some (2,
	Move R_R7 (Var R_R3)
)

(* 0x0005a588: mov r6,r1 *)
(*     370056: mov r6,r1 *)
| 0x5a588 => Some (2,
	Move R_R6 (Var R_R1)
)

(* 0x0005a58a: mov r4,r2 *)
(*     370058: mov r4,r2 *)
| 0x5a58a => Some (2,
	Move R_R4 (Var R_R2)
)

(* 0x0005a58c: b 0x0005a590 *)
(*     370060: b 0x0005a590 *)
| 0x5a58c => Some (2,
	Jmp (Word 0x5a590 32)
)

(* 0x0005a58e: mov r4,r5 *)
(*     370062: mov r4,r5 *)
| 0x5a58e => Some (2,
	Move R_R4 (Var R_R5)
)

(* 0x0005a590: lsrs r5,r4,#0x1 *)
(*     370064: lsrs r5,r4,#0x1 *)
| 0x5a590 => Some (2,
	Move (V_TEMP 0xacd80) (Word 0x1 32) $;
	Move (V_TEMP 0xac800) (BinOp OP_MINUS (Var (V_TEMP 0xacd80)) (Word 0x1 32)) $;
	Move (V_TEMP 0xac880) (BinOp OP_RSHIFT (Var R_R4) (Var (V_TEMP 0xac800))) $;
	Move (V_TEMP 0xac980) (BinOp OP_AND (Var (V_TEMP 0xac880)) (Word 0x1 32)) $;
	Move (V_TEMP 0xaca00) (BinOp OP_EQ (Var (V_TEMP 0xacd80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xaca80) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xaca00)) (Var R_CF))) $;
	Move (V_TEMP 0xacb00) (BinOp OP_NEQ (Var (V_TEMP 0xacd80)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacb80) (BinOp OP_NEQ (Var (V_TEMP 0xac980)) (Word 0x0 32)) $;
	Move (V_TEMP 0xacc00) (Cast CAST_UNSIGNED 8 (BinOp OP_AND (Var (V_TEMP 0xacb00)) (Var (V_TEMP 0xacb80)))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (BinOp OP_OR (Cast CAST_LOW 1 (Var (V_TEMP 0xaca80))) (Cast CAST_LOW 1 (Var (V_TEMP 0xacc00)))))) $;
	Move R_R5 (BinOp OP_RSHIFT (Var R_R4) (Word 0x1 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R5) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R5) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF)))
)

(* 0x0005a592: cbz r4,0x0005a5b0 *)
(*     370066: cbz r4,0x0005a5b0 *)
| 0x5a592 => Some (2,
	Move (V_TEMP 0xa6380) (BinOp OP_EQ (Var R_R4) (Word 0x0 32)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0xa6380))) (
		Jmp (Word 0x5a5b0 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005a594: mla r10,r7,r5,r6 *)
(*     370068: mla r10,r7,r5,r6 *)
| 0x5a594 => Some (4,
	Move (V_TEMP 0xb1580) (BinOp OP_TIMES (Var R_R7) (Var R_R5)) $;
	Move R_R10 (BinOp OP_PLUS (Var (V_TEMP 0xb1580)) (Var R_R6))
)

(* 0x0005a598: mov r0,r9 *)
(*     370072: mov r0,r9 *)
| 0x5a598 => Some (2,
	Move R_R0 (Var R_R9)
)

(* 0x0005a59a: mov r1,r10 *)
(*     370074: mov r1,r10 *)
| 0x5a59a => Some (2,
	Move R_R1 (Var R_R10)
)

(* 0x0005a59c: blx r8 *)
(*     370076: blx r8 *)
| 0x5a59c => Some (2,
	Move (V_TEMP 0x0) (BinOp OP_AND (Var R_R8) (Word 0x1 32)) $;
	Move R_T (Cast CAST_LOW 1 (BinOp OP_NEQ (Var (V_TEMP 0x0)) (Word 0x0 32))) $;
	Move R_T (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_T))) $;
	Nop (* Unmodeled Op: CALLOTHER *) $;
	Move R_PC (BinOp OP_AND (Var R_R8) (Word 0xfffffffe 32)) $;
	Move R_LR (BinOp OP_OR (Word 0x5a59e 32) (Word 0x1 32)) $;
	Jmp (Var R_PC)
)

(* 0x0005a59e: cmp r0,#0x0 *)
(*     370078: cmp r0,#0x0 *)
| 0x5a59e => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Word 0x0 32) (Var R_R0))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R0) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R0) (Word 0x0 32)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R0) (Word 0x0 32)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Word 0x0 32) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move (V_TEMP 0xa6d00) (BinOp OP_MINUS (Var R_R0) (Word 0x0 32)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var (V_TEMP 0xa6d00)) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005a5a0: add.w r4,r4,#0xffffffff *)
(*     370080: add.w r4,r4,#0xffffffff *)
| 0x5a5a0 => Some (4,
	Move (V_TEMP 0x97900) (Word 0xffffffff 32) $;
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R4) (Var (V_TEMP 0x97900))) (Var R_R4))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R4) (Var (V_TEMP 0x97900))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R4) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R4) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0x97900)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R4 (BinOp OP_PLUS (Var R_R4) (Var (V_TEMP 0x97900))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R4) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R4) (Word 0x0 32)))
)

(* 0x0005a5a4: blt 0x0005a58e *)
(*     370084: blt 0x0005a58e *)
| 0x5a5a4 => Some (2,
	Move (V_TEMP 0x94600) (BinOp OP_NEQ (Var R_NF) (Var R_VF)) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x94600))) (
		Jmp (Word 0x5a58e 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005a5a6: beq 0x0005a5b2 *)
(*     370086: beq 0x0005a5b2 *)
| 0x5a5a6 => Some (2,
	Move (V_TEMP 0x93a00) (BinOp OP_NEQ (Var R_ZF) (Cast CAST_LOW 1 (Word 0x0 8))) $;
	If (Cast CAST_LOW 1 (Var (V_TEMP 0x93a00))) (
		Jmp (Word 0x5a5b2 32)
	) (* else *) (
		Nop
	)
)

(* 0x0005a5a8: add.w r6,r10,r7 *)
(*     370088: add.w r6,r10,r7 *)
| 0x5a5a8 => Some (4,
	Move R_SHIFTCF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_CF))) $;
	Move (V_TEMP 0xa3c00) (Var R_R7) $;
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LT (BinOp OP_PLUS (Var R_R10) (Var (V_TEMP 0xa3c00))) (Var R_R10))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_PLUS (Var R_R10) (Var (V_TEMP 0xa3c00))) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R10) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R10) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var (V_TEMP 0xa3c00)) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R6 (BinOp OP_PLUS (Var R_R10) (Var (V_TEMP 0xa3c00))) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R6) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R6) (Word 0x0 32)))
)

(* 0x0005a5ac: subs r4,r4,r5 *)
(*     370092: subs r4,r4,r5 *)
| 0x5a5ac => Some (2,
	Move R_TMPCF (Cast CAST_LOW 1 (BinOp OP_LE (Var R_R5) (Var R_R4))) $;
	Move R_TMPVF (Cast CAST_LOW 1 (Cast CAST_LOW 8 (BinOp OP_AND (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R4) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R4) (Var R_R5)) (Word 31 32)) (Word 1 32))) (BinOp OP_XOR (BinOp OP_XOR (BinOp OP_AND (BinOp OP_RSHIFT (BinOp OP_MINUS (Var R_R4) (Var R_R5)) (Word 31 32)) (Word 1 32)) (BinOp OP_AND (BinOp OP_RSHIFT (Var R_R5) (Word 31 32)) (Word 1 32))) (Word 1 32))))) $;
	Move R_R4 (BinOp OP_MINUS (Var R_R4) (Var R_R5)) $;
	Move R_TMPNF (Cast CAST_LOW 1 (BinOp OP_SLT (Var R_R4) (Word 0x0 32))) $;
	Move R_TMPZF (Cast CAST_LOW 1 (BinOp OP_EQ (Var R_R4) (Word 0x0 32))) $;
	Move R_CF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPCF))) $;
	Move R_ZF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPZF))) $;
	Move R_NF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPNF))) $;
	Move R_VF (Cast CAST_LOW 1 (Cast CAST_UNSIGNED 8 (Var R_TMPVF)))
)

(* 0x0005a5ae: b 0x0005a590 *)
(*     370094: b 0x0005a590 *)
| 0x5a5ae => Some (2,
	Jmp (Word 0x5a590 32)
)

(* 0x0005a5b0: mov r10,r4 *)
(*     370096: mov r10,r4 *)
| 0x5a5b0 => Some (2,
	Move R_R10 (Var R_R4)
)

(* 0x0005a5b2: mov r0,r10 *)
(*     370098: mov r0,r10 *)
| 0x5a5b2 => Some (2,
	Move R_R0 (Var R_R10)
)

(* 0x0005a5b4: pop.w {r4,r5,r6,r7,r8,r9,r10,pc} *)
(*     370100: pop.w {r4,r5,r6,r7,r8,r9,r10,pc} *)
| 0x5a5b4 => Some (4,
	Move R_MULT_ADDR (Var R_SP) $;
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

| _ => None
end.

(* * * * * * * * * * * * * * * * * * * * * * * * * * * * * *
 *                                                         *
 *                  Well-typed Theorem                     *
 *                                                         *
 * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *)

Theorem welltyped: welltyped_prog arm7typctx bsearch_armv7.
Proof. Picinae_typecheck. Qed.
