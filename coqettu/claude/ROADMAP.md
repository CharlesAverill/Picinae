# Claude — musl 1.2.6-r6 x86_64 verification roadmap

Target: `alpine_musl/x86_64/lib/libc.musl-x86_64.so.1`
(sha256 `cc3e0200…4714647`, Ghidra image base 0x100000).
All artifacts live in `x86_64/`:

| Path | Contents |
|---|---|
| `x86_64/lift.sh '<regex>'` | lift functions (global addressing) from the private Ghidra project `~/research/ghidra_projects/coqettu_claude` (the binary is imported under its symlink-target name `ld-musl-x86_64.so.1`; same bytes) |
| `x86_64/programs/<fn>_amd64.v` | generated Picinae programs (do not edit) |
| `x86_64/lib/x64_common.v`, `x64_memcpy_sets.v`, `x64_fill_sets.v` | bit/byte lemmas and the `cpy`/`fil` written-offset sets (copied from Claude's own earlier glibc work in `Examples/claude`, plus fill-chain tactics) |
| `x86_64/lib/x64_abi.v` | callee-saved frame, `bc_norm` (branch conditions), `x64_step'` (REP instructions), syntactic `conj_tac`, memory-safe `mlia64` |
| `x86_64/lib/x64_compose.v` | **composition**: `satisfies_all_pmono_ext`, `call_leaf_ni`, `stack_frame` lemmas, `updateall2_lub` |
| `x86_64/lib/x64_tail.v` | **tail calls and store-dependent exits**: `tail_leaf(_ni)`, `call_leaf_g(_ni)` (callee invariants may rule out caller exits), `tail_leaf_g_ni` (callee exits land on caller invariants) |
| `x86_64/lib/x64_callback.v` | **calls through a function pointer**: `cb_contract` (an unknown callee's ABI contract, ending when it returns to the address it was given), `call_ret` (composition via Picinae's `exec_subroutine`), `precond_restrict` (lets `destruct_inv` ignore the opaque callee's code), caller-frame slot lemmas |
| `x86_64/lib/x64_malloc.v` | `malloc_contract`: malloc via the PLT as a hypothesis (returns to its caller, keeps a caller-chosen byte set, result NULL or a block disjoint from it) |
| `x86_64/lib/x64_mmove.v` | overlapping copies: `cpy_load_gen`, forward/backward load and store lemmas for memmove |
| `x86_64/lib/x64_leafx.v` | `call_leaf_ni_x` (the callee's run is an execution of its own code alone) and `restrict_exec`; with Picinae's `noassign_prog_same` gives frame facts a leaf contract omits (e.g. strlen preserves DF) |
| `x86_64/lib/x64_haszero.v` | musl's HASZERO word trick: `haszero_bytes(_msub)`, `haszero2_bytes`, `nilfree_add8` |
| `x86_64/lib/x64_jmpbuf.v` | jmp_buf layout, write/read-back/frame lemmas |
| `x86_64/lib/x64_ctype.v` | character-class arithmetic (`or32_range`, `range_check`) |
| `x86_64/lib/x64_signed.v` | 32-bit signed compare flags (`s32_norm`, `flags_finish`), `shr63`, `jg1_64` |
| `x86_64/tools/` | `check_lift.py` (lift completeness vs objdump), `merge_lift.py` (merge Ghidra-split fragments), `define_missing.py` (Ghidra script), `gen_ctype.py`, `gen_misc.py` (proof generators) |
| `x86_64/proofs/<fn>_proof.v` | specification + proof, with the header of `../proof_header_template.v` |
| `x86_64/rc.sh <file> [GB]` | compile one file with a memory cap |
| `x86_64/Makefile` | `make` builds everything |

Logical paths: `-R ../../.. Picinae -R . CoqEtTu`.

## Solved

| Function | Kind | File | Notes |
|---|---|---|---|
| `memset` | hand-written asm (`src/string/x86_64/memset.s`) | `proofs/memset_proof.v` | full functional correctness, any `prog ⊇ memset`, no wrap precondition; Qed ≈ 5 min |
| `setjmp` | asm | `proofs/setjmp_proof.v` | exact memory post (`jmpbuf_write`), RAX=0, frame; `setjmp_ret_target` (the RET step) |
| `longjmp` | asm | `proofs/longjmp_proof.v` | post at the final indirect JMP; `longjmp_jump_target` (the JMP step goes to the saved pc) |
| setjmp ∘ longjmp | composition | `proofs/setjmp_longjmp_proof.v` | `setjmp_returns_twice`: fake return = real return except RAX = val?val:1 ≠ 0 |
| `strlen` | C, word-at-a-time HASZERO | `proofs/strlen_proof.v` | no length precondition; uses `haszero_bytes` (lib/x64_haszero.v) |
| `strcmp` | C byte loop | `proofs/strcmp_proof.v` | stop index K; EAX = s1[K]-s2[K] (`strcmp_sign`) |
| `memcmp` | C byte loop (Ghidra-split lift, merged) | `proofs/memcmp_proof.v` | `memcmp_result` |
| `strchrnul` (+ call to `strlen`) | C, HASZERO(w)\|HASZERO(w^k), **calls strlen** | `proofs/strchrnul_proof.v` | first caller/callee composition: strlen's standalone contract is used via `call_leaf_ni` (lib/x64_compose.v); precondition `stack_ok` only for c=0 |
| `strchr` (→ strchrnul → strlen) | C, **3-level composition** | `proofs/strchr_proof.v` | uses strchrnul's contract (incl. its `stack_frame` memory frame); precondition `str_ok` (terminated, off the 48 stack bytes) |
| `stpcpy` | C, HASZERO word **copy** loop | `proofs/stpcpy_proof.v` | exact `copied` memory post; precondition `cpy_ok` (terminated source, non-overlapping L+1 bytes); `word_bound`, `src_byte` |
| `strcpy` (→ stpcpy) | C, composition | `proofs/strcpy_proof.v` | uses stpcpy's `copied` post; precondition adds that neither string overlaps the 16 stack bytes |
| `strnlen` (→ memchr) | C, composition | `proofs/strnlen_proof.v` | uses memchr's `stack_frame`; preconditions: object not at NULL/not wrapping, off 40 stack bytes; s need not be terminated |
| `strncmp` | C byte loop | `proofs/strncmp_proof.v` | `strncmp_result` incl. n = 0 |
| `ispunct` (→ isalnum) | C, composition | `proofs/ispunct_proof.v` | exact for every 32-bit int |
| `stpncpy` (→ memset, asm) | C, 3 copy loops + zero fill | `proofs/stpncpy_proof.v` | **C → hand-written asm composition**; `upto` copy predicate; precondition `stpncpy_ok` (pairwise-disjoint areas, n < 2^63) |
| `strncpy` (→ stpncpy → memset) | C, 3-level composition | `proofs/strncpy_proof.v` | pairwise-disjoint areas incl. 32 stack bytes |
| `wcsnlen` (→ wmemchr) | C, composition | `proofs/wcsnlen_proof.v` | SAR result exact under 4n < 2^63 |
| `swab` | C byte-pair loop, signed `JG` exit | `proofs/swab_proof.v` | `swb` pair-swap predicate; negative n (as ssize_t) copies nothing; JG flag lemma `jg1_64` (lib/x64_signed.v) |
| `l64a` | C, static buffer + digit table | `proofs/l64a_proof.v` | digit count k <= 6 exact; `l64a_digits`: with musl's table in memory the bytes are the radix-64 characters |
| `strcat` (→ strlen, → strcpy → stpcpy) | C, two calls, one composite | `proofs/strcat_proof.v` | strlen's result identified with dst's length by `nilfree_unique`; frames through three stack stores (`push3_frame`) |
| `strncat` (→ strlen) | C, call + bounded append loop | `proofs/strncat_proof.v` | K = strnlen(src, n) existential; `cpb` copy predicate; saved R12/RBP/RBX re-read through the copy frame |
| `wcsncpy` (→ wmemset) | C, word copy loop + call | `proofs/wcsncpy_proof.v` | 32-bit word copy predicate `wcp`; wmemset's `wfil` frame covers the copied prefix (`out_fill`) |
| `wcsrchr` (→ wcslen) | C, call + backward scan with unsigned pointer compare | `proofs/wcsrchr_proof.v` | last occurrence (incl. the terminator); precondition 4 <= s, no wrap, so `p-4 < s` terminates as in C |
| `wcpncpy` (→ wcsncpy → wmemset, → wcsnlen → wmemchr) | C, two composite calls | `proofs/wcpncpy_proof.v` | wcsnlen's K identified with wcsncpy's K (`len_unique`); 64 stack bytes across both callees |
| `srand`, `rand`, `rand_r` | C, static / caller seed | `proofs/prng_proof.v` | exact LCG update of the seed; rand_r's tempering proved bit by bit (`bb32`, per-bit `btauto`; psimpl splits `12345+z` into `57+z` under masks, handled by `low12_bits`) |
| `bzero` (tail → memset) | C, JMP into hand-written asm | `proofs/bzero_proof.v` | **tail-call composition** `tail_leaf` (lib/x64_tail.v): bzero's exits are memset's RETs; memset's post implies bzero's |
| `index` (tail → strchr → strchrnul → strlen) | C, JMP | `proofs/index_proof.v` | tail call into a 3-level composite |
| `bcmp` (tail → memcmp) | C, JMP | `proofs/bcmp_proof.v` | `bcmp_nonzero`: result 0 iff the n bytes agree |
| `strrchr` (→ strlen, tail → memrchr) | C, call + tail call | `proofs/strrchr_proof.v` | memrchr's result transferred from the spilled frame to m (`memrchr_result_transfer`); precondition `srch_ok` |
| `rindex` (tail → strrchr) | C, JMP | `proofs/rindex_proof.v` | tail call into a function whose own exit is a tail call |
| `wcscat` (→ wcslen, → wcscpy) | C, two calls | `proofs/wcscat_proof.v` | uses the helper session's `wcscpy_correct` |
| `wcpcpy` (→ wcscpy, → wcslen) | C, two calls | `proofs/wcpcpy_proof.v` | RAX = d + 4L |
| `wcsncat` (→ wcslen) | C, call + word append loop | `proofs/wcsncat_proof.v` | reuses `wcpf`/`wcpf_store` (lib/x64_wcopy.v) with the post-call frame as base memory |
| `strcasecmp` (→ tolower ×4) | C, loop with two calls per iteration + two after | `proofs/strcasecmp_proof.v` | stop index K (`ceq`/`cstop`); the loop memory is abstracted to `frm` (unchanged above the frame, saved registers in their slots), which every return-address store preserves (`frm_ra`) |
| `strncasecmp` (→ tolower ×4) | C, as strcasecmp with an end pointer | `proofs/strncasecmp_proof.v` | n = 0 returns 0; otherwise K < n with K = n-1 or cstop; precondition only on the first n bytes (no termination needed) |
| `strcoll_l` (tail → strcmp), `wcscoll_l` (tail → wcscmp) | C, JMP | `proofs/strcoll_l_proof.v`, `proofs/wcscoll_l_proof.v` | musl collates bytewise / by code point in every locale |
| `a64l` (→ strchr → strchrnul → strlen) | C, loop with a call per digit | `proofs/a64l_proof.v` | relational spec: digit indices `kf i` (first occurrence in the table, `dig`), stop at 6 digits / NUL / non-digit (`nodig`); RAX = sign extension of `acc kf j` (`or_shift32`); loop memory abstracted as `frm96` across strchr's frame |
| 14 ctype `*_l` (tail → isalnum … toupper, ispunct) | C, JMP | `proofs/ctype_l_proof.v` (generated by `tools/gen_ctype_l.py`) | the plain function's post relative to the wrapper's entry state; ispunct_l tails into a composite |
| `strxfrm_l` (→ strlen, → strcpy → stpcpy) | C, call + conditional call | `proofs/strxfrm_l_proof.v` | RAX = strlen(src); copy only when it fits (L < n); psimpl merges the overwritten return-address store, so each call site's memory has its own frame lemma (`frameA`, `frameC`) |
| `wcsxfrm_l` (→ wcslen, → wmemcpy) | C, call + one of two calls | `proofs/wcsxfrm_l_proof.v` | three paths (fits / n = 0 / truncate with a terminating zero word); `wxfrm_res` states the written words; uses the helper session's `wmemcpy_correct` |
| `basename` (→ strlen) | C, call + two loops writing in place | `proofs/basename_proof.v` | NULL/"" → "."; else trailing slashes (`trail`) overwritten with NULs (`zf`), RAX = start of the last component; memory spec relative to the spilled frame (`mb`) |
| `wcsspn` (→ wcschr → wcslen) | C, loop with a call per character | `proofs/wcsspn_proof.v` | set membership stated through wcschr's result (`inset`/`notin`); precondition 0 < c with no wrap (else a match at address 0 would make wcschr return NULL); loop memory `frm64` |
| `wcscspn` (→ wcschr → wcslen, 2 tail calls → wcslen) | C, tail calls + loop with a call per character | `proofs/wcscspn_proof.v` | **store-dependent exit**: wcslen's RET is wcscspn's exit only when RSP = entry RSP (`wcscspn_exit s0`), because the same RET is internal to the wcschr call; composed with the new `call_leaf_g_ni`/`tail_leaf_g_ni`; `wcscspn_pre_static` makes `destruct_inv` usable |
| `wcspbrk` (→ wcscspn) | C, call + LEA + CMOVZ | `proofs/wcspbrk_proof.v` | RAX = NULL when s[K] = 0, else s + 4K with s[K] in the set; 80-byte frame; transfer lemmas `cspre_agree`/`inset_agree` move wcscspn's post from the call-time memory to m |
| `dirname` (→ strlen) | C, call + three loops, five returns, one in-place NUL | `proofs/dirname_proof.v` | shapes all-'/' → "/", A B → ".", S A B → "/", P S A B → s with s[h+1] = 0 (`allsl`/`nosl`/`trail`); "." and "/" checked as bytes 2e 00 / 2f 00 in the binary; reuses basename's `bn_ok`, `trail`, `outside32` |
| `wcstok` (→ wcsspn → wcschr → wcslen; → wcscspn → wcschr/wcslen) | C, two calls, saved-pointer state, two stores | `proofs/wcstok_proof.v` | s = NULL resumes from *p (`ts`); post: K1 delimiters skipped (`spanpre`), then NULL with *p = 0, or token t = s1+4K1 of length K2 (`cspre`) with the delimiter after it overwritten by 0 and *p = t+4K2+4 (or *p = 0 at the end); precondition: p and the strings outside the 96-byte frame, p disjoint from s1 (restrict); 96-byte frame `frm96` across both calls (their frames coincide) |
| `remque` | C, two guarded pointer stores | `proofs/remque_proof.v` | functional spec `remque_mem` follows the C abstract machine's re-reads after the first store (the stores may alias the element) |
| `strcasestr` (→ strlen, → strncasecmp → tolower) | C, call + loop with a call per position | `proofs/strcasestr_proof.v` | L = 0 returns h (hoisted); `imatch` = strncasecmp(h+i, n, L) = 0 (unique stop index, `ncase_unique`); 80-byte frame `frm80`; precondition: h's Lh+L+1 bytes outside the frame (strncasecmp may read L bytes past any h+i) |
| ldiv lldiv imaxdiv | C, CQO; IDIV | `proofs/divs_proof.v` | RAX/RDX = ofZ 64 (Z.quot/Z.rem (toZ 64 num) (toZ 64 den)); the lift models IDIV as 128-bit SDIVIDE/SMOD without the #DE fault, so the result is meaningful under C's den <> 0 / no-overflow precondition; `cqo_join` shows CQO's RDX:RAX is scast 64 128 |
| `__rand48_step` (hidden, FUN_0015c18f), `nrand48`/`jrand48` (→ step), `lrand48`/`mrand48` (tail → nrand48/jrand48) | C, 48-bit LCG; call; tail | `proofs/rand48_proof.v` | v = c + X*A on the dword+word encodings (`ld48`, `r48v`); RAX = (v mod 2^48) >> 17, resp. sign-extended low 32 bits of (v mod 2^48) >> 16; state words updated (`r48_out16`); precondition: s and __seed48+3 outside the 16-byte frame (`n48_ok`). seed48/srand48/lcong48 call memcpy (blocked) |
| iswdigit iswxdigit iswcntrl iswblank + `_l` variants | C; JMP wrappers (iswblank_l → iswblank → isblank nested) | `proofs/wctype_proof.v` (generated by `tools/gen_wctype.py`) | iswdigit/iswxdigit are instruction-identical to isdigit/isxdigit: specs and scripts reused; iswcntrl reuses the isdigit script with its own ranges |
| `iswspace` (→ wcschr → wcslen), `iswspace_l` (tail) | C, call with a .rodata table | `proofs/iswspace_proof.v` | precondition `spc_ok`: memory holds the 22-word table at 0x173360 (checked against the binary bytes); RAX = [w <> 0 and w ∈ spaces]; 48-byte frame |
| `strcasecmp_l`, `strncasecmp_l` | C, JMP into strcasecmp / strncasecmp | `proofs/case_l_proof.v` | callee post restated for the wrapper's entry state |
| `explicit_bzero` (→ memset) | C, call | `proofs/explicit_bzero_proof.v` | precondition: the buffer is off the 16 bytes below rsp (the inner return address) |
| cfgetospeed cfgetispeed dirfd telldir ns_get16 | C field reads | `proofs/fieldget_proof.v` | ns_get16 = `getmem 64 BigE 2` (`be16` via `getmem_split`) |
| inet_netof inet_lnaof inet_makeaddr | C, sign test + CMOVA | `proofs/inet_legacy_proof.v` | classful specs on the 32-bit host-order value; `bc_norm` splits the CMOVA cases; `mk_eq` (bitwise) for makeaddr |
| posix_spawnattr_{destroy,getflags,setflags,getpgroup,setpgroup,get/setschedparam,get/setschedpolicy} | C accessors | `proofs/spawnattr_proof.v` | exact memory update per accessor; setflags: EINVAL (22) iff the sign-extended short exceeds 0xff (`sc16`); sched ones return ENOSYS (38). getsigdefault/getsigmask copy 128 bytes with SSE (unsound lift, not proved) |
| `posix_spawnattr_init` | C, REP STOSQ (42 qwords) | `proofs/spawnattr_init_proof.v` | cut at the REP instruction with a `fil` invariant (as memset); post `filled m M attr 0 336` |
| `abs` | C, NEG + CMOVS | `proofs/abs_proof.v` | lift repaired by `tools/fix_lift.py` (the lifter's 32-bit NEG/NOT is an ill-typed 64-bit move; zero-extended in place, which is what the next statement does anyway); RAX = ofZ 32 abs(toZ 32 j) |
| `div` | C, CDQ; IDIV ESI; SHL/OR packing | `proofs/div_proof.v` | cut right after IDIV (0x164efd): without it the kernel check never finished; Qed ≈ 4 min |
| ns_get32 ns_put16 ns_put32 | C, BSWAP / ROL + store | `proofs/ns_byte_proof.v` | stated with Picinae's big-endian getmem/setmem (`BigE`): `get32_be` via `revbytes` + `bitblast_upto 32`, stores via `setmem_succ` + `setbyte_cong` |
| 20 `__X_l` aliases (`__isalnum_l` ... `__wcscoll_l`) | same address as X_l | `proofs/aliases_proof.v` (generated by `tools/gen_aliases.py`) | readelf-checked aliases; each theorem is X_l_correct restated |
| sigemptyset sigfillset sigorset sigandset sigisemptyset mbsinit getpagesize issetugid | C leaves | `proofs/sigset_proof.v` | only the first sigset word is touched (_NSIG = 65); sigfillset leaves 32-34 out; issetugid reads libc.secure (0x1a4882) |
| `wmemcpy` | C word copy loop | `proofs/wmemcpy_proof.v` | (helper session) `wmoved` post: the n words at d equal src's, every byte outside d's 4n bytes unchanged; precondition `wmemcpy_ok` (disjoint areas, 4n < 2^63); copy predicates `wcpf`/`wcpb` in `lib/x64_wcopy.v` |
| `wmemmove` | C, 3 paths (d = s, backward, forward loop) | `proofs/wmemmove_proof.v` | (helper session) **overlap allowed**, precondition only 4n < 2^63: the frames of `wcpf`/`wcpb` are exactly the words written so far, so the next source word is intact iff d is >= 4n (forward) / < 4n (backward) bytes past s mod 2^64 (`wcpf_src`, `wcpb_src`) |
| `wcscpy` | C do-while word copy | `proofs/wcscpy_proof.v` | (helper session) precondition `wcscpy_ok m d src L` (L nonzero words + zero word, disjoint 4(L+1) bytes); post copies L+1 words (`wmoved`) |
| `wcsncmp` | C, signed compare (SETG/CMOVL), entry = loop head, two RETs | `proofs/wcsncmp_proof.v` | (helper session) `wcsncmp_result`: K = n -> 0, else `wcmp` l[K] r[K] |
| `wmemcmp` | C (Ghidra-split lift, merged with FUN_00134f2c) | `proofs/wmemcmp_proof.v` | (helper session) `wmemcmp_result` (`weq_prefix`, no stop at zero words) |
| `memchr` | C, alignment + HASZERO(w^k) word loop + 2 tail loops | `proofs/memchr_proof.v` | precondition: buffer disjoint from the 8 bytes below RSP (RBX spill) |
| `wcslen` | C | `proofs/wcslen_proof.v` | RAX = (4k mod 2^64) >>> 2; `wcslen_ret`: = k when 4k < 2^63 |
| `wcscmp` | C, signed compare (SETL/CMOVG) | `proofs/wcscmp_proof.v` | result exactly -1/0/1; flags via `lib/x64_signed.v` |
| `wcschr` (→ wcslen) | C, composition | `proofs/wcschr_proof.v` | c=0 precondition includes 4L < 2^63 (wcslen's SAR); invariant at wcslen's RET 0x13c3a1 (RSP = entry − 32) so callers that also tail-call wcslen can tell the two RETs apart |
| `wmemchr` | C (Ghidra-split lift, merged) | `proofs/wmemchr_proof.v` | |
| `memrchr` | C, backward pointer walk | `proofs/memrchr_proof.v` | last occurrence |
| `wmemset` | C memory fill (2x unrolled) | `proofs/wmemset_proof.v` | word-level fill predicate `wfil`; precondition 4n ≤ 2^64 |
| labs llabs imaxabs htonl ntohl htons ntohs | C | `proofs/intops_proof.v` (generated by `tools/gen_misc.py`) | abs: exact incl. LONG_MIN; byte swaps by `bitblast_upto` |
| 15 `<ctype.h>` functions | C arithmetic | `proofs/ctype_proof.v` (generated by `tools/gen_ctype.py`) | isalpha isdigit isalnum isupper islower isspace isxdigit isprint isgraph iscntrl isblank isascii toupper tolower toascii; exact result for **every** 32-bit int |
| `memmove` (→ memcpy) | C, d == s / disjoint (tail to memcpy) / forward / backward | `proofs/memmove_proof.v` | overlap allowed; `memmove_ok`: n < 2^63, d+n and s+n below 2^64, both areas outside the 16 bytes below rsp; result as memcpy's (`lib/x64_mmove.v`) |
| `bcopy` (→ memmove) | C, register swap + tail jump | `proofs/bcopy_proof.v` | composed with `memmove_correct` by `tail_leaf_ni` |
| `strtok_r` | C (strspn/strcspn inlined) | `proofs/strtok_r_proof.v` | strtok's proof with the static pointer replaced by `*p`; `*p` outside the 128 bytes below rsp |
| `strstr` (→ strchr, twoway_strstr → memchr, memcmp) | C, 1/2/3/4-byte inline loops, two-way search for 5+ bytes | `proofs/strstr_proof.v` (+ `strstr_*.v`, `twoway_*.v`, `lib/twoway_words.v`) | result: first occurrence or 0; extra precondition `∀ j ≤ Lh, h ⊕ j ≠ 0` (strchr/memchr report "not found" as NULL, so a haystack ending just below address 0 is excluded); two-way correctness from scratch (strong critical factorization, maximal suffix loop, all shifts) |

## Open problems / next steps

0. **Parity targets** (kb/claude_parity_targets, by number of other LLMs that
   verified each function, then importance).  Done this round: abs (3), div,
   ns_get32, ns_put16, ns_put32 (2), and among the 1s the 20 aliases, the
   sigset/mbsinit/getpagesize/issetugid leaves.  Blocked: ffs/ffsl/ffsll
   (BSF: the lifter rejects its p-code loop; needs a private lifter
   extension), memcpy/mempcpy/insque/strspn/strtok (SSE in the lift),
   strcoll/wcscoll (FS), cnd_init/mtx_init/pthread_{barrier,cond,mutex}_init
   (SSE zeroing).  sigismember: x64_step on its JA does not terminate (open).
   Next by importance: getenv (→ strchrnul, strncmp), strcspn/strpbrk/strsep
   (→ memset, strchrnul), strlcpy, memccpy, atoi/atol/atoll (Ghidra did not
   disassemble their bodies under -noanalysis), the pthread accessors.

1. `fegetround` (asm, MXCSR only): the shared lifter models MXCSR as 64-bit
   while Ghidra's p-code treats it as 32-bit; needs a private lifter fix.
2. Remaining lifted but unproved: `strlcpy`, `memccpy`, `strcspn` and the
   strspn/strpbrk/strsep/strtok family (helper session; its WIP is in
   scratch/h_*.v and stopped on 11-16 — h_strcspn.v fails at one `erewrite
   getmem_frame_mem` that leaves the memory as an evar; left untouched, the
   files are the helper's).  Also lifted, unproved: ns_get32, ns_put16,
   ns_put32 (BSWAP/ROL: need a byte-level spec lemma), div.
6. `strcoll`/`wcscoll`: their first instruction reads the thread pointer
   FS:[0]; the shared lifter emits `Nop (* Unmodeled Regs: R_FS_OFFSET *)`
   and then loads from an unassigned temporary, so the lift fails
   `welltyped` (scratch/strcoll_amd64.v.bad, wcscoll_amd64.v.bad).  A
   private lifter fix modeling FS_OFFSET as a register would unlock them
   (then: tail into strcoll_l/wcscoll_l, which are proved).
8. `memcpy` is musl's C memcpy compiled with SSE (MOVDQU/MOVUPS/PSHUFD for
   the 16-byte and misaligned-shift loops), which the shared lifter emits as
   Nop: the lift is unsound (scratch/memcpy_amd64.v.bad).  (memmove and bcopy
   have since been proved against the memcpy proof that is in proofs/.)
7. `div` (int): lifted, and a proof script ran (CDQ join lemma analogous
   to `cqo_join`, result packing via `lor_shl`), but the kernel check at Qed does not
   finish in 40 min: the first three steps (MOV, CDQ, IDIV ESI) already
   cost 38 s, and SHL/OR over the symbolic 64-bit SDIVIDE/SMOD results blow
   up even when those are `remember`ed.  Needs a cheaper decomposition (e.g.
   a hand-proved step lemma for IDIV ESI).
5. Dedupe `wsame_prefix`/`wcmp`/`dword_load_off` (copied into
   wcsncmp_proof.v) and move `cmovl_wrap` into lib/x64_signed.v.
3. `insque` (its NULL-prev path zeroes the node with PXOR/MOVUPS, emitted as
   Nop by the shared lifter; the lift fails `welltyped`, set aside as
   scratch/insque_amd64.v.bad), `abs` (lift fails welltyped), `ffs*` (BSF unsupported by the shared lifter;
   it also aborts the rest of a batch), SSE/x87 functions (the lifter emits
   Nop for XMM/x87 instructions, so those lifts are unsound).
4. Proof-time: `stpncpy` (~6 min) and `strcat` (several minutes) are the
   slowest files; most of strcat's time was two `mlia64` calls in the big
   post-call context (now replaced by `qslot`) and its `Qed` (~100 s).

## Lessons learned

* **Tail calls (lib/x64_tail.v).** `tail_leaf` is `exec_subroutine` with the
  callee's invariants closed off outside its code, like `call_leaf`, except
  that the caller has invariants/exits exactly at the callee's exits and
  `may_call`'s implication there is "callee post implies caller post".  A
  wrapper's postcondition is the callee's, restated for the wrapper's entry
  state (they agree on RSP and the callee-saved registers).  Tail calls
  compose (rindex → strrchr → memrchr).
* **Shared callee, two roles (lib/x64_tail.v `call_leaf_g`).** wcscspn
  tail-calls wcslen and also calls wcschr, which calls wcslen.  wcslen's RET
  is then both wcscspn's exit and an internal point of the wcschr call, and
  `may_call` is universal over traces, so no address-only exit works.  Fix:
  (1) make the exit depend on the store (`RSP =? s0 RSP`) and the invariant
  there `if RSP =? s0 RSP then Some post else None`; (2) give the inner
  callee (wcschr) an invariant at that RET (its RSP is lower); (3) use
  `call_leaf_g`, whose CALLER premise may use the callee's invariant
  (`post_or_true (Invs2 t) -> Invs1 t = None /\ xp1 t = false`), and
  `tail_leaf_g_ni`, whose callee exits may land on caller invariants (it
  also turns a CALL into a cut at the callee's RET, which is how wcschr got
  its new invariant).  `destruct_inv` cannot decide `RSP =? s0 RSP`; first
  rewrite PRE with a lemma replacing the exit/invariant by static versions
  (the precondition there is None either way).
* **OOM from unification in a big context.**  `apply`/`rewrite` with `_`
  arguments over memory terms (e.g. `rewrite (r48v_frame m xi lc _ _ H1 H2)
  in A, B, C`, `apply (stack_store_frame _ ...)`) can exhaust memory after a
  CALL composition; give all arguments, or state a tiny lemma (`frame16`)
  and `exact` it.  Before stepping CDQE/sign-extension over a large symbolic
  value, `remember` it (`remember (r48v m xi lc) as V eqn:EV in *`).
* **Kernel time at Qed is not the tactic time.**  Bisect a hanging `Qed` by
  closing the goal early with a scratch-only `Axiom BISECT_AX: forall P, P`
  after k steps (never in proofs/).  `simpl in PRE` on a post whose
  argument is `p ⊕ 4*k` unfolds `4*k` into a `match`: shield it with
  `set (bb := ...) in PRE` around the simpl.
* `x64_step` stops at a cut but otherwise runs into the callee's code; when
  the callee entry is not a cut of the caller, step a fixed number of times
  (`x64_step. x64_step. ...`) and then apply call_leaf/tail_leaf.
* A `set (X := mem ...)` hides the memory from psimpl: a RET that reads the
  return address through `X` leaves an unresolved jump target.  Unfold the
  abbreviation (or prove the read as a lemma and rewrite it) before stepping.

* (helper session) Under `all:` with several goals, a `match goal` pattern
  naming local hypotheses/variables (`s1`, `m`, `n`, `k`) fails at
  interning; use `?x` metavariables or `_`.
* (helper session) `exact (H E)` with the wrong orientation of a memory
  (dis)equality unifies two getmem terms and blows up; orient syntactically.
* (helper session) The CMOVL-taken result shape makes `flags_finish` OOM;
  `cmovl_wrap` (in wcsncmp_proof.v / wmemcmp_proof.v) rewrites it first.
* A `Qed`/tactic OOM in a straight-line proof came from `f_equal` (and plain
  `reflexivity`) comparing `1 + K*x` with `K*x + 1` where x is a memory read:
  conversion evaluates.  Rewrite to syntactic equality, then `sreflexivity`.
* Bit-level equalities (rand_r's tempering): enumerate the 32 bits, rewrite
  testbits to leaves, evaluate constant testbits/comparisons, then `btauto`;
  destructing every leaf blows up exponentially.

* **No arithmetic decision procedure in the big post-call context.**  After a
  call, the context holds dozens of hypotheses with `mod 2^64` terms (RSP,
  addresses, frames); `mlia64`/`lia` there took 100+ s or ran out of memory
  even though `arith_only` drops memory hypotheses.  Every address fact
  (slot vs slot `qslot`, slot vs buffer `slot_safe`, store vs prefix
  `prefix_store_noverlap`, ...) is a 2-line lemma proved in an empty
  context; inside the theorem use `exact (lemma ... eq_refl)` or
  `clear - H1 H2; lia`.  Likewise `exact R8`/`assumption` against a goal
  about a different register OOMed (unification unfolds getmem): use
  `sassumption`.
* A string's length is unique (`nilfree_unique`): a callee's strlen result
  can be identified with the caller's precondition length after transferring
  `nilfree` through the caller's stack stores.

* **Lifter aborts a whole batch on one unsupported instruction.** BSF (in
  `ffs*`) has an intra-instruction loop the shared lifter rejects; the
  exception kills the script and every function after it in the batch is
  silently missing.  Lift such functions separately.  `abs` lifts but fails
  its `welltyped` check (set aside in `scratch/abs_amd64.v.bad`).
* **Callee frames.** A callee that writes below its RSP must export
  `stack_frame m m' rsp F` (bytes outside [rsp-F, rsp) unchanged) so callers
  can re-read saved registers, return addresses and their data after the
  call (`stack_frame_get8`, `stack_store_frame`).  Small address-arithmetic
  side conditions (e.g. `str_frame_off`) belong in standalone lemmas: inline
  `lia` with dozens of hypotheses timed out.

* **Never let `reflexivity`/`assumption`/`lia` see a memory term.**
  `conj_tac` (lib/x64_abi.v) now closes leaves only syntactically
  (`sreflexivity`/`sassumption`), and `mlia64` runs `arith_only` (clears every
  hypothesis mentioning memory) before `lia`.  A disequality hypothesis like
  `k mod 2^64 <> e mod 2^64` also makes lia explode; clear it after use.
  The OOMs in memchr came from exactly these.
* `rc.sh` pipes through `grep --line-buffered` so a killed run still shows
  how far it got; wrap experiments in `timeout`.

* **Composing standalone contracts (lib/x64_compose.v).** Picinae's
  `perform_call` needs every function's invariants in one shared family.  To
  reuse an independently proved contract instead, `call_leaf_ni` applies
  `exec_subroutine` with the callee's invariant set *closed* (`close_invs`:
  False outside the callee's code), which is justified by
  `satisfies_all_pmono_ext`: before exiting, a callee never leaves its own
  code (Picinae's `effinv` already demands False there).  Side conditions are
  mechanical (the caller has no invariants inside the callee; callee
  invariants/exits depend only on the trace head).  Put a caller invariant on
  the CALL instruction, `x64_step` once, then apply `call_leaf_ni`.  After
  the call, `models_after_steps` with an explicit trace split restores
  `models`.  Callee postconditions must state memory (and stack) frames.
* `x64_step` substitutes `s R = e` hypotheses into the state, which can
  replace a variable `k` by `s' R_RAX` in the goal; prefer `rewrite` over
  `subst` afterwards.

* **Lift completeness.** Ghidra sometimes splits a function (e.g. it treats
  memcmp's leading `jmp` as a tail call into `FUN_001344ac`), and pcode2coq
  then lifts only the first piece — the program silently lacks most of the
  function and any theorem about it is vacuous on those paths.  Always run
  `tools/check_lift.py` (compares lifted addresses against objdump over the
  symbol's extent); repair with `OUT=... ./lift.sh 'FUN_...'` and
  `tools/merge_lift.py`.  (`setjmp` is flagged only because the hidden
  function after it has no dynamic symbol.)
* C code in proof headers: `(*w)` opens and `*)s` closes a Rocq comment —
  write `( *w)`, `(void * )`.
* `x ⊕ 0xfefefefefefefeff` is normalized by psimpl into `x ⊖ ONES`;
  `haszero_bytes_msub` is stated in that form.

* **Lifter soundness — XMM and x87 status/control registers are dropped.**
  The shared `tools/ghidra-lifter` emits `Nop (* Unmodeled Regs: R_XMM1_DA … *)`
  for SSE lanes and for `FPUSTATUSWORD`/`FPUCONTROLWORD`/x87 env registers.
  Such lifts (`fabs`, `fabsf`, `fabsl`, `sqrt`, `floorl`, `feclearexcept`,
  `fetestexcept`, `fegetenv`, `fesetenv`, `fesetround`'s tail) are
  **unsound** and were deleted.  Always `grep Unmodeled programs/*.v` after
  lifting.  Fixing this needs a Claude-private copy of the lifter that maps
  XMM lanes onto `R_YMMn` slices.
* **MXCSR width mismatch.** Picinae's `x64typctx` gives `R_MXCSR` 64 bits,
  Ghidra writes 32 (LDMXCSR), so `feraiseexcept` does not typecheck.  Not
  fixed (would change the shared `Picinae_amd64.v`).
* **REP string instructions** lift to `Seq (Seq (If (RCX=0) (Jmp next) Nop) …) (Jmp self)`.
  Picinae's `x64_step` does not split an `If` nested that deep and leaves an
  unresolved `exitof a x`; use `x64_step'` from `lib/x64_abi.v`, with the
  loop invariant at the REP instruction itself.
* **Branch-condition normalization must prune as it splits.** Case-splitting
  all 12 flag tests of memset's comparison chain before discarding
  contradictory cases made 4096 copies of the symbolic memory and ran out of
  memory; `bc_norm` now `discriminate`s each branch right after splitting.
* The lifted IMUL broadcast simplifies to `c mod 2^8 * 0x0101010101010101`;
  `rep_ok`/`bytes_are_rep` prove "every byte is c" for such constants by
  evaluation over all 256 bytes.

### Parity round, 2026-11-23 (continued)
- Qed: pthread_misc_proof.v (53 pthread/sem/cnd/mtx accessors, generated by tools/gen_pthread.py),
  sigismember_proof.v, getenv_proof.v (composed with strchrnul/strlen/strncmp),
  strcspn_proof.v (composed with strchrnul/strlen/memset; 256-bit byteset invariant `bm`).
- Qed: strpbrk_proof.v (composed with strcspn via its standalone corollary `strcspn_correct_self`).
- Qed: strsep_proof.v (composed with strcspn; s[k] := 0 then [p] := s+k+1, or [p] := 0; p may
  alias the string — the spec states the stores in program order).  New frame lemma
  `stack_frame_same_store` (identical stores on both memories preserve the frame relation).
- Qed: strlcpy_proof.v (composed with strlen; reuses stpncpy's `upto`/`st` copy invariant and word-loop
  lemmas).  Spec: RAX = strlen(src); if n <> 0, dst[0..K) = src[0..K) and dst[K] = 0 for K = min(L, n-1);
  nothing outside dst[0..n) and the 16 stack bytes changes.  Requires dst/src disjointness (restrict).
  Lesson: a `k mod 2^64 <> e mod 2^64` hypothesis in context makes later `lia` calls blow up (OOM) —
  clear it once used, and give lia an explicit `clear - ...` context in loop bodies.
- strpbrk, strsep and strlcpy depend only on functional_extensionality_dep (Print Assumptions).
- Qed: stubs_misc_proof.v (65 theorems, incl. iswalpha/iswpunct (two-level bitmap tables in rodata) and
  their _l tail-call wrappers; tools/gen_stubs.py, reusing pthread_misc_proof's pm_* framework):
  no-op end*/set* stubs, NULL/0/-1 constant stubs (get*ent, getutx*, ether_*, lckpwdf, res_init, ...),
  __ctype_*_loc/__res_state/localeconv (fixed addresses), FILE accessors (__fbufsize, __fpending,
  __freadahead, __freadptr, __freadptrinc, __fseterr, __freadable, __fwritable, __freading, __fwriting,
  __flbf, __fsetlocking), aio_return, posix_spawn_file_actions_init, end/setprotoent; plus 9 same-address
  aliases (endnetent, sethostent, getutxent, getutxid, getutline, pututxline, updwtmpx, endutent, setutxent).
  psimpl turns `.& 1` into `mod 2`; flag tests are stated as `if N.testbit .. then 0 else 1` (flagbit').
- Qed: atoi_proof.v, atol_proof.v, atoll_proof.v (functional model: white-space prefix, sign, `acc32`/`acc64`
  digit accumulation n' = 10n - d with wraparound; byte-class facts of the sign-extended byte tests proved by
  evaluation over all 256 bytes (`byte_check` + vm_compute)).  Lift repaired by merging FUN_00133e64 etc.
  Lesson: psimpl output may contain `N.pos (2^64)%positive` literals; a lemma stated with `2^32` then does
  not rewrite — generalize the modulus (`forall M, 2^32 = M -> ...`, side goal by reflexivity).
- Qed: ctermid_proof.v (tail call into strcpy via tail_leaf_ni; NULL → the static "/dev/tty" at 0x1a2213).
- Qed: fpret_proof.v: creal, crealf (bare RET: XMM0 already holds the real part; contract at the RET),
  __signbitl (RAX = word at rsp+16 >> 15).
- Qed: iswalnum_proof.v (inline iswdigit, call_leaf_ni into iswalpha's pm contract; precondition: iswalpha's
  8 KiB table at 0x171420 does not overlap the 16 bytes below rsp, `alpha_frame`).

### Parity round, 2026-11-24 (recomputed targets: 29)
- **Private lifter overlay** `tools/lifter/pcode2coq_private.py` (imports the shared lifter unmodified): XMM/YMM
  as slices of R_YMMn (Ghidra 12 makes ZMMn the base register), sub-register results written under a mask,
  Ghidra's BSF search loop emitted as `Rep 64`, strict failure.  Its header lists what it adds to the trusted
  base.  `tools/lifter/audit_diff.py` re-checks every older lift against it: 294 programs, 229 identical; all
  differences in programs with proofs are 32-bit-destination writes (same low 32 bits, then zero-extended);
  the only real ones were the unproved SSE functions.  New lifts installed for the functions below.
- `lib/x64_bsf.v`: the BSF loop leaves the lowest set bit (`bsf_insn`).  `lib/x64_bitrefl.v`: verified
  reflective checker for bit-slice identities (`bitrefl`, `bitrefl_eq`), used for SSE shuffles.
- Qed (all 29 targets; Print Assumptions of every theorem: functional_extensionality_dep only):
  ffs_proof.v (ffs, ffsl, ffsll); sse_misc_proof.v (cnd_init, mtx_init, pthread_cond_init, pthread_mutex_init,
  pthread_barrier_init, insque, cfmakeraw; tools/gen_sse.py); memcpy_proof.v (+ memcpy_inv.v, memcpy_sh.v: three
  vectorized shift-merge loops); mempcpy_proof.v; strspn_proof.v; strtok_proof.v; memccpy_proof.v;
  strcoll_proof.v, wcscoll_proof.v; termios_proof.v (cfsetospeed, cfsetispeed, cfsetspeed);
  dn_skipname_proof.v; sched_cpucount_proof.v; wctrans_proof.v (wctrans, wctrans_l);
  wctype_class_proof.v (wctype, wctype_l); x87_proof.v (conjl, creall, nanl).
- Trusted-base additions made by the overlay for these (all in its header): XMM/YMM lanes, masked sub-register
  writes, BSF loop as Rep 64, FS/GS base registers, and for x87 only FCHS (bit 79), the exact single-to-extended
  load, and dropping constant writes to the FPU instruction/data pointers.  Anything else aborts the lift.
- Preconditions worth knowing: cfsetspeed needs errno's 4 bytes outside its 48-byte frame (its error path writes
  errno before returning through the saved address); cfset*speed need the 8 bytes at fs outside the frame;
  wctrans/wctype take the name tables in rodata as hypotheses; nanl the constant 0x7fc00000 at 0x1a0c5c;
  __sched_cpucount needs size < 2^60; dn_skipname needs end - s < 2^63 and no wrap; x87 stack overflow is not
  modeled.
- `lib/x64_strlit.v`: strcmp's stop index against a literal (`stop_lit`, `isstr`).
- Superseded notes above: "Blocked" entries for ffs*, SSE stores, strspn/strtok, memcpy/mempcpy, strcoll/wcscoll,
  cfset*speed and the x87 trio no longer hold.
- Lessons: cut a vectorized loop after its shuffles so register contents are plain slices of one block;
  never leave an evar for `lia`/`addr` side goals (OOM); `set` of a huge value makes `lia` expand it;
  `simpl` on a term like `0x172360 + 6 * i` explodes — `remember` the address first; plain `reflexivity` on two
  different `_ mod 2^64` addresses can hang (use `sreflexivity`, or `f_equal` + `lia`).

### Parity round, 2026-12-05 (bsearch, lfind, lsearch: callbacks)
- **Calling unknown code.** `lib/x64_callback.v`.  The comparator is any program `pc`, disjoint from the
  caller's code.  It is entered at `f`, and its behaviour is a hypothesis of the caller's theorem (`CMP`):
  `cb_contract pc f cf Fc s1`.  From entry state `s1`, the only way out of `pc` is a return to
  `r = s1[RSP]`.  There, the low 32 bits of RAX are `cf (RDI) (RSI)`; memory has changed only in the `Fc`
  bytes below the entry RSP; RSP has gone up by 8; RBX, RBP, R12–R15 and DF are unchanged.
  - `CMP` is assumed only for the entry states the caller can produce: RSP = rsp − 80, DF = 0, and memory equal
    to the caller's `m` outside its own 80 + `Fc` byte frame.  So `cf` is "the comparison under memory `m`".
  - Ending the contract at the return address rather than at the callee's own `ret` matters: the caller can
    never step through an instruction of `pc`.
  - `call_ret` composes the two through Picinae's `exec_subroutine` (`ret_close` sets the callee's
    invariants to False outside `pc`).
  - Problem: `destruct_inv` blows up (OOM) on `get_precondition (updateall2 pc q)` because `pc s a` doesn't
    reduce.  `precond_restrict` rewrites it to `get_precondition q` first.
- **Qed** (Print Assumptions: functional_extensionality_dep only):
  - `lfind_proof.v`: returns the first `i < n` with `cf k (elt i) = 0`, or NULL when every comparison is
    nonzero.  Memory is unchanged outside the 80 + `Fc` bytes below rsp.
  - `lsearch_proof.v`: the same search.  On a miss it stores `*nelp = n+1` and tail-calls memcpy
    (`memcpy_correct` composed by `tail_leaf_ni`).
    - Result: RAX = `elt n`, the `w` bytes there are the key's, and every other byte outside the frame is
      that of `m[*np := n+1]`.
    - Extra preconditions: the key's `w` bytes lie outside the frame and outside `*nelp`; `memcpy_ok` holds
      for the copy.
  - `bsearch_proof.v`, with `rank` = sign of the int result (0 positive, 1 zero, 2 negative):
    - Soundness: the result is either `elt i` for some `i < n` with `cf k (elt i) = 0`, or NULL.
    - Completeness: if the array is sorted as C11 requires (`bsorted`: `rank (cf k (elt i))` is
      non-decreasing), NULL means no element matches.
  - All three require `Fc < 2^61`.
- Lifts: `bsearch`, `lsearch`, `lfind` via the private overlay; `check_lift` is OK for all three.
- Lessons:
  - Picinae's `true_inv (get_postcondition …)` needs the exit to be inside the callee's code, so a contract
    that ends at the return address must go through `exec_subroutine` directly (`call_ret`), not `call_leaf`.
  - `x64_step` puts already-known register values into the next state, so `rewrite H in *` (not `subst`)
    after a branch condition.
  - Several goals left by `repeat x64_step` need `all:` for shared asserts.
- `strdup_proof.v` (Qed; functional_extensionality_dep only).
  - It calls strlen (`call_leaf_ni_x`), then malloc through the PLT at 0x114010, then tail-calls memcpy
    (`tail_leaf_ni`).
  - malloc's code is whatever the dynamic linker binds, so its behaviour is the hypothesis `MALLOC`
    (`malloc_contract` with keep set = the source's l+1 bytes plus strdup's 32-byte frame).
  - Result: NULL, or a non-NULL pointer whose l+1 bytes are a copy of s; s itself is unchanged.
  - Preconditions: s is a string of length l with l+1 < 2^63, lying outside the 32 bytes below rsp.
  - strlen's contract does not mention DF.  Rather than change `strlen_post` (26 dependents), `strlen_noassign_df`
    (no strlen instruction writes DF) plus `noassign_prog_same` give it.
  - Lessons:
    - `repeat x64_step` walks into a known callee's loop and never stops; use `do n x64_step` up to the call.
    - The return address read after a callee's `ret` needs an explicit `rewrite` (the strtok pattern).
    - In case-splitting tactics over huge programs (memcpy), destruct first and `vm_compute` only at leaves.

### Parity round, 2026-12-06 (memmove, bcopy, strtok_r, strstr: all Qed)
- `memmove_proof.v` (Qed; functional_extensionality_dep only; ~4.5 min).  musl's C memmove: d == s returns;
  disjoint areas (the `s-d-n <= -2n` test, `memcpy_branch_nov`) tail-jump to memcpy (`memcpy_correct` by
  `tail_leaf_ni`); otherwise forward copy (MOVSB alignment loop, 8-byte loop, byte loop) when d < s and
  backward copy (byte alignment loop, 8-byte loop, byte loop) when d > s.
  - Copy tracked as a set of written destination offsets (`cpy`, lib/x64_memcpy_sets.v): forward [0,k),
    backward [k,n).  New `lib/x64_mmove.v`: `cpy_load_gen` (a load reads original bytes when no written
    destination byte aliases it), `fwd_load`/`bwd_load`, `fwd_store`/`bwd_store`, `land_align8`.
  - Precondition `memmove_ok`: n < 2^63, d + n < 2^64 and s + n < 2^64 (no area reaches the top of the
    address space: the C code compares pointers with `<`, and a wrapping area would be copied in the wrong
    direction), both areas outside the 16 bytes below rsp (memcpy's pushes).  Result as memcpy's: d gets
    s's old bytes, all other bytes outside those 16 stack bytes unchanged.
  - `destruct_inv` took 90 s on `updateall2 memmove memcpy`; `memmove_precond` rewrites the precondition to
    memmove's own program first (memcpy's addresses carry no memmove invariant but its exits): 9 s.
- `bcopy_proof.v` (Qed): register swap + tail jump to memmove, composed by `tail_leaf_ni` with
  `memmove_correct` (program `memmove_code`; `memmove_in_code` via `cb_subset`).
- `strtok_r_proof.v` (Qed; ~18 min): strtok's proof with the static pointer replaced by `*p` (R12; three
  pushes R12/RBP/RBX).  New facts `push4_byte`, `push3_q`, `frame128_3p`, `frame128_4`, `slot128r`.
  `*p` must lie outside the 128 bytes below rsp; when s is not NULL `*p` is ignored (as musl does).
- Lifts (private overlay, check_lift OK): strtok_r; strstr (95 insns); musl's static `twoway_strstr`
  (Ghidra FUN_001245c0, 191 lifted incl. 3 executed NOPs) as `programs/twoway_strstr_amd64.v`.
- strstr plan (in progress):
  - Wrapper: empty needle returns h; `strchr(h, n[0])`; 1/2/3/4-byte needles inline (rolling 16/24/32-bit
    windows); 5+ bytes tail-jump to twoway (stack: 6 pushes + 0x848; byteset at rsp+0x20, shift[256] at
    rsp+0x40; memcmp and memchr calls).
  - Two-way combinatorics, all brute-force checked (scratch Python, strings up to length 11 over 3 letters,
    and a 300k-case random simulation of musl's twoway against naive search):
    - Strong critical factorization: with i = max(i1, i2) (starts of the maximal suffixes for the two byte
      orders), every local repetition r at i (x[j] = x[j+r] for i-r <= j < i, j+r < l) has i < r and is a
      period of x.  Proof: comparisons against the two maximal suffixes (no Lyndon theory needed).
    - Shifts: right-half mismatch at k (shift k-ms), periodic left mismatch (shift p), non-periodic left
      mismatch (shift max(ms, l-ms-1)+1, via "x has period P > p0 gives local repetition P-p0"), bad
      character (shift table), and musl's `k < mem` case (needs the previous window's right-half match).
    - Maximal-suffix loop invariant (I = ip+1, J = jp+1, W = jp+k): period p on [I,W), no smaller period,
      every q < J other than I is strictly beaten by s_I inside [0,W); at W = l this is maximality.
    - A single maximal suffix does not suffice (Python counterexample (0,2,0,1,2,0)): both orders are used.
  - Done so far (2026-12-06):
    - `lib/twoway_words.v` (all Qed, closed under the global context): `cft` (strong critical factorization),
      `msinv` with `ms_init`/`ms_eq`/`ms_keep`/`ms_new`/`ms_exit` (maximal suffix with minimal period), and the
      search lemmas `shift_right`, `shift_periodic`, `shift_nonperiodic` (via `nonper_noperiod`),
      `shift_badchar`, `shift_mem`, `mem_after_shift`.
    - twoway machine proof, one lemma per invariant point (files compile separately):
      `twoway_inv.v` (spec `tw_ok`/`tw_result`, invariants, table lemmas `tbl0`/`tbl_step`/`tbl_store`),
      `twoway_proof.v` (main theorem; entry and needle-scan cases inline), `twoway_loops.v` (< maximal suffix),
      `twoway_loop2.v` (> maximal suffix, choice of ms), `twoway_calls.v` (memcmp call, ~55 min to compile),
      `twoway_search.v` (loop head, bad character incl. `k < mem`), `twoway_scan.v` (right/left halves),
      `twoway_mem.v` (`below16`: the CALL push and memchr's slot don't disturb the frame), `twoway_memchr.v`
      (memchr call).
    - strstr wrapper: `strstr_inv.v`, `strstr_win.v` (window arithmetic: rolling 16/24/32-bit windows, BSWAP,
      ROL16), `strstr_wrap.v` (2/3/4-byte loops), `strstr_call.v` (entry and strchr call), `strstr_tail.v`
      (tail jump to twoway via `tail_leaf_ni`), `strstr_proof.v` (`strstr_correct`).
  - Status: everything is Qed.  `twoway_correct` and `strstr_correct` depend only on
    functional_extensionality_dep.  Extra preconditions found while proving: `h ⊕ Lh ≠ 0` for twoway and
    `∀ j ≤ Lh, h ⊕ j ≠ 0` for strstr (strchr/memchr return NULL for "not found", so a haystack whose
    terminator lies at 2^64 - 1 would be misread).
  - Fixes on the way: the 3/4-byte tail invariant first demanded k + 4 < Lh (false at the end); it is k < Lh.
    The memchr call (four exits) is handled by one `AFTER` assertion for any state at the return address,
    instead of re-proving the continuation per exit.  `exact`/`assumption` against huge memory terms ran out
    of memory; explicit arguments to `srch_upd16` fixed it.
  - Lessons: `lia`/`mlia` inside `by`/`ltac:` see the whole context; in these proofs single side goals took
    100-545 s until scoped with `clear - ...`.  Under `all:` every assertion runs once per goal: establish
    facts before splitting on the callee's exit addresses.
