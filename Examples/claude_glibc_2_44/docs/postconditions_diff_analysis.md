# Postconditions: glibc 2.35 (Examples/claude) vs glibc 2.44 (Examples/claude_glibc_2_44)

This compares every `Post n (...)` clause in the invariant sets. Comments are
stripped and whitespace is normalized before comparing. Each of the 81 2.44
proofs has a 2.35 counterpart. Renamed counterparts:

| 2.44 file | 2.35 file |
|---|---|
| `__sigismember` | `sigismember_internal` |
| `__strcspn_c1`, `__strcspn_c2`, `__strpbrk_c2`, `__strspn_c1`, `__strspn_c2` | the same names without `__` |
| `cf{get,set}{i,o}speed_compat` | `cf{get,set}{i,o}speed` |
| `strcspn_generic` | `strcspn_sse2` |
| `strspn_generic` | `strspn_sse2` |

## Summary

| | count |
|---|---|
| Post clauses textually identical | 73 |
| Same result spec; only frame size, saved registers, or call arguments differ | 6 |
| Result spec changed because the 2.44 code is different | 2 (pthread_mutex_lock, pthread_mutex_unlock) |

Two of the 73 have identical Post text but use a definition whose frame size
changed (pthread_mutex_unlock's `unlock_ok` also changed; it is described with
that proof below):
* lfind: `outside` now covers 80 bytes below sp (2.35: 64).
* strtok_r: the `agree (fr sp)` window inside `strtok_ok` is 64 bytes (2.35: 48).

In both, the functional part (`result_ok`, and `spn`/`cspn` with the saveptr
update) is unchanged.

Five of the 73 state their result with a definition instead of `Post n (...)`
clauses (swab, strlen_avx2, strchr_avx2, strcmp_avx2, memset_avx2), so the
comparison above sees no Post text for them. Comparing those definitions:
* strlen_avx2 `sl_post`, strchr_avx2 `sc_post`, strcmp_avx2 `sc_post`,
  memset_avx2 `memset_post`: identical to 2.35. memset_avx2 adds a
  precondition on the 2.44 non-temporal threshold (`0x4040 <= m Ⓠ[0x31f290]`),
  and its theorem is Admitted (QED-SLOW).
* swab: changed and scoped. See the swab section below.

## The changed proofs

### memccpy: frame window 32 → 48
The specification is the same. 2.44 pushes RBP and keeps a larger frame, so
the scratch window it may clobber grows:
```
2.35: ... ~ inwin (fr sp) 32 b ...      agree (fr sp) 32 (s V_MEM64) mem
2.44: ... ~ inwin (fr sp) 48 b ...      agree (fr sp) 48 (s V_MEM64) mem
```

### strdup / strndup: tail-call argument RCX added
2.44 is built with _FORTIFY_SOURCE, so its tail call goes to `__memcpy_chk`
instead of `memcpy`. The Post at the tail call adds the destination size:
```
strdup  2.44 adds:  s R_RCX = n ⊕ 1
strndup 2.44 adds:  s R_RCX = n + 1
```
All other conjuncts are unchanged (slen/snlen, heap, RDI/RSI/RDX, saved,
unchanged_outside).

### seed48: frame pointer and return-address constant
```
2.35: s R_RAX = D ⊕ 6 /\ s R_RSP = sp /\
      s V_MEM64 = seed48r_mem (mem [Ⓠ sp ⊖ 16 := 1337812]) seed D
2.44: s R_RAX = D ⊕ 6 /\ s R_RSP = sp /\ s R_RBP = rbp /\
      s V_MEM64 = seed48r_mem (mem [Ⓠ sp ⊖ 8 := rbp] [Ⓠ sp ⊖ 16 := 0x14c034]) seed D
```
The result and the seed48r_mem state update are the same. 2.44 adds the saved
RBP (restored, and its store left in the stack) and a new call-return
address.

### strcspn_generic (2.35: strcspn_sse2): full rewrite, result spec unchanged
```
2.35: cspn m s r (st R_RAX) /\ st R_RSP = sp /\ agree T 256 m (st V_MEM64)
2.44: cspn mem s r (st R_RAX) /\ st R_RSP = sp /\ st R_RBP = rbp /\ saved5 st /\
      agree (fr sp) 304 mem (st V_MEM64)
```
The functional spec `cspn` is the same. The changes come from the 2.44 code:
* a frame pointer;
* a stack canary;
* a 304-byte frame (2.35: a 256-byte table);
* an explicit callee-saved clause (2.35 proved that in a separate theorem).

2.44 calls `strchrnul` when reject has fewer than two bytes, so the proof adds
a Post at the call's return address for that callee's contract:
```
exists n, (forall k, k < n -> mem Ⓑ[s ⊕ k] <> 0 /\ mem Ⓑ[s ⊕ k] <> r mod 2^8) /\
          (mem Ⓑ[s ⊕ n] = 0 \/ mem Ⓑ[s ⊕ n] = r mod 2^8) /\
          st R_RAX = s ⊕ n /\ st R_RSP = sp ⊕ 8 /\ st V_MEM64 = mem /\ saved st
```

### strspn_generic (2.35: strspn_sse2): full rewrite, result spec unchanged
2.35 stated the result in a `Some (...)` invariant instead of a Post clause:
```
2.35: spn m s r (st R_RAX) /\ st R_RSP = sp /\ agree T 256 m (st V_MEM64)
2.44: spn mem s r (st R_RAX) /\ st R_RSP = sp /\ st R_RBP = rbp /\ saved5 st /      agree (fr sp) 280 mem (st V_MEM64)
```
The functional spec `spn` is the same. As in strcspn_generic, the other
changes come from the 2.44 code: a frame pointer, a stack canary, a 280-byte
frame, and an explicit callee-saved clause.

### pthread_mutex_lock: elision kind removed (a real behavior change)
The same 2.44 change as in pthread_mutex_unlock: kind 0x100 (elision) is gone
and the dispatch is on `typ & 0x7f`.
* The 2.35 Post for the elision tail call is gone:
  ```
  typ .& 0x17f = 0x100 /\ s R_RDI = a /\ s R_RSI = 22 ⊕ a /\ s R_RDX = typ .& 0x80 /\ ...
  ```
* `lock_ok`, used by the normal-return Post: the normal-mutex case tests
  `typ .& 0x7f = 0` where 2.35 tested `typ .& 0x17f = 0`. The other cases,
  the return values (0, 11, 35), and the memory effects are the same.
* The three Posts at the `__lll_lock_wait` calls are the same apart from the
  call-return address (2.35: 1671170, 1671261, 1671527; 2.44: 0x1a7404,
  0x1a7479, 0x1a7603).
* 2.35 had a precondition that `__pthread_force_elision` is 0; 2.44 does not read it, so
  the precondition is dropped.
* The theorem is Admitted (QED-SLOW: Qed runs out of memory at 13 GB).

### swab: callee-saved registers added; scoped to len <= 6
```
2.35: swab_done m (s V_MEM64) from to 0 (swab_len n) /\ s R_RSP = rsp
2.44: swab_done m (s V_MEM64) from to 0 (swab_len n) /\ s R_RSP = rsp /      callee_saved s = cs
```
The functional spec `swab_done` and `swab_len` are the same. 2.35 proved that
RBX, RBP and R12-R15 are preserved with a separate noassign theorem. 2.44 adds
a vectorized path that pushes and pops those registers, so that theorem no
longer holds, and the preservation moved into the postcondition.

**Scope reduction.** The theorem has a new precondition `swab_len n <= 6`.
Under it the code always takes the scalar loop; the vector path (len > 6) is
cut with a `False` invariant and is not verified.

### pthread_mutex_unlock: elision kind removed (a real behavior change)
glibc 2.44 dropped the lock-elision kind 0x100 and dispatches on `typ & 0x7f`.
* The 2.35 Post for the elision tail call is gone:
  ```
  typ .& 0x17f = 0x100 /\ s R_RDI = a /\ s R_RSI = typ .& 0x80 /\ ...
  ```
* The `__assert_fail` Post is simplified:
  ```
  2.35: typ .& 0x7c = 0 /\ typ .& 0x17f <> 0 /\ typ .& 0x17f <> 0x100 /\
        typ .& 0x17f <> 2 /\ typ .& 0x7f <> 1 /\ typ .& 0x7f <> 3
  2.44: typ .& 0x7c = 0 /\ typ .& 0x7f <> 0 /\ typ .& 0x7f <> 1 /\
        typ .& 0x7f <> 2 /\ typ .& 0x7f <> 3
  ```
* The normal-return Post text is identical. The `unlock_ok` definition it uses
  changed: the kind-0 and kind-2 cases test `typ .& 0x7f` where 2.35 tested
  `typ .& 0x17f`. The other cases, the return values, and the memory effects
  are the same.
* The full-mutex tail call Post is unchanged.
