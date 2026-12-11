# Postconditions of the pilot functions (Linux 6.18.67, x86_64)

This file gives, for each pilot function, the specification its Picinae proof is meant to
establish and where each part comes from. Each proof file repeats its function's entry in
its header.

## Where the specifications come from

The kernel has no man pages for these functions. In order of preference, the sources are:

1. **kernel-doc**: the function's `/** ... */` comment in the 6.18.67 tree (or its declaration
   header). This is the documented contract.
2. **The C source** of 6.18.67 (`lib/…`). Used to fill in what the doc leaves out, such as
   exact return values, partial writes and edge cases. Where a clause comes only from the
   source, the clause says **(source)**. Such a clause describes the implementation, not a
   documented promise.
3. **The C standard and Linux man-pages**, only for functions that have a libc namesake
   (`strlen(3)`, `strcmp(3)`, …) and no kernel-doc. Differences from libc are listed under
   each entry.

For every proved function, [SPEC_SOURCES.md](SPEC_SOURCES.md) gives the documentation it
was checked against: the kernel-doc location, or the man(3) page for libc namesakes, with a
paraphrase of the documented contract and a list of documentation-vs-binary findings.

Where the source and its doc disagree, the entry says so under **Doc vs. code**. Each such
item will get its own theorem and a concrete counterexample, as the glibc work did for
`sigisemptyset`.

## Common conventions

- **ABI.** System V AMD64. Arguments are in RDI, RSI, RDX, RCX, R8, R9 and the result is in
  RAX. `int`/`unsigned int` results are the low 32 bits (EAX), and the C ABI leaves RAX's upper
  half unspecified. The proofs still state its exact value when the code fixes it.
- **Memory.** `m[a]` is the byte at address `a` in the entry memory, and `a ⊕ k` is
  `(a + k) mod 2^64`. A "string at `s`" is the bytes `m[s ⊕ i]`.
- **Stop index.** For scanning functions, `K` is a universally quantified index pinned down by
  a predicate: every byte before `K` fails the stop test and byte `K` passes it. Following the
  correctness-verification skill, the caller does not supply a length. Existence of `K`
  follows from a NUL terminator.
- **Frame theorems, for every function.** The lifted code is never written. The callee-saved
  registers RBX, RBP, R12–R15 and RSP are preserved, and the function returns to the address
  on the stack. Memory outside the stated write set is unchanged; functions that write
  nothing get `*_preserves_memory`.
- **Static tables.** Some functions read constant tables in `.rodata` (`_ctype`, `hex_asc`,
  `crc16_table`). Picinae memory is arbitrary, so their theorems assume the table's bytes
  are in memory at the table's vmlinux address, as the musl `l64a` proof did. Whether a table
  survives compilation, rather than being folded into range checks, is confirmed after lifting.
- **Partial correctness.** The theorems say what holds if the function returns. Termination
  is not claimed.

Kernel error codes as returned `int`s: `-EINVAL` = −22 (`0xffffffea`), `-ERANGE` = −34
(`0xffffffde`), `-E2BIG` = −7 (`0xfffffff9`).

---

## Strings (`lib/string.c`)

### `strlen(const char *s) → size_t`
- **Source:** `lib/string.c:416`. There is no kernel-doc; `strlen(3)` is used.
- **Pre:** none. Let `L` be the stop index of `s` under "byte is 0".
- **Post:** `RAX = L`. Memory is unchanged.

### `strnlen(const char *s, size_t count) → size_t`
- **Source:** `lib/string.c:428`. There is no kernel-doc; `strnlen(3)` is used.
- **Pre:** none, and `s` need not be NUL-terminated.
- **Post:** `RAX = K`, where `K ≤ count` is the stop index under "`i = count` or `m[s⊕i] = 0`".
  That is, `RAX = min(count, L)`, where `L` is the index of the first NUL.
- **Reads (source):** only `s[0, K]`, and never `s[count]`.

### `strcmp(const char *cs, const char *ct) → int`
- **Source:** kernel-doc at `lib/string.c:278` ("Compare two strings") gives no return-value
  contract, so the result comes from **(source)**.
- **Post:** let `K` be the stop index under "`cs[K] ≠ ct[K]` or `cs[K] = 0`". If
  `cs[K] = ct[K]` (so both are 0), then `EAX = 0`. Otherwise `EAX = −1` when `cs[K] < ct[K]` as
  unsigned bytes, and `EAX = 1` otherwise.
- **Difference from libc:** the kernel returns exactly −1, 0 or 1 **(source)**, while
  `strcmp(3)` promises only a sign. Our theorem states the exact value.

### `strncasecmp(const char *s1, const char *s2, size_t len) → int`
- **Source:** kernel-doc at `lib/string.c:40` ("Case insensitive, length-limited string
  comparison") gives no return-value contract, so the result comes from **(source)**.
- **`tl(c)`:** the kernel's `tolower`, which reads the `_ctype` table. It adds 32 to bytes in
  `'A'..'Z'`, `0xC0..0xD6` and `0xD8..0xDE`, and returns every other byte unchanged. These are
  the Latin-1 capitals, read off the 6.18.67 `_ctype` table.
- **Post:**
  - If `len = 0`, then `EAX = 0`.
  - Otherwise let `K < len` be the stop index under "`s1[K] = 0` or `s2[K] = 0` or
    `tl(s1[K]) ≠ tl(s2[K])`". If there is none, `EAX = 0`.
  - If `s1[K] = 0` or `s2[K] = 0`: `EAX = s1[K] − s2[K]`, using the raw bytes as ints.
  - Otherwise: `EAX = tl(s1[K]) − tl(s2[K])`.
- **Pre:** the `_ctype` table is in memory, if the lift reads it.
- **Difference from libc:** case folding is Latin-1, not locale-dependent ASCII. The result is
  a difference, not just a sign. At a NUL the other byte is not case-folded, so
  `strncasecmp("", "A", 1) = −65`, not −97 **(source)**.

### `strspn(const char *s, const char *accept) → size_t`
- **Source:** kernel-doc at `lib/string.c:445`: the length of the initial part of `s` made only
  of bytes in `accept`.
- **Accept set:** the bytes `accept[0, A)`, where `A` is the index of `accept`'s NUL. The NUL
  itself is never a member, because the scan stops at `s`'s NUL first.
- **Post:** `RAX = K`, where `K` is the stop index under "`s[K] = 0` or `s[K] ∉ accept-set`".
- **Pre:** `accept` is NUL-terminated.

### `strcspn(const char *s, const char *reject) → size_t`
- **Source:** kernel-doc at `lib/string.c:464`.
- **Post:** `RAX = K`, where `K` is the stop index under "`s[K] = 0` or `s[K] ∈ reject-set`".
- **Pre:** `reject` is NUL-terminated.

### `strpbrk(const char *cs, const char *ct) → char *`
- **Source:** kernel-doc at `lib/string.c:483`: find the first occurrence of a set of
  characters. The NULL result comes from **(source)**.
- **Post:** take `K` as for `strcspn(cs, ct)`. `RAX = cs ⊕ K` if `cs[K] ≠ 0`, and `RAX = 0`
  (NULL) otherwise.

### `strchr(const char *s, int c) → char *`, `strchrnul`, `strnchr`, `strrchr`
- **Source:** `lib/string.c` (no kernel-doc; `strchr(3)`, `strrchr(3)` and the code are used).
  `c` is compared as `(char)c`, i.e. `c mod 2^8`. Byte `i` of `s` is `m[s + i]` (address mod 2^64).
- **Pre:** none (partial correctness: the statements speak only about the bytes scanned).
- **Post (`strchr`):** `RAX = s ⊕ k` with `s[0,k)` free of NUL and of `c`, and `s[k] = c`; or
  `RAX = 0`, `c mod 2^8 ≠ 0`, and the string ends (NUL) before any `c`. Searching for `'\0'`
  returns the terminator, as in `strchr(3)`.
- **Post (`strchrnul`):** `RAX = s ⊕ k`, `s[0,k)` free of NUL and `c`, `s[k] ∈ {0, c}`.
- **Post (`strnchr(s, count, c)`):** first `c` at `k < count` before any NUL, or `RAX = 0` when
  `count` bytes or the string's NUL come first (a NUL stops the scan only if `c ≠ 0`).
- **Post (`strrchr`):** with `K` the length of `s`, `RAX` is `s ⊕ j` for the largest `j ≤ K`
  with `s[j] = c` (so `c = 0` finds the terminator), or `0` if there is none.
- Memory is unchanged in all four.

### `memchr(const void *s, int c, size_t n) → void *`, `memscan(void *addr, int c, size_t size) → void *`
- **Source:** `lib/string.c` (kernel-doc: "Find a character in an area of memory"; memscan:
  "returns the address of the first occurrence of c, or 1 byte past the area if c is not found").
- **Pre:** none.
- **Post (`memchr`):** `RAX = s ⊕ k` for the first `k < n` with `s[k] = c mod 2^8`, or `RAX = 0`
  if no byte of `s[0,n)` equals it.
- **Post (`memscan`):** `RAX = s ⊕ k` for the first such `k < size`, or `RAX = s ⊕ size`.
- Memory is unchanged.

### `strcpy(char *dest, const char *src) → char *`, `stpcpy`
- **Source:** `lib/string.c` (no kernel-doc; `strcpy(3)`, `stpcpy(3)`).
- **Pre:** `src` has a NUL at `K` (`src[0,K)` nonzero, `src[K] = 0`); `dest[0,K]` and `src[0,K]`
  do not overlap (C's `__restrict__` for stpcpy; for strcpy, overlap is undefined in `strcpy(3)`).
- **Post:** `dest[i] = src[i]` for `i ≤ K`, every other byte unchanged (`memi … (K+1)`, `lk_copy.v`).
  `strcpy` returns `dest`; `stpcpy` returns `dest + K`, the copied NUL.

### `strreplace(char *str, char old, char new) → char *`
- **Source:** `lib/string_helpers.c` (kernel-doc: "Replace all occurrences of character in
  string", "Return: pointer to the string @str itself").
- **Pre:** `str` has a NUL at `K`.
- **Post:** each `str[i]`, `i < K`, equal to `(char)old` becomes `(char)new`; nothing else changes
  (`repi`). `RAX = str`.

### `skip_spaces(const char *str) → char *`
- **Source:** `lib/string_helpers.c` (kernel-doc: "Removes leading whitespace from @str",
  returns a pointer to the first non-whitespace character).
- **Pre:** the `_ctype` table's `_S` bit marks exactly bytes 9–13, 32 and 160 (`ctype_s`), as in
  `lib/ctype.c`.
- **Post:** `RAX = s ⊕ k` with `s[0,k)` white space and `s[k]` not. Memory is unchanged.

### `memchr_inv(const void *start, int c, size_t bytes) → void *`
- **Source:** kernel-doc at `lib/string.c:838`: the address of the first byte other than `c`,
  or NULL if every byte is `c`.
- **Post:** with `v = c mod 256`: `RAX = start ⊕ i` for the least `i < bytes` such that
  `m[start⊕i] ≠ v`. If no such `i` exists, `RAX = 0`.
- **Reads (source):** within `start[0, bytes)`; the aligned 8-byte loads stay in range.
- **Pre:** `start + bytes ≤ 2^64` (no wrap), so a returned address is never 0 by accident.

### `sized_strscpy(char *dest, const char *src, size_t count) → ssize_t`
(This is the out-of-line body of the `strscpy` macro.)
- **Source:** kernel-doc of `strscpy` at `include/linux/string.h:92`. It copies as much of
  `src` as fits and always NUL-terminates unless the size is 0. It returns the number of
  characters copied, not counting the NUL, or `-E2BIG` if the size is 0 or the copy was
  truncated. Overlapping buffers are undefined behaviour.
- **Pre:**
  - `count ≤ INT_MAX`. Larger counts go through `WARN_ON_ONCE`, which is a `ud2` trap. The lift
    models `ud2` as `Exn 6` (#UD; see `lifter/postprocess.py`), so that path ends the trace with
    an exception and gets a `False` invariant under this precondition. The kernel's #UD
    handler would resume after the `ud2` and return −E2BIG; those three instructions are not
    in the lift, since Ghidra's flow analysis stops at `ud2`.
  - `dest[0, count)` and `src[0, count)` are disjoint.
- **Post:**
  - If `count = 0`: `RAX = −7`, and nothing is written.
  - Otherwise let `K` be the stop index under "`K = count − 1` or `src[K] = 0`".
  - If `src[K] = 0`: `RAX = K`, and `dest[i] = src[i]` for `i ≤ K`.
  - Otherwise (truncated): `RAX = −7` (`-E2BIG`), `dest[i] = src[i]` for `i < count − 1`, and
    `dest[count − 1] = 0`.
  - In both cases, bytes of `dest[0, count)` beyond the terminator are either unchanged or set
    to 0 **(source)**. The word-at-a-time path stores whole 8-byte words, with the bytes after
    the NUL masked to 0. Memory outside `dest[0, count)` is unchanged.
- **Reads (source):** on x86_64 (`CONFIG_DCACHE_WORD_ACCESS`), `load_unaligned_zeropad` may read
  up to 7 bytes past `src`'s NUL. Picinae memory never faults, so this needs no precondition.
  The real kernel relies on a fault fixup that the model does not cover.

---

### `ucs2_strnlen(const ucs2_char_t *s, size_t maxlength) → unsigned long`, `ucs2_strlen`, `ucs2_strsize`
- **Source:** `lib/ucs2_string.c` (no kernel-doc; read from the code). A unit is the
  little-endian 16-bit word at `s + 2i`.
- **Pre:** none.
- **Post (`ucs2_strnlen`):** `RAX = min(maxlength, L)` where `L` is the index of the first 0 unit.
- **Post (`ucs2_strlen`):** `ucs2_strnlen(s, ~0UL)`, i.e. `min(2^64 - 1, L)`.
- **Post (`ucs2_strsize`):** `2 · ucs2_strnlen(s, maxlength / 2)` (bytes, not units).
- Memory is unchanged.

## Parsing (`lib/hexdump.c`, `lib/net_utils.c`, `lib/kstrtox.c`)

### `hex_to_bin(unsigned char ch) → int`
- **Source:** kernel-doc at `lib/hexdump.c:46`. It returns the value of one hex digit, or −1
  for bad input, and is written with no data-dependent branches or memory accesses.
- **Pre (found in the binary):** `EDI = ch` zero-extended to 32 bits, i.e. `RDI mod 2^32 < 256`.
  GCC zero-extends `DIL` for one half of the computation but applies `and $0xdf` to all of
  `EDI` for the other, so it relies on callers extending the `unsigned char` to 32 bits. The
  psABI leaves those bits unspecified; GCC and Clang callers do extend them.
- **Post:** `EAX = ch − '0'` for `'0'..'9'`, `ch − 'a' + 10` for `'a'..'f'`,
  `ch − 'A' + 10` for `'A'..'F'`, and `0xffffffff` (−1) otherwise; upper half of RAX is 0.
- **Extra (not yet proved):** the constant-time claim as a separate theorem: the lifted
  program has no conditional jump and no load other than the RET's.

### `hex2bin(u8 *dst, const char *src, size_t count) → int`
- **Source:** kernel-doc at `lib/hexdump.c:63`. It converts a hex string to binary and returns 0
  on success, or `-EINVAL` on bad input.
- **Post:** let `J` be the number of leading pairs `(src[2i], src[2i+1])`, with `i < count`, in
  which both bytes are hex digits.
  - If `J = count`: `EAX = 0`, and `dst[i] = 16·h(src[2i]) + h(src[2i+1])` for `i < count`.
  - Otherwise: `EAX = −22`, and only `dst[0, J)` is written, with the same values.
- **Pre:** `dst[0, count)` is disjoint from `src[0, 2·count)`.
- **Doc vs. code:** the doc does not mention that a failed call has already written `dst[0, J)`
  **(source)**. Callers cannot assume `dst` is untouched on `-EINVAL`.

### `bin2hex(char *dst, const void *src, size_t count) → char *`
- **Source:** kernel-doc at `lib/hexdump.c:87`, plus **(source)** for the result and the lack of
  a NUL.
- **Post:** for `i < count`, `dst[2i] = "0123456789abcdef"[src[i] >> 4]` and
  `dst[2i+1] = "0123456789abcdef"[src[i] & 15]`. `RAX = dst ⊕ 2·count`.
- **Pre:** the two buffers are disjoint, and `hex_asc` is in memory if the lift reads it.
- **Note:** lowercase only, and no NUL terminator is written **(source)**.

### `mac_pton(const char *s, u8 *mac) → bool`
- **Source:** there is no kernel-doc, so this comes from **(source)** `lib/net_utils.c:8`.
- **Valid:** `s[0, 17)` has the form `XX:XX:XX:XX:XX:XX`, where each `X` passes `isxdigit`
  (ASCII `0-9a-fA-F` in `_ctype`), the separators are exactly `':'`, and none of the 17 bytes is
  NUL.
- **Post:**
  - If valid: `AL = 1`, and `mac[i] = 16·h(s[3i]) + h(s[3i+1])` for `i < 6`.
  - Otherwise: `AL = 0`, and `mac` is untouched. The source comment says it does not dirty the
    result unless the string is a valid MAC.
- **Note:** bytes after `s[16]` are not examined, so `"00:11:22:33:44:55junk"` is accepted.
  Lowercase and uppercase may be mixed.

### `_parse_integer_fixup_radix(const char *s, unsigned int *base) → const char *`
- **Source:** there is no kernel-doc, so this comes from **(source)** `lib/kstrtox.c:25`.
- **Post:** let `b0 = *base` (32 bits) on entry.
  - If `b0 = 0`, the new base `b` is 16 when `s[0] = '0'`, `s[1] | 0x20 = 'x'` and `s[2]` is a
    hex digit (`isxdigit`, the `_ctype` bits `0x44`); it is 8 when `s[0] = '0'` otherwise, and
    10 otherwise. `*base := b` is stored.
  - If `b0 ≠ 0`, then `b = b0` and memory is unchanged.
  - `RAX = s + 2` if `b = 16`, `s[0] = '0'` and `s[1] | 0x20 = 'x'`; otherwise `RAX = s`.
- **Pre:** the `_ctype` table marks exactly `0-9a-fA-F` with a bit of `0x44`. `s[0, 2)` is
  disjoint from `*base`, since the code reads `s[0]` and `s[1]` again after the store.
- **Note:** with `base = 16` given explicitly, a `"0x"` prefix is skipped even if no hex digit
  follows it **(source)**.

### `_parse_integer_limit(const char *s, unsigned int base, unsigned long long *p, size_t max_chars) → unsigned int`
- **Source:** there is no kernel-doc, so this comes from **(source)** `lib/kstrtox.c:52`.
- **Post:** let `b = base` (32 bits). A digit is `'0'..'9'` (value `c - '0'`) or a character
  whose `_tolower` is `'a'..'f'` (value `c - 'a' + 10`), and it counts only if its value is `< b`.
  There is a `D ≤ max_chars` such that:
  - `s[0, D)` are digits, and either `D = max_chars` or `s[D]` is not a digit;
  - `*p` (8 bytes) `= V mod 2^64`, where `V` is the exact value of `s[0, D)` in base `b`;
  - `EAX = D | KSTRTOX_OVERFLOW` (bit 31) exactly when `V ≥ 2^64`, otherwise `EAX = D`;
  - memory is otherwise changed only in the two stack slots where RBP and RBX are saved, and
    RSP, RBX and RBP are restored.
- **Pre:** `b ≤ 16`. The source checks overflow with `res > div_u64(ULLONG_MAX - val, base)`,
  which this proof shows to be exact for these bases. `max_chars < 2^31`. `s[0, max_chars)` and
  `*p` are disjoint from the 16 bytes below RSP.
- **Note:** `_tolower` is the bit trick `c | 0x20`, so for example `'F'` and `'f'` both count.
  The proof checks the classification on all 256 bytes.

### `kstrtoull(const char *s, unsigned int base, unsigned long long *res) → int`
(A 13-byte stub: skip one `'+'`, then tail-call the static `_kstrtoull`, which calls
`_parse_integer_fixup_radix` and `_parse_integer`.)
- **Source:** kernel-doc at `lib/kstrtox.c`, just above `kstrtoull`. The string must be
  NUL-terminated and may end in a single newline. A leading `'+'` is allowed, `'-'` is not. The
  base is at most 16, and base 0 means auto-detect (`0x` → 16, leading `0` → 8, else 10). The
  function returns 0 on success, `-ERANGE` on overflow and `-EINVAL` on a parse error, and
  writes `*res` only on success.
- **Pre:** `base ≤ 16`. For `base > 16` the overflow check is not exact **(source)**.
- **Post:** with `s' = s + 1` if `s[0] = '+'` and `s' = s` otherwise:
  - Base: if `base = 0`, base 16 when `s'` starts with `0x`/`0X` followed by a hex digit, base 8
    when it starts with `'0'`, base 10 otherwise.
  - The `0x` prefix is skipped when the base is 16.
  - Then `D` is the stop index of the digits valid in that base.
  - `EAX = −34` if the digits' value is ≥ 2^64.
  - Otherwise `EAX = −22` if `D = 0`, or if what follows the digits is neither `"\0"` nor
    `"\n\0"`.
  - Otherwise `EAX = 0` and `*res` (8 bytes) holds the value.
  - `*res` is written only when `EAX = 0`.
- **Doc vs. code:** with `base = 1`, `"0"` parses as 0, and a valid digit is `< base`
  **(source)**. The doc's "maximum supported base is 16" names no minimum. This gets its own
  theorem, not a bug report.

### `kstrtou8(const char *s, unsigned int base, u8 *res) → int`
- **Source:** **(source)** `lib/kstrtox.c:307`. The `/** */` comment just above it belongs to
  `kstrtoint`, and `kstrtou8` has no doc of its own. The `kstrtoull` doc above applies.
- **Post:** call `kstrtoull(s, base, &tmp)`, where `tmp` is a stack slot. If it fails, return its
  result. Otherwise return `-ERANGE` if `tmp > 255`. Otherwise write `*res = tmp` (one byte) and
  return 0.
- **Proof:** composes with the `kstrtoull` theorem through its call contract.

---

## Arithmetic (`lib/bcd.c`, `lib/math/`)

### `_bcd2bin(unsigned char val) → unsigned`
- **Source:** **(source)** `lib/bcd.c:5`, no doc.
- **Post:** with `v = DIL`: `EAX = (v & 15) + 10·(v >> 4)`.
- **Note:** the input is not validated, so `0xff` gives 165 and `0x1a` gives 20. For valid BCD
  this is the decimal value.

### `_bin2bcd(unsigned val) → unsigned char`
- **Source:** **(source)** `lib/bcd.c:11`, no doc.
- **Post (exact):** with `t = (val·103 mod 2^32) >> 10`:
  `AL = ((t << 4) | (val − 10·t)) mod 256`, computed in 32-bit arithmetic.
- **Post (meaning):** for `val ≤ 99`, `AL = 16·⌊val/10⌋ + (val mod 10)`, the packed BCD. I
  checked this for all of `0..99`. The divide-by-10 trick is exact only for `val ≤ 178`, and
  results for `val ≥ 100` are not BCD (100 → `0xa0`).

### `int_sqrt(unsigned long x) → unsigned long`
- **Source:** kernel-doc at `lib/math/int_sqrt.c:20`: computes `floor(sqrt(x))`.
- **Post:** `RAX² ≤ x < (RAX + 1)²`, for every 64-bit `x`.
- **Note:** uses `__fls`, which compiles to `BSR`. It needs the lifter's loop-free `BSR`.

### `int_pow(u64 base, unsigned int exp) → u64`
- **Source:** kernel-doc at `lib/math/int_pow.c:19`: computes `pow(base, exp)`.
- **Post:** `RAX = base^exp mod 2^64`, where `exp = ESI`.
- **Doc vs. code:** the doc does not mention that the result wraps mod 2^64 **(source)**.

---

## Bit operations

### `__sw_hweight32(unsigned int w) → unsigned int`
- **Source:** **(source)** `arch/x86/lib/hweight.S`. On x86_64 this is assembly, not
  `lib/hweight.c`.
- **Post:** `EAX = popcount(EDI)`, and RAX's upper half is 0.
- **Calling convention (stronger than the ABI):** every register except RAX and the flags is
  preserved, including the caller-saved RDX. Call sites patched by the popcount ALTERNATIVE
  rely on this. The `push`/`pop rdx` makes it hold.

### `__sw_hweight64(unsigned long w) → unsigned long`
- **Source:** **(source)** `arch/x86/lib/hweight.S`.
- **Post:** `RAX = popcount(RDI)`. Every register except RAX and the flags is preserved,
  including RDI and RDX.

### `_find_next_bit(const unsigned long *addr, unsigned long nbits, unsigned long start) → unsigned long`
- **Source:** kernel-doc of the `find_next_bit` wrapper in `include/linux/find.h`. It returns
  the number of the next set bit, or the size if no bits are set. The `start ≥ nbits` case
  comes from **(source)** `lib/find_bit.c` (`FIND_NEXT_BIT`).
- **Bit `i`:** `(m64[addr ⊕ 8·⌊i/64⌋] >> (i mod 64)) & 1`, where `m64` is a little-endian 64-bit
  load.
- **Post:** if `start ≥ nbits`, `RAX = nbits`. Otherwise `RAX` is the least `i` with
  `start ≤ i < nbits` and bit `i` set, or `nbits` if there is none.
- **Reads (source):** only the words that hold bits `start .. min(answer, nbits − 1)`.

### `__bitmap_and(unsigned long *dst, const unsigned long *b1, const unsigned long *b2, unsigned int bits) → bool`
- **Source:** **(source)** `lib/bitmap.c:229`. The `bitmap_and` kernel-doc in
  `include/linux/bitmap.h` says only "returns true if the result is non-zero".
- **Post:**
  - With `n = bits` (32-bit) and `q = ⌊n/64⌋`: for `k < q`, `dst[k] = b1[k] & b2[k]`.
  - If `n mod 64 ≠ 0`, `dst[q] = b1[q] & b2[q] & (2^(n mod 64) − 1)`; the whole word is written
    and its upper bits are 0.
  - `AL = 1` if any written word is nonzero, and 0 otherwise.
  - No other memory changes.
- **Pre:** `dst` either equals `b1` or `b2`, or is disjoint from both over the words used. The
  in-place form is allowed because each word is read before its own write.

### `__bitmap_andnot`
- **Source:** `lib/bitmap.c`; `bitmap.h`: "bitmap_andnot(dst, src1, src2, nbits) *dst = *src1 & ~(*src2)", returns true if the result is non-zero.
- **Pre/Post:** as `__bitmap_and`, with result word `b1[k] & ~b2[k]`.

### `__bitmap_or`, `__bitmap_xor`, `__bitmap_complement`
- **Source:** `lib/bitmap.c` (no kernel-doc for the `__` helpers; `include/linux/bitmap.h`
  documents `bitmap_or` etc. as "*dst = *src1 | *src2"). `nbits` is `unsigned int`.
- **Pre:** each source is `dst` itself or disjoint from `dst[0, 8W)`, `W = BITS_TO_LONGS(nbits)`.
- **Post:** word `k < W` of `dst` is the operation on the original source words (whole words:
  bits past `nbits` in the last word are computed as well); nothing outside `dst[0, 8W)` is
  written (`writtenf`, `lk_bitmap.v`).

### `__bitmap_replace`
- **Source:** `lib/bitmap.c` (`dst[k] = (old[k] & ~mask[k]) | (new[k] & mask[k])`); `bitmap.h`: "bitmap_replace(dst, old, new, mask, nbits) *dst = (*old & ~(*mask)) | (*new & *mask)".
- **Pre:** `old`, `new`, `mask` each `dst` or disjoint from it.
- **Post:** the `BITS_TO_LONGS(nbits)` words of `dst` as above; nothing else written.

### `__bitmap_equal`, `__bitmap_intersects`, `__bitmap_subset`, `__bitmap_or_equal` → bool
- **Source:** `lib/bitmap.c`; `bitmap.h`: "bitmap_equal(src1, src2, nbits) Are *src1 and *src2
  equal?", "bitmap_intersects ... Do *src1 and *src2 overlap?", "bitmap_subset ... Is *src1 a
  subset of *src2?", "bitmap_or_equal ... Does (*src1 | *src2) == *src3?".
- **Pre:** none.
- **Post:** `AL = 1` iff the property holds on the first `nbits` bits: the `nbits/64` full
  words compared whole, and the low `nbits mod 64` bits of the next word under the mask. Memory is
  unchanged.

### `__bitmap_weight(const unsigned long *bitmap, unsigned int bits) → unsigned int`
- **Source:** **(source)** `lib/bitmap.c:338` (`BITMAP_WEIGHT`).
- **Post:** `EAX` is the number of set bits among bits `0 .. bits − 1`.
- **Note:** `hweight_long` is an ALTERNATIVE site: `call __sw_hweight64` in the image, rewritten
  to `popcnt` at boot on CPUs that have it. The proof covers the image as built, composing with
  the `__sw_hweight64` theorem. A separate small lemma shows `popcnt` gives the same result.

---

## Search and hashing

### `bsearch(const void *key, const void *base, size_t num, size_t size, cmp_func_t cmp) → void *`
- **Source:** comment at `lib/bsearch.c:31`. The array must already be in ascending order under
  `cmp`. The algorithm comes from **(source)** `__inline_bsearch` in `include/linux/bsearch.h`.
- **Comparator contract:** `cmp` is reached by an indirect call. It is modelled as a function
  `f` from element index to a signed int, with a call contract: called with
  `RDI = key, RSI = base ⊕ i·size`, it returns `EAX = f(i)` and preserves the callee-saved
  registers and the memory `bsearch` relies on. A satisfiability witness goes with it, as in
  the glibc `bsearch` proof.
- **Post (no sortedness needed):** if `RAX ≠ 0`, then `RAX = base ⊕ i·size` for some `i < num`
  with `f(i) = 0`.
- **Post (under sortedness):** if `f` is monotone (≥ 0 on a prefix, ≤ 0 after it) and some
  `f(i) = 0`, then `RAX ≠ 0`. Equivalently, a NULL result means no element compares equal.
- **Pre:** `num·size` does not wrap.

### `glob_match(const char *pat, const char *str) → bool`
(A 7-byte stub that tail-calls the static `glob_match_str(pat, str, NULL)`.)
- **Source:** kernel-doc at `lib/glob.c`. It matches a shell-style pattern against the whole
  string and claims to be equivalent to `!fnmatch(pat, str, 0)`. The metacharacters are `?`,
  `*`, `[` and `\`; classes use `!`, `-` and `]`; `/` and a leading `.` are not special; and an
  unclosed `[` is matched literally.
- **Post:** `AL = 1` iff `glob_ref(pat, str)`, where `glob_ref` is an executable reference
  matcher written in Rocq from the documented rules, and `AL = 0` otherwise.
- **Doc vs. code (to check):** quirks that `fnmatch(3)` may treat differently, read off
  **(source)**:
  1. A trailing `\` acts like a NUL, so `"abc\"` matches `"abc"`.
  2. A range `[b-a]` matches nothing.
  3. A class may contain a NUL-adjacent `-`.

  Each one will be tested against glibc `fnmatch` before being claimed as a discrepancy.

### `strncmp`
- **Source:** `lib/string.c` kernel-doc: "strncmp - Compare two length-limited strings"; the loop returns `c1 < c2 ? -1 : 1` on the first unsigned-char mismatch, 0 at a NUL or after `count` bytes.
- **Pre:** none (partial correctness; addresses mod 2^64).
- **Post:** `strncmp_post` (see the proof header).

### `memcmp`
- **Source:** `lib/string.c` kernel-doc: "memcmp - Compare two areas of memory"; returns the difference of the first differing bytes as unsigned char, 0 if the areas are equal. The word-at-a-time path is the `CONFIG_HAVE_EFFICIENT_UNALIGNED_ACCESS` variant.
- **Pre:** none (partial correctness; addresses mod 2^64).
- **Post:** `memcmp_post`: RAX = (p[i] - q[i]) mod 2^32 at the first mismatch i < n, else 0.

### `strcasecmp`
- **Source:** `lib/string.c`: `do { c1 = tolower(*s1++); c2 = tolower(*s2++); } while (c1 == c2 && c1 != 0); return c1 - c2;`; `tolower` from `include/linux/ctype.h` (`isupper(c) ? c - 'A' + 'a' : c`, `isupper` = `_ctype[c] & _U`).
- **Pre:** none (partial correctness).
- **Post:** `strcasecmp_post`: RAX = (c1 - c2) mod 2^32 at the first index where the lowered bytes differ or s1's lowered byte is NUL.

### `strcat`
- **Source:** `lib/string.c` kernel-doc: "strcat - Append one %NUL-terminated string to another"; returns dest.
- **Pre:** dest is a string of length L, src a string of length K, and dest+L[0, K+1) is disjoint from src[0, K+1).
- **Post:** RAX = dest; memory = src[0..K] copied to dest+L, nothing else changed.

### `strncat`
- **Source:** `lib/string.c` kernel-doc: "strncat - Append a length-limited, C-string to another ... Note that in contrast to strncpy(), strncat() ensures the result is terminated."
- **Pre:** dest a string of length L, src a string of length K, dest+L[0, min(K,n)+1) disjoint from src[0, min(K,n)+1).
- **Post:** RAX = dest; n = 0: memory unchanged; K < n: src[0..K] at dest+L; else src[0..n-1] at dest+L and NUL at dest+L+n.

### `ucs2_strncmp`
- **Source:** `lib/ucs2_string.c`: the loop returns 0 when len reaches 0, -1 if *a < *b, 1 if *a > *b, 0 at a common NUL.
- **Pre:** none (partial correctness).
- **Post:** `ucs2_strncmp_post` (see the proof header).

### `bcmp`
- **Source:** `lib/string.c`: `int bcmp(const void *a, const void *b, size_t len) { return memcmp(a, b, len); }`.
- **Pre:** none.
- **Post:** reaches memcmp's entry with memory, RDI, RSI, RDX, RSP unchanged.

### `sysfs_streq`
- **Source:** `lib/string.c` kernel-doc: "sysfs_streq - return true if strings are equal, modulo trailing newline"; the source's three return-true conditions are the three cases of `streq_at`.
- **Pre:** none (partial correctness).
- **Post:** AL = `streq_at` at the first index where s1 ends or the strings differ.

### `iter_div_u64_rem`
- **Source:** `lib/math/div64.c` (`__iter_div_u64_rem` in `include/linux/math64.h`): "Iterative div/mod for use when dividend is not expected to be much bigger than divisor."
- **Pre:** none (d = 0 never returns).
- **Post:** memory = m with u64 at rem := a mod d; RAX = (a / d) mod 2^32.

### `crc_ccitt`
- **Source:** `lib/crc/crc-ccitt.c` kernel-doc: "crc_ccitt - recompute the CRC (CRC-CCITT variant) for the data buffer"; loop `crc = crc_ccitt_byte(crc, *buffer++)` = `(crc >> 8) ^ crc_ccitt_table[(crc ^ c) & 0xff]`.
- **Pre:** none.
- **Post:** AX = the fold over the len bytes, starting from crc.

### `crc32_be`
- **Source:** `lib/crc/crc32.c` (`crc32_be_base`): `crc = (crc << 8) ^ crc32table_be[(crc >> 24) ^ *p++]`; this build has no arch override, so `crc32_be` is the base loop.
- **Pre:** none.
- **Post:** RAX = the 32-bit fold over the len bytes, starting from crc.

### `strsep`
- **Source:** `lib/string.c` kernel-doc: "strsep - Split a string into tokens ... strsep() updates @s to point after the token, ready for the next call."
- **Pre:** `nowrap` for ct and for *s (no string byte at address 0).
- **Post:** `strsep_post` (see the proof header).

### `rb_first_postorder`
- **Source:** `lib/rbtree.c`: `rb_first_postorder` returns `rb_left_deepest_node(root->rb_node)` or NULL; `rb_left_deepest_node` loops `if (node->rb_left) node = node->rb_left; else if (node->rb_right) node = node->rb_right; else return node;`.
- **Pre:** none (partial correctness).
- **Post:** RAX = 0 for an empty tree, else a node r with `deepest m root->rb_node r`.

### `rb_next_postorder`
- **Source:** `lib/rbtree.c`: `rb_next_postorder`.
- **Pre:** none (partial correctness).
- **Post:** `rb_next_postorder_post` (see the proof header).

### `rb_next`
- **Source:** `lib/rbtree.c`: `rb_next`.
- **Pre:** none (partial correctness).
- **Post:** `rb_next_post` (see the proof header).

### `rb_prev`
- **Source:** `lib/rbtree.c`: `rb_prev`.
- **Pre:** none (partial correctness).
- **Post:** `rb_prev_post` (see the proof header).

### `xxh64_reset`
- **Source:** `lib/xxhash.c`: `xxh64_reset` (memset, then v1 = seed + PRIME64_1 + PRIME64_2, v2 = seed + PRIME64_2, v3 = seed, v4 = seed - PRIME64_1, then memcpy to statePtr).
- **Pre:** none.
- **Post:** memory = the 10 state words written; RSP unchanged.

### `ucs2_utf8size`
- **Source:** `lib/ucs2_string.c`: `ucs2_utf8size` adds 1 if c < 0x80, 2 if c < 0x800, else 3, per character up to the NUL.
- **Pre:** none (partial correctness).
- **Post:** RAX = the summed UTF-8 length mod 2^64.

### `kstrtobool`
- **Source:** lib/kstrtox.c:351
- **Pre:** s is NULL, or s[0] is readable; if s[0] is o or O, s[1] is readable; when the result is valid, res is writable
- **Post:** s = NULL gives -EINVAL with memory unchanged. Otherwise the result follows the switch: e E y Y t T 1 store 1, d D n N f F 0 store 0, o/O then n/N stores 1, o/O then f/F stores 0 (each returns 0); anything else returns -EINVAL with memory unchanged.

### `__bitmap_set`
- **Source:** lib/bitmap.c:390
- **Pre:** len + 64 <= 2^31; 8*longs(start+len) < 2^64; the bitmap words touched are writable
- **Post:** Bits start..start+len-1 are set: word k becomes word .| bitsw start (start+len) k; no other byte changes.

### `__bitmap_clear`
- **Source:** lib/bitmap.c:411
- **Pre:** len + 64 <= 2^31; 8*longs(start+len) < 2^64; the bitmap words touched are writable
- **Post:** Bits start..start+len-1 are cleared: word k becomes word .& lnot (bitsw start (start+len) k); no other byte changes.

### `uuid_is_valid`
- **Source:** lib/uuid.c:89
- **Pre:** The bytes s[0..i] are readable, where i is the first bad index (all 36 if valid)
- **Post:** rax = 1 iff the 36 characters are a UUID string (dashes at 8, 13, 18, 23, _ctype hex digits elsewhere); otherwise rax = 0 with the first bad index identified.

### `ucs2_strscpy`
- **Source:** lib/ucs2_string.c
- **Pre:** count <= 0x3fffffff; dst[0,2count) and src[0,2count) do not overlap; both are accessible
- **Post:** Returns K and copies src[0..K] including the NUL when the NUL is at K < count; otherwise returns -E2BIG with count characters copied and the last one set to 0; count = 0 gives -E2BIG with memory unchanged.

### `_find_first_bit`
- **Source:** lib/find_bit.c:100
- **Pre:** size + 64 <= 2^64; the words up to the first nonzero one (or up to size) are readable
- **Post:** Returns the first set bit index, or size if none below size.

### `_find_first_zero_bit`
- **Source:** lib/find_bit.c
- **Pre:** size + 64 <= 2^64; the words up to the first non-full one (or up to size) are readable
- **Post:** Returns the first clear bit index, or size if none below size.

### `_find_first_and_bit`
- **Source:** lib/find_bit.c:111
- **Pre:** size + 64 <= 2^64; the words read are readable
- **Post:** Returns the first index set in both bitmaps, or size if none below size.

### `_find_first_andnot_bit`
- **Source:** lib/find_bit.c
- **Pre:** size + 64 <= 2^64; the words read are readable
- **Post:** Returns the first index set in a1 and clear in a2, or size if none below size.

### `_find_next_zero_bit`
- **Source:** lib/find_bit.c
- **Pre:** size + 64 <= 2^64; the words read are readable
- **Post:** Returns the first clear bit index >= start, or size if none below size (size if start >= size).

### `_find_next_and_bit`
- **Source:** lib/find_bit.c:185
- **Pre:** size + 64 <= 2^64; the words read are readable
- **Post:** Returns the first index >= start whose bit is set in both a1 and a2, or size if none below size (size if start >= size).

### `_find_next_or_bit`
- **Source:** lib/find_bit.c:203
- **Pre:** size + 64 <= 2^64; the words read are readable
- **Post:** Returns the first index >= start whose bit is set in a1 or a2, or size if none below size (size if start >= size).

### `_find_next_andnot_bit`
- **Source:** lib/find_bit.c:194
- **Pre:** size + 64 <= 2^64; the words read are readable
- **Post:** Returns the first index >= start whose bit is set in a1 and clear in a2, or size if none below size (size if start >= size).

### `_find_last_bit`
- **Source:** lib/find_bit.c:221
- **Pre:** size + 64 <= 2^64; the words read are readable
- **Post:** Returns the index of the last set bit below size, or size if none (every bit below size is clear).

### `gcd`
- **Source:** lib/math/gcd.c:50
- **Pre:** none (all 64-bit a, b)
- **Post:** Returns N.gcd a b; gcd(a,0) = a, gcd(0,b) = b.

### `reciprocal_value`
- **Source:** lib/math/reciprocal_div.c:17
- **Pre:** 2 <= d
- **Post:** Returns the packed struct {m = (2^32 (2^l - d)/d + 1) mod 2^32, sh1 = min(l,1), sh2 = max(l-1,0)}, l = fls(d-1).

### `rb_replace_node`
- **Source:** lib/rbtree.c:541
- **Pre:** victim and new 24-byte nodes disjoint
- **Post:** Memory = copy *new = *victim, rb_set_parent(left,new), rb_set_parent(right,new), then parent's child pointer (or root) := new.

### `rb_replace_node_rcu`
- **Source:** lib/rbtree.c:558
- **Pre:** victim and new 24-byte nodes disjoint
- **Post:** Same memory postcondition as rb_replace_node.

### `plist_del`
- **Source:** lib/plist.c:122
- **Pre:** none
- **Post:** Memory = optional list_add(next->prio_list, node->prio_list), list_del_init(node->prio_list) if non-empty, then list_del_init(node->node_list).

### `prandom_u32_state`
- **Source:** lib/random32.c:53
- **Pre:** none (state readable/writable)
- **Post:** state words updated to TAUSWORTHE(s_i, a_i, b_i, c_i, d_i); returns xor of the new words

### `intlog2`
- **Source:** lib/math/int_log.c:51
- **Pre:** value != 0
- **Post:** returns (msb<<24) + (logtable[e]<<8) + interpolation (u32), msb = log2 value

### `crc16(u16 crc, const u8 *p, size_t len) → u16`
- **Source:** kernel-doc at `lib/crc/crc16.c:48`: returns the updated CRC value. The algorithm
  is table-driven CRC-16/ARC (reflected polynomial 0xA001) **(source)**.
- **Pre:** `p + len < 2^64`.
- **Post:** `AX = c16_crc m crc p len`, the fold of `(c >> 8) ^ T[(c ^ b) & 0xff]` over
  `p[0, len)`, where `T` is the 16-bit table read from memory at `crc16_table`
  (`0xffffffff82059e00`).
- **Not yet proved:** that the table's bytes equal the bitwise 0xA001 reference.

### `intlog10`
- **Source:** lib/math/int_log.c:111
- **Pre:** value != 0; return slot rsp-8 disjoint from the logtable
- **Post:** returns (intlog2(value) * 646456993) >> 31

### `lcm`
- **Source:** lib/math/lcm.c:9
- **Pre:** none
- **Post:** returns a && b ? (a / gcd(a,b)) * b mod 2^64 : 0; rbx, r12 restored

### `lcm_not_zero`
- **Source:** lib/math/lcm.c:19
- **Pre:** none
- **Post:** returns lcm(a,b) if nonzero, else (b ? b : a); rbx, r12 restored

### `__bitmap_weight`
- **Source:** lib/bitmap.c
- **Pre:** p + 8*(bits/64+1) < 2^64; bitmap words disjoint from the 24 bytes below rsp
- **Post:** eax = sum of popcounts of the full words + popcount of the masked last word (u32)

### `find_next_clump8`
- **Source:** lib/find_bit.c:247; kernel-doc include/linux/find.h:491
- **Pre:** size + 64 <= 2^64; bitmap words below size disjoint from the return slot rsp-8
- **Post:** r = find_next_bit(addr,size,offset); r = size gives RAX = size; else RAX = 8*(r/8) and *clump = (addr[r/64] >> (r & 56)) & 0xff

### `strstr`
- **Source:** lib/string.c:751; kernel-doc lib/string.c:747; man strstr(3)
- **Pre:** slen s1 L1, slen s2 L2, s1 + L1 < 2^64; both strings disjoint from the 16 bytes below rsp
- **Post:** RAX = s1 + i for the least i with i + L2 <= L1 and s1[i, i+L2) = s2 (s1 if L2 = 0), or 0 if there is none

### `strnstr`
- **Source:** lib/string.c:777; kernel-doc lib/string.c:772
- **Pre:** slen s2 L2, s1 + len < 2^64; s1[0,len] and s2[0,L2] disjoint from the 16 bytes below rsp
- **Post:** RAX = s1 + i for the least i with i + L2 <= len and s1[i, i+L2) = s2 (s1 if L2 = 0), or 0 if there is none

### `match_string`
- **Source:** lib/string_helpers.c:923; kernel-doc lib/string_helpers.c:907
- **Pre:** slen s Ls; each scanned element (below n, non-NULL prefix) has slen (lens i) and i+1 < 2^31; array words, elements and s disjoint from the 40 bytes below rsp
- **Post:** RAX = least i < n with elements 0..i non-NULL and element i streq s; else RAX = 0xffffffea (-EINVAL) and no scanned element matches; RBX/RBP/R12/R13 restored

### `strim`
- **Source:** lib/string_helpers.c:861; kernel-doc lib/string_helpers.c:854
- **Pre:** slen s L, s + L < 2^64, 0 < s, ctype_s m; s[0,L] disjoint from the stack slots and _ctype; _ctype disjoint from the stack slots
- **Post:** L = 0: RAX = s, no string write; else NUL written at s+k (trimmed: s[k,L) spaces, s[k-1] not) and RAX = s + j (lead: s[0,j) spaces, j = k or s[j] not); R12 restored

### `mac_pton`
- **Source:** lib/net_utils.c:8; no kernel-doc
- **Pre:** s + 18 < 2^64, mac + 6 < 2^64, ctype_x m (_ctype 0x44 bits = isxdigit); s[0,17), mac[0,6), stack (40 bytes) pairwise disjoint; _ctype disjoint from stack
- **Post:** valid xx:xx:xx:xx:xx:xx: RAX = 1, mac[j] = 16*hex(s[3j]) + hex(s[3j+1]), other non-stack bytes unchanged; else RAX = 0, only the stack changed

### `errname`
- **Source:** lib/errname.c:217
- **Pre:** none
- **Post:** RAX = 0 if the table slot for abs(err) is NULL or out of range; else slot+1 if err > 0 (signed), else slot. Slots: names_0[0..133], names_512[0..18]

### `crc32_le`
- **Source:** lib/crc/crc32-main.c:72 (crc32_le_base :35)
- **Pre:** [p,p+len) and the table do not overlap [rsp-24,rsp)
- **Post:** RAX = byte-wise LSB-first fold crc = (crc>>8) ^ table_le[(crc^b)&255] with the table at 0xffffffff8205ab80

### `xxh64_copy_state`
- **Source:** lib/xxhash.c:85
- **Pre:** none
- **Post:** memory = ten sequential 8-byte copies dst+8i := mem[src+8i]; with no overlap, dst[0,80) = src[0,80)

### `xxh32_copy_state`
- **Source:** lib/xxhash.c:79
- **Pre:** none
- **Post:** memory = five sequential 8-byte copies plus one 4-byte copy at +40; with no overlap, dst[0,44) = src[0,44)

### `crc32c`
- **Source:** lib/crc/crc32-main.c:84 (crc32c_base :51)
- **Pre:** [p,p+len) and the table do not overlap [rsp-24,rsp)
- **Post:** RAX = byte-wise fold crc = (crc>>8) ^ table_c[(crc^b)&255] with the table at 0xffffffff8205a380

### `uuid_parse`
- **Source:** lib/uuid.c:129 (__uuid_parse :105)
- **Pre:** s+36, out+16 no wrap; ctype_x; si/uuid_index tables hold source values; s, out, tables, ctype do not overlap stack/out
- **Post:** valid UUID string -> RAX=0, out[j] = 16*hex(s[si j]) + hex(s[si j+1]); else RAX=0xffffffea (-EINVAL), out untouched

### `guid_parse`
- **Source:** lib/uuid.c:123 (__uuid_parse :105)
- **Pre:** as uuid_parse, with guid_index table
- **Post:** valid UUID string -> RAX=0, out[guid_index j] = 16*hex(s[si j]) + hex(s[si j+1]); else RAX=0xffffffea, out untouched
