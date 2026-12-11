# Documentation sources for the proved functions (Linux 6.18.67, x86_64)

For each proved function, this file lists where its documented contract comes from, what that
documentation says, and how the proved postcondition compares with it. It follows
`skills/picinae-correctness-verification/SKILL.md` §1, "From man page to formal spec". The
skill asks for four things:

1. Quote the documented SYNOPSIS / RETURN VALUE.
2. Give the binary's provenance.
3. Give an English I/O spec in ABI terms.
4. Record every place where the documentation and the binary disagree.

The full Pre/Post of each function, in ABI terms, is in [POSTCONDITIONS.md](POSTCONDITIONS.md)
and in the header of each proof file. This file does not repeat them. It adds the
documentation side and the comparison.

## Provenance (all functions)

- **Binary:** `vmlinux` built from Linux 6.18.67 for x86_64, as described in the
  [README](../README.md). The functions are lifted by the Ghidra lifter in `x86_64/lifter/`
  into `x86_64/programs/lk_<name>_amd64.v`.
- **Kernel documentation:** the `/** ... */` kernel-doc comments in the same 6.18.67 tree,
  extracted with `scripts/kernel-doc -rst -function <name> <file>`. They are rendered online at
  <https://docs.kernel.org/core-api/kernel-api.html>. `Documentation/core-api/rbtree.rst` is used
  for the rbtree functions.
- **Man pages:** Linux man-pages 6.19 (Ubuntu `manpages-dev` 6.19-3), section 3. They are used
  only for kernel functions that have a libc namesake. The kernel does not promise libc
  semantics, so each such entry also says how the kernel differs.
- **Quotations** below are kept to a few words. Everything else paraphrases the source, with
  its location given so the reader can check the original.

## Legend

- **Doc:** the documentation source and its location.
  - `kdoc` means a kernel-doc comment.
  - `comment` means a plain C comment.
  - `man` means a man(3) page.
  - `none` means there is no documentation, so the spec comes from the C source.
- **Says:** a paraphrase of the documented contract.
- **Proved:** the theorem, and how it relates to the documented contract.
- **Δ:** where the documentation and the binary or proof differ, or where the proof does not
  cover part of the documented claim. "—" means they agree, with nothing to add.

Every function also has frame theorems: callee-saved registers preserved, return to the caller,
memory outside the write set unchanged. Those are not repeated per entry.

---

## 1. Strings and memory (`lib/string.c`, `lib/string_helpers.c`)

### strlen
- **Doc:** `man` strlen(3): `size_t strlen(const char *s);`, which returns the number of bytes in
  the string. `kdoc` for the fortified wrapper at `include/linux/fortify-string.h:245` says the
  same: the number of characters, not counting the final NUL.
- **Source:** `lib/string.c:416`.
- **Proved:** `strlen_correct`: `RAX = L`, the index of the first 0 byte. No memory is written.
- **Δ:** —

### strnlen
- **Doc:** `man` strnlen(3): returns strlen(s) if that is less than `maxlen`, and otherwise
  `maxlen`. `kdoc` `include/linux/fortify-string.h:210` says the same.
- **Source:** `lib/string.c:428`.
- **Proved:** `RAX = min(L, count)`.
- **Δ:** —

### strcmp
- **Doc:** `kdoc` `lib/string.c:274`, "Compare two strings", with no return clause. `man`
  strcmp(3): the result is less than, equal to or greater than 0.
- **Source:** `lib/string.c:278`.
- **Proved:** at the first differing or NUL index, `EAX = −1` if `s1[i] < s2[i]` (as unsigned
  char), `1` if greater, and `0` if both strings end there.
- **Δ:** the kernel returns exactly ±1, a special case of the man page's "sign only" contract.
  It agrees with man(3).

### strncmp
- **Doc:** `kdoc` `lib/string.c:297`, "Compare two length-limited strings". `man` strncmp(3)
  gives a sign contract over at most n bytes.
- **Source:** `lib/string.c:302`.
- **Proved:** `strncmp_post`: ±1 at the first unsigned mismatch, 0 at a common NUL or after
  `count` bytes.
- **Δ:** the result is exactly ±1, which is a special case of man(3).

### strcasecmp
- **Doc:** `none` in the kernel (`lib/string.c:66`). `man` strcasecmp(3) compares ignoring case
  and returns a sign.
- **Proved:** `strcasecmp_post`: `EAX = (c1 − c2) mod 2^32` at the first index where the
  lowered bytes differ or `s1`'s lowered byte is NUL. Lowering is `klower`: add 32 when bit
  `_U` (bit 0) of `_ctype[b]` is set, using the `_ctype` table in memory at
  `0xffffffff82188620`.
- **Δ (vs. man(3)):** the kernel's `_ctype` (`lib/ctype.c`) is Latin-1. It marks 0xC0–0xD6
  and 0xD8–0xDE as uppercase, so for example 0xC0 and 0xE0 compare equal in the kernel. glibc
  in the C locale treats only ASCII A–Z as uppercase. The proof is stated relative to the
  table in memory, so it holds for either table.

### strncasecmp
- **Doc:** `kdoc` `lib/string.c:35`, "Case insensitive, length-limited string comparison", with
  no return clause. `man` strncasecmp(3) gives a sign contract.
- **Source:** `lib/string.c:40`.
- **Proved:** see POSTCONDITIONS.md: `(int)c1 − (int)c2` of the lowered bytes at the first
  mismatch, NUL, or after `len` bytes.
- **Δ:** the same Latin-1 `_ctype` difference as strcasecmp.

### memcmp
- **Doc:** `kdoc` `lib/string.c:667`, "Compare two areas of memory", with no return clause.
  `man` memcmp(3): a sign contract, where the sign of a nonzero result is that of the
  difference between the first differing bytes, read as unsigned char.
- **Source:** `lib/string.c:673`.
- **Proved:** `memcmp_post`: `EAX = (p[i] − q[i]) mod 2^32` at the first mismatch `i < n`, and
  0 otherwise.
- **Δ:** the kernel returns the exact byte difference, which is stronger than man(3) and agrees
  with it.

### bcmp
- **Doc:** `kdoc` `lib/string.c:703`: returns 0 if and only if the buffers are identical. `man`
  bcmp(3) says the same, with any nonzero value otherwise.
- **Source:** `lib/string.c:713`.
- **Proved:** a tail call into `memcmp` with RDI, RSI, RDX, RSP and memory unchanged. With
  `memcmp_post`, this gives the documented "0 iff equal".
- **Δ:** —

### strspn / strcspn
- **Doc:** `kdoc` `lib/string.c:441` and `:460`: the length of the initial run of `s` made only
  of bytes in `accept`, or of bytes not in `reject`. `man` strspn(3) says the same.
- **Source:** `:445` and `:464`.
- **Proved:** `RAX = K`, the stop index of the membership test.
- **Δ:** — The NUL of `accept`/`reject` is not a member, as in man(3).

### strpbrk
- **Doc:** `kdoc` `lib/string.c:479`, "Find the first occurrence of a set of characters". `man`
  strpbrk(3): a pointer to the first byte of `s` that is in `accept`, or NULL.
- **Source:** `:483`.
- **Proved:** `RAX = s ⊕ K` for the first member `K`, or 0 when the NUL is reached first.
- **Δ:** —

### strchr
- **Doc:** `kdoc` `lib/string.c:322`: the NUL terminator counts as part of the string and can be
  searched for. `man` strchr(3) says the same; the result is NULL if the byte is not found.
- **Source:** `:329`.
- **Proved:** `RAX = s ⊕ K` where `s[K] = (char)c`. Otherwise it is 0 at the NUL, and for
  `c = 0` it is the address of the NUL.
- **Δ:** —

### strchrnul
- **Doc:** `kdoc` `lib/string.c:341`: returns a pointer to the first occurrence, or to the NUL
  byte if there is none. (glibc's strchrnul is documented in the strchr(3) page.)
- **Source:** `:348`.
- **Proved:** `RAX = s ⊕ K`, where `K` is the first index with `s[K] = (char)c` or `s[K] = 0`.
- **Δ:** —

### strnchr
- **Doc:** `kdoc` `lib/string.c:394`, "Find a character in a length limited string". The NUL
  counts as part of the string. There is no libc namesake.
- **Source:** `:402`.
- **Proved:** the first match within `count` bytes that comes before a NUL (or is the NUL, when
  `c = 0`), or 0.
- **Δ:** —

### strrchr
- **Doc:** `kdoc` `lib/string.c:376`, "Find the last occurrence of a character". `man`
  strrchr(3): the last match, or NULL. The NUL can be searched for.
- **Source:** `:380`.
- **Proved:** `RAX` is the address of the last `i ≤ L` with `s[i] = (char)c`, or 0.
- **Δ:** —

### strstr
- **Doc:** `kdoc` `lib/string.c:747`: find the first substring in a NUL-terminated string. It has
  no return clause. `man` strstr(3): returns a pointer to the start of the located substring, or
  NULL if it is not found.
- **Source:** `lib/string.c:751`.
- **Proved:** `sst_correct` (`strstr_post`), composed with `memcmp`. `RAX = s1 ⊕ i` for the least
  `i` with `i + L2 ≤ L1` where `s1[i, i+L2) = s2`; `RAX = 0` if there is no such `i`. If
  `L2 = 0`, `RAX = s1`.
- **Δ:** — It matches man(3), including returning `s1` for an empty needle.

### strnstr
- **Doc:** `kdoc` `lib/string.c:772`: find the first substring in a length-limited string. It has
  no return clause. Only the first `len` bytes of `s1` are searched. There is no man(3) page (BSD
  libc's strnstr is analogous).
- **Source:** `lib/string.c:777`.
- **Proved:** `snt_correct` (`strnstr_post`), composed with `memcmp`. `RAX = s1 ⊕ i` for the least
  `i` with `i + L2 ≤ len` where `s1[i, i+L2) = s2`; `RAX = 0` if there is none; `RAX = s1` when
  `L2 = 0`.
- **Δ:** — The window is bounded by `len` only. A NUL in `s1` does not stop the search (the
  kernel loop counts `len` down and never tests `*s1`), unlike BSD strnstr.

### memchr
- **Doc:** `kdoc` `lib/string.c:797`: the address of the first occurrence of `c`, or NULL. `man`
  memchr(3) says the same.
- **Source:** `:805`.
- **Proved:** `RAX = s ⊕ K` for the first `K < n` with `s[K] = (u8)c`, or 0.
- **Δ:** —

### memscan
- **Doc:** `kdoc` `lib/string.c:722`: the address of the first occurrence of `c`, or one byte
  past the area if there is none. There is no libc namesake.
- **Source:** `:730`.
- **Proved:** `RAX = addr ⊕ K` for the first match, or `addr ⊕ size`.
- **Δ:** — Unlike memchr, "not found" is not NULL; the kernel-doc states this.

### memchr_inv
- **Doc:** `kdoc` `lib/string.c:830`: the address of the first byte other than `c`, or NULL if
  the whole area is `c`.
- **Source:** `:838`.
- **Proved:** as documented, including the aligned 8-byte fast path.
- **Δ:** — The proof needs `start + bytes ≤ 2^64`.

### strcpy
- **Doc:** `kdoc` for the fortified wrapper at `include/linux/fortify-string.h:768`: returns
  `p`. `man` strcpy(3): returns `dest`, and the strings must not overlap.
- **Source:** `lib/string.c:80`.
- **Proved:** `RAX = dest`, and `src[0..K]` (including the NUL) is copied to `dest`.
- **Δ:** —

### stpcpy
- **Doc:** `kdoc` `lib/string.c:194`: copies `src` and returns a pointer to the new NUL in
  `dest`; the buffers must not overlap. `man` stpcpy(3) says the same.
- **Source:** `:209`.
- **Proved:** `RAX = dest ⊕ K`, the copied NUL.
- **Δ:** —

### strcat
- **Doc:** `kdoc` (fortify wrapper) `include/linux/fortify-string.h:398`: returns `p`. `man`
  strcat(3): returns `dest`.
- **Source:** `lib/string.c:218`.
- **Proved:** `RAX = dest`. `src[0..K]` is copied to `dest ⊕ L`, where `L` is the length of
  `dest`. Nothing else changes.
- **Δ:** —

### strncat
- **Doc:** `kdoc` (fortify) `include/linux/fortify-string.h:424`: returns `p`, and the result is
  always terminated. `man` strncat(3) says the same.
- **Source:** `lib/string.c:232`.
- **Proved:** for `n = 0`, nothing changes. For `K < n`, `src[0..K]` is copied. Otherwise
  `src[0..n−1]` is copied and a NUL is written at `dest ⊕ (L + n)`. `RAX = dest`.
- **Δ:** —

### sized_strscpy (`strscpy`)
- **Doc:** `kdoc` `include/linux/string.h:92`. It copies as much as fits and always
  NUL-terminates unless the size is 0. It returns the number of characters copied, or `-E2BIG`
  on truncation or size 0. Overlap is undefined behaviour.
- **Source:** `lib/string.c:113`.
- **Proved:** as documented, for `count ≤ INT_MAX`.
- **Δ:** for `count > INT_MAX` the code takes a `WARN_ON_ONCE` (`ud2`) path; the doc does not
  mention it. The proof treats that path as an exception. Bytes after the NUL may be zeroed by
  the word-at-a-time path; the doc leaves them unspecified.

### strsep
- **Doc:** `kdoc` `lib/string.c:498`. It splits off one token, updates `*s` to point past it,
  and returns empty tokens too, "behaving exactly like the libc function". `man` strsep(3):
  returns the original `*s`.
- **Source:** `:508`.
- **Proved:** `strsep_post`: `RAX` is the old `*s`. If a delimiter is found at `K`, the byte at
  `K` is set to NUL and `*s := old ⊕ (K+1)`; otherwise `*s := NULL`. A NULL `*s` returns NULL.
- **Δ:** — It matches man(3).

### strreplace
- **Doc:** `kdoc` `lib/string_helpers.c:975`: replaces every `old` with `new` and returns
  `str`.
- **Source:** `:984`.
- **Proved:** every `old` before the NUL is replaced, and `RAX = str`.
- **Δ:** — `old = 0` replaces nothing, because the scan stops at the NUL (source).

### skip_spaces
- **Doc:** `kdoc` `lib/string_helpers.c:840`: a pointer to the first non-whitespace character.
- **Source:** `:845`.
- **Proved:** with the `_ctype` table's `_S` bits as in `lib/ctype.c` (precondition `ctype_s`),
  `RAX = str ⊕ K`, where `K` is the first byte not in {9–13, 32, 160}.
- **Δ:** "whitespace" here is the kernel's `isspace`. It includes 0xA0 (Latin-1 NBSP), which
  C-locale `isspace(3)` does not.

### strim
- **Doc:** `kdoc` `lib/string_helpers.c:854`: removes leading and trailing whitespace. The first
  trailing whitespace byte is replaced by a NUL inside `s`, and the result points to the first
  non-whitespace character.
- **Source:** `:861`. It calls `strlen`; `skip_spaces` is inlined.
- **Proved:** `stm_correct` (`strim_post`), composed with `strlen`. If `L = 0`, `RAX = s` and
  only the stack slots change. Otherwise there is a `k <= L` with `s[k, L)` all white space and
  `s[k-1]` not (`trimmed`); memory is the entry memory plus a NUL at `s+k`; and `RAX = s ⊕ j`,
  where `s[0, j)` is white space and either `j = k` or `s[j]` is not white space (`lead`).
- **Δ:** For an all-blank string the loop leaves `end = s - 1` (a pointer before the object,
  formally UB in C). The binary compares pointers unsigned, so the proof needs `0 < s`. The
  empty string is returned without any write. "Whitespace" includes 0xA0, as for skip_spaces.

### match_string
- **Doc:** `kdoc` `lib/string_helpers.c:907`: looks for `string` among the first `n` elements of
  `array`, stopping at the first NULL element (`n = -1` for NULL-terminated arrays). Returns the
  index of the match or `-EINVAL`.
- **Source:** `:923`. It calls `strcmp`.
- **Proved:** `mst_correct` (`ms_post`), composed with `strcmp`. Either `RAX = i`, the least
  `i < n` with elements `0..i` non-NULL and element `i` equal to `string` as C strings, or
  `RAX = 0xffffffea` (`-EINVAL` in EAX, zero-extended) and no element before the first NULL
  (and below `n`) matches.
- **Δ:** `index` is an `int` compared against `size_t n` after sign extension. The proof
  assumes `i + 1 < 2^31` for every scanned index (precondition `NB`), which excludes the 2^31
  overflow corner. The doc's "-1" means `n = 2^64 - 1`. The precondition is stated so that this
  case is covered.

### sysfs_streq
- **Doc:** `kdoc` `lib/string_helpers.c:880`: true if the strings are equal, treating NUL and
  newline-then-NUL as the same terminator.
- **Source:** `:889`.
- **Proved:** `AL` is given by `streq_at` at the first index where `s1` ends or the strings
  differ. Its three cases are the three accepting cases of the source.
- **Δ:** —

---

## 2. UCS-2 strings (`lib/ucs2_string.c`)

There is kernel-doc only for `ucs2_strscpy`. The others have a one-line comment or nothing.

### ucs2_strnlen / ucs2_strlen / ucs2_strsize
- **Doc:** `comment` `lib/ucs2_string.c:6`: returns the number of unicode characters.
  `ucs2_strlen` and `ucs2_strsize` have `none`.
- **Source:** `:7`, `:18`, `:29`.
- **Proved:** `min(maxlength, L)` 16-bit units; `ucs2_strnlen(s, ~0)`; and twice
  `ucs2_strnlen(s, maxlength/2)` bytes.
- **Δ:** the comment says "unicode characters", but the code counts 16-bit units. A surrogate
  pair counts as 2.

### ucs2_strncmp
- **Doc:** `none` (`:88`).
- **Proved:** `ucs2_strncmp_post`: −1 / 1 at the first unit mismatch, 0 at a common NUL or after
  `len` units.
- **Δ:** —

### ucs2_strscpy
- **Doc:** `kdoc` `lib/ucs2_string.c:36`: like strscpy, for UCS-2. It returns the number of
  characters copied, or `-E2BIG`, and always NUL-terminates unless the size is 0.
- **Source:** `:52`.
- **Proved:** as documented, for `count ≤ 0x3fffffff`.
- **Δ:** the proof needs `count ≤ 0x3fffffff` so that `2·count` does not overflow in its
  model; the doc puts no bound on `count`.

### ucs2_utf8size
- **Doc:** `none` (`:107`).
- **Proved:** `RAX = Σ u8len(unit) mod 2^64`, where `u8len` is 1 below 0x80, 2 below 0x800, and
  3 otherwise.
- **Δ (source behaviour):** each surrogate half counts as 3 bytes, so a non-BMP character
  counts as 6 bytes, not the 4 of real UTF-8. There is no doc to disagree with; this is noted
  for callers.

---

## 3. Parsing and conversion (`lib/hexdump.c`, `lib/kstrtox.c`, `lib/uuid.c`)

### hex_to_bin
- **Doc:** `kdoc` `lib/hexdump.c:20`. It converts one hex digit to its value, or −1 for bad
  input, with no data-dependent branches or memory accesses.
- **Source:** `:46`.
- **Proved:** value or `0xffffffff`, for zero-extended `ch`.
- **Δ:** the binary relies on `EDI` being zero-extended, which the psABI does not guarantee.
  The constant-time claim is not yet proved.

### hex2bin
- **Doc:** `kdoc` `lib/hexdump.c:56`: returns 0 on success, or `-EINVAL` on bad input.
- **Source:** `:63`.
- **Proved:** on success all `count` bytes are written. On failure `EAX = −22` and the first `J`
  bytes are already written.
- **Δ:** the doc does not say that `dst[0, J)` is written on failure.

### bin2hex
- **Doc:** `kdoc` `lib/hexdump.c:82`, "convert binary data to an ascii hexadecimal string". It
  has no return clause.
- **Source:** `:87`.
- **Proved:** writes `2·count` lowercase hex chars and returns `dst ⊕ 2·count`.
- **Δ:** the doc does not say that no NUL is written, or what is returned (source).

### _parse_integer_fixup_radix
- **Doc:** `none` (`lib/kstrtox.c:26`). It is an internal helper.
- **Proved:** see POSTCONDITIONS.md: base detection and `0x` skipping.
- **Δ:** with an explicit base of 16, `0x` is skipped even when no hex digit follows (source).

### _parse_integer_limit
- **Doc:** `comment` `lib/kstrtox.c:42`. It converts at most `max_chars` characters, returns
  the count consumed with an overflow bit OR'd in, and still returns the (wrong) value on
  overflow.
- **Source:** `:52`.
- **Proved:** `EAX = D` or `D | 2^31` exactly when the value is ≥ 2^64, with `*p = V mod 2^64`.
- **Δ:** — The overflow bit is proved to be exact for bases ≤ 16.

### kstrtobool
- **Doc:** `kdoc` `lib/kstrtox.c:339`. It returns 0 iff the first character is one of
  `EeYyTt1DdNnFf0`, or `o`/`O` followed by `n`/`N` or `f`/`F`; otherwise `-EINVAL`. `*res` is
  updated on a match.
- **Source:** `:348`.
- **Proved:** exactly this table, plus `s = NULL` returning `-EINVAL`.
- **Δ:** the NULL check is in the code but not in the doc.

### uuid_is_valid
- **Doc:** `kdoc` `lib/uuid.c:77`: true iff the string has the form
  `xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx` with hex `x`.
- **Source:** `:88`.
- **Proved:** `RAX = 1` iff dashes are at 8, 13, 18 and 23 and `_ctype` hex digits are
  elsewhere.
- **Δ:** characters after index 35 are not checked, so a longer string with a valid 36-byte
  prefix is accepted (source).

### uuid_parse, guid_parse
- **Doc:** No kernel-doc. The prototypes are in `include/linux/uuid.h:107-108`. The format is the one
  documented for `uuid_is_valid` (`lib/uuid.c:76`): `xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx`.
- **Source:** `lib/uuid.c:129` / `:123` → `__uuid_parse` (`:105`), compiled as `__uuid_parse.part.0`
  and reached by a tail `jmp`. It uses `si[]` (string offsets) and `uuid_index` / `guid_index`
  (`:21-22`).
- **Proved:** `uu_correct` / `gu_correct`, over a 4-way program (the parser, `uuid_is_valid`,
  `__uuid_parse.part.0`, `hex_to_bin`). If the string is valid, the result is 0 and
  `b[index[j]] = 16·hex(s[si j]) + hex(s[si j + 1])` for `j < 16`. Otherwise it is `-EINVAL`
  (`EAX = 0xffffffea`) and `b` is untouched. Preconditions: the `.rodata` tables hold their source
  values (`tabs_ok`), `_ctype` marks the hex digits, and the buffers do not overlap each other
  or the stack frame.
- **Δ:** — Only the first 36 bytes are examined, so trailing characters after a valid UUID are
  accepted. Uppercase and lowercase digits are both accepted.

### mac_pton
- **Doc:** No kernel-doc. The source comment at `lib/net_utils.c:15` says the result is not
  "dirtied" unless the string is a valid MAC; the prototype is in `include/linux/hex.h:33`.
- **Source:** `lib/net_utils.c:8`. It calls `strnlen` and then `hex_to_bin` twelve times.
- **Proved:** `mac_correct` (`mac_post`), composed with `strnlen` and `hex_to_bin` over a three-way
  program. A valid string (six `isxdigit` pairs with `:` between them, `grp_ok`) gives `RAX = 1`
  and `mac[j] = 16·hex(s[3j]) + hex(s[3j+1])` for `j < 6`. Every other byte outside the stack is
  unchanged. Otherwise `RAX = 0` and only the stack changed.
- **Δ:** — "Not dirtied" holds: no byte of `mac` is written on any failing path. Bytes after
  `s[16]` are never examined: `"00:11:22:33:44:55xyz"` is accepted.

### errname
- **Doc:** The comment at `lib/errname.c:214` gives `errname(EIO) -> "EIO"` and
  `errname(-EIO) -> "-EIO"`. The prototype is in `include/linux/errname.h:8`. The table entries
  are `"-" #err` strings (`lib/errname.c:16`).
- **Source:** `lib/errname.c:217`, which calls the inlined `__errname` (`:201`) with `abs(err)`.
- **Proved:** `errname_correct` (`errname_post`). Let `a = |err|` as a u32 and let slot be
  `names_0[a]` (if `a < 134`), `names_512[a-512]` (if `512 <= a < 531`), or NULL otherwise.
  The result is NULL if slot is NULL. Otherwise it is `slot + 1` if `err > 0` (signed) and `slot`
  if not. The binary computes `|err|` with `neg`/`cmovs`.
- **Δ:** — `abs(INT_MIN)` is `2^31` (out of range), so the result is NULL. `errname(0)` returns
  `names_0[0]`, which no `E()` initializer sets, so it is NULL. The doc's string claims depend on
  the table contents, which the proof treats as given memory.

---

## 4. Arithmetic (`lib/bcd.c`, `lib/math/`)

### _bcd2bin / _bin2bcd
- **Doc:** `none` (`lib/bcd.c:5`, `:11`). The `bcd2bin`/`bin2bcd` macros in
  `include/linux/bcd.h` are undocumented too.
- **Proved:** `(v & 15) + 10·(v >> 4)`; and the exact divide-by-10 formula, which equals
  packed BCD for `val ≤ 99`.
- **Δ:** neither validates its input. `_bin2bcd(100) = 0xa0` (source).

### int_sqrt
- **Doc:** `kdoc` `lib/math/int_sqrt.c:15`: computes floor(sqrt(x)).
- **Source:** `:20`.
- **Proved:** `RAX² ≤ x < (RAX+1)²` for all 64-bit `x`.
- **Δ:** —

### int_pow
- **Doc:** `kdoc` `lib/math/int_pow.c:13`: computes pow(base, exp).
- **Source:** `:19`.
- **Proved:** `base^exp mod 2^64`.
- **Δ:** the doc does not mention wrap-around.

### gcd
- **Doc:** `kdoc` `lib/math/gcd.c:46`: returns the greatest common divisor of two unsigned
  longs.
- **Source:** `:50`.
- **Proved:** `RAX = N.gcd a b` for all 64-bit `a` and `b` (binary GCD).
- **Δ:** — `gcd(0, b) = b`, `gcd(a, 0) = a` and `gcd(0, 0) = 0`. The doc does not spell these
  cases out, and they follow the usual convention.

### lcm
- **Doc:** `comment` `lib/math/lcm.c:7`, "Lowest common multiple".
- **Source:** `:8`.
- **Proved:** `0` if `a = 0` or `b = 0`, and otherwise `(a / gcd(a,b)) · b mod 2^64`. Composed
  with the gcd proof.
- **Δ:** the result wraps mod 2^64 when the true LCM does not fit; the comment does not say so.

### lcm_not_zero
- **Doc:** `none` (`lib/math/lcm.c:17`).
- **Proved:** `lcm(a,b)` if that is nonzero, and otherwise `b` if `b ≠ 0`, and otherwise `a`.
- **Δ:** — For nonzero `a` and `b` the fallback is never taken. The wrapped LCM
  `(a/g)·b mod 2^64` cannot be 0, because its 2-adic valuation is `max(v2(a), v2(b)) < 64`. So
  `lcm_not_zero` returns `b` or `a` only when one argument is 0.

### iter_div_u64_rem
- **Doc:** `comment` `lib/math/div64.c:176`: iterative div/mod, for when the dividend is not
  expected to be much bigger than the divisor.
- **Source:** `:180`.
- **Proved:** `*rem = a mod d` and `EAX = (a / d) mod 2^32`.
- **Δ:** the return type is `u32`, so a quotient ≥ 2^32 is truncated. `d = 0` never returns.
  The comment states neither.

### reciprocal_value
- **Doc:** `comment` `include/linux/reciprocal_div.h` (top), with a pointer to it at
  `lib/math/reciprocal_div.c:13`. It precomputes a reciprocal so that `A/B` can be done by
  multiplication (Granlund–Montgomery).
- **Source:** `:17`.
- **Proved:** `rv_result d`: `m = (2^32·(2^l − d))/d + 1 mod 2^32`, `sh1 = min(l,1)`,
  `sh2 = max(l−1,0)`, where `l = fls(d−1)`, for `d ≥ 2`.
- **Δ:** the documented purpose, that `reciprocal_divide(A, R) = A / d`, belongs to a different
  (inline) function and is not proved here.

### intlog2
- **Doc:** `kdoc` `include/linux/int_log.h:14`. The value must be nonzero, and the result is
  `log2(value) · 2^24`.
- **Source:** `lib/math/int_log.c:51`.
- **Proved:** `il2_result`: `(msb << 24) + (logtable[i] << 8) + interpolation (mod 2^32)`,
  read from the table in memory.
- **Δ:** the doc's real-valued formula is approximate. The proof gives the exact integer
  result; the approximation error is not proved.

### intlog10
- **Doc:** `kdoc` `include/linux/int_log.h:36`. The value must be nonzero, and the result is
  `log10(value) · 2^24`. The doc notes that `intlog10(1000)` might not be exactly `3·2^24`.
- **Source:** `lib/math/int_log.c:111`.
- **Proved:** `(intlog2(value) · 646456993) >> 31`, composed with the intlog2 proof.
- **Δ:** — The doc itself admits the result is inexact.

### prandom_u32_state
- **Doc:** `kdoc` `lib/random32.c:46`: a seeded pseudo-random generator for use without
  outside seeding. The file header calls it a maximally equidistributed combined Tausworthe
  generator.
- **Source:** `:52`.
- **Proved:** each of the four state words is updated by `TAUSWORTHE(s, a, b, c, d)` with the
  constants at `:55–58`, and `EAX` is the XOR of the new words.
- **Δ:** statistical properties are not claimed. The proof is functional.

---

## 5. Bit operations

### __sw_hweight32 / __sw_hweight64
- **Doc:** `none`. In the binary these are `arch/x86/lib/hweight.S`, not `lib/hweight.c:13/47`.
- **Proved:** popcount, with every register except RAX and the flags preserved.
- **Δ:** —

### Bitmap operations (`lib/bitmap.c`)
- **Doc:** for the `__bitmap_*` helpers, only the summary table in `include/linux/bitmap.h:44–66`,
  plus `kdoc` for `bitmap_or_equal` at `bitmap.h:387`. Paraphrased:
  - `and`/`or`/`xor`/`andnot`/`complement`: `*dst` gets the bitwise result.
  - `equal`/`intersects`/`subset`: the yes/no question on the two bitmaps.
  - `weight`: the number of set bits.
  - `set`/`clear`: set or clear the bit range.
  - `replace`: `(*old & ~*mask) | (*new & *mask)`.
  - `and`/`andnot` return true if the result is nonzero.
- **Sources:**

| function | source | proved post | Δ |
|---|---|---|---|
| `__bitmap_and` | `bitmap.c:229` | word-wise AND; last word masked to `nbits`; `AL` = any nonzero | — |
| `__bitmap_andnot` | `:267` | as `and` with `b1 & ~b2` | — |
| `__bitmap_or` | `:245` | word-wise OR over `BITS_TO_LONGS` words | bits past `nbits` in the last word are computed, not cleared (source) |
| `__bitmap_xor` | `:256` | word-wise XOR | same as `or` |
| `__bitmap_complement` | `:73` | word-wise NOT | same: the tail bits of the last word become 1 where the source has 0 |
| `__bitmap_replace` | `:283` | the documented formula, word-wise | same tail behaviour |
| `__bitmap_equal` | `:37` | `AL` = equal on the first `nbits` bits | — |
| `__bitmap_intersects` | `:295` | `AL` = some common set bit below `nbits` | — |
| `__bitmap_subset` | `:310` | `AL` = `b1 ⊆ b2` below `nbits` | — |
| `__bitmap_or_equal` | `:53` | `AL` = `(b1 \| b2) == b3` below `nbits` | — |
| `__bitmap_weight` | `:338` | `EAX` = popcount of bits `0..nbits−1` | composed with the `__sw_hweight64` call (ALTERNATIVE site, as built) |
| `__bitmap_set` | `:358` | bits `start..start+len−1` set, nothing else | — |
| `__bitmap_clear` | `:379` | those bits cleared, nothing else | — |

  `bitmap.h` documents bitmaps as having `nbits` meaningful bits. It does not promise what
  happens to the unused tail of the last word; the `or`/`xor`/`complement`/`replace` Δ entries
  record what the code does there.

### find_*_bit (`lib/find_bit.c`; doc on the wrappers in `include/linux/find.h`)

| function | doc (`find.h` kdoc) | says | proved | Δ |
|---|---|---|---|---|
| `_find_next_bit` | `:51` | next set bit, or `size` | least set `i ∈ [start, size)`, or `size` | `start ≥ size` gives `size` (source) |
| `_find_next_and_bit` | `:79` | next bit set in both, or `size` | as documented | same |
| `_find_next_andnot_bit` | `:109` | next bit set in `a1` and clear in `a2`, or `size` | as documented | same |
| `_find_next_or_bit` | `:140` | next bit set in either, or `size` | as documented | same |
| `_find_next_zero_bit` | `:170` | next zero bit, or `size` | as documented | same |
| `_find_first_bit` | `:198` | first set bit, or `size` | as documented | — |
| `_find_first_and_bit` | `:304` | first bit set in both, or `size` | as documented | — |
| `_find_first_andnot_bit` | `:328` | first such bit; if none, returns **≥** `size` | returns exactly `size` | the proof is stronger than the doc |
| `_find_first_zero_bit` | `:377` | first zero bit, or `size` | as documented | — |
| `_find_last_bit` | `:399` | last set bit, or `size` | as documented | — |

### find_next_clump8
- **Doc:** `kdoc` `include/linux/find.h:491`. It returns the bit offset of the next set 8-bit
  clump and copies the clump to `*clump`; if no bits are set, it returns `size`.
- **Source:** `lib/find_bit.c:247`.
- **Proved:** `fnc_correct`, composed with `_find_next_bit`. Let `r` be the find_next_bit
  result. If `r = size`, then `RAX = size`. Otherwise `RAX = 8·⌊r/8⌋` and `*clump` gets
  `(addr[r/64] >> (r & 56)) & 0xff`.
- **Δ:** when `offset` is not a multiple of 8, the returned offset `round_down(r, 8)` can be
  below `offset`. The stored clump can then contain set bits below `offset` (source). The doc's
  "next set clump" does not say how an unaligned `offset` is handled.

All of these need `size + 64 ≤ 2^64`. The out-of-line `_find_*` functions are called only for
sizes that are not small compile-time constants. The doc is on the inline wrappers, which add
a small-constant fast path that is not part of these proofs.

---

## 6. CRCs and hashing (`lib/crc/`, `lib/xxhash.c`)

### crc16
- **Doc:** `kdoc` `lib/crc/crc16.c:48`: computes the CRC-16 of the buffer and returns the
  updated CRC value.
- **Source:** `:55`.
- **Proved:** `c16_crc`, the fold of `(c >> 8) ^ table[(c ^ b) & 0xff]` over the `len` bytes,
  with the table read from memory at `crc16_table`'s address.
- **Δ:** the doc does not name the polynomial (the source table is CRC-16/ARC, 0xA001
  reflected). The proof is relative to the table contents in memory. It does not yet include
  a lemma that the table equals the bitwise polynomial reference.

### crc_ccitt
- **Doc:** `kdoc` `lib/crc/crc-ccitt.c:50`: recomputes the CRC-CCITT of the buffer.
- **Source:** `:57`.
- **Proved:** `cct_crc`, the same fold shape with `crc_ccitt_table`.
- **Δ:** the same table-vs-polynomial gap as crc16.

### crc32_be
- **Doc:** `kdoc` `include/linux/crc32.h:40`: an MSB-first IEEE CRC-32 with polynomial
  `0x04C11DB7`. The initial value is `~0` or 0 for a new CRC, or the previous value to continue.
- **Source:** `lib/crc/crc32-main.c:78`.
- **Proved:** the 32-bit fold `(crc << 8) ^ table[(crc >> 24) ^ b]` with the table at
  `0xffffffff8205a780`.
- **Δ:** the table-vs-polynomial gap. The doc's polynomial claim is not checked against the
  table bytes.

### crc32_le
- **Doc:** `kdoc` `include/linux/crc32.h:9`: an LSB-first IEEE CRC-32. The initial value is `~0` or 0
  for a new CRC, or the previous value to continue.
- **Source:** `lib/crc/crc32-main.c:72`. On x86 it reaches `crc32_le_arch` (`lib/crc/x86/crc32.h:18`),
  which uses PCLMULQDQ when the `have_pclmulqdq` static key is on and otherwise falls back to
  `crc32_le_base` (`lib/crc/crc32-main.c:35`).
- **Proved:** the byte-wise fold `(crc >> 8) ^ table[(crc ^ b) & 255]` with the table at
  `0xffffffff8205ab80`, under the precondition that the buffer and the table do not overlap the
  3-register push area.
- **Δ:** the table-vs-polynomial gap, as for `crc32_be`. Also, the static-key `jmp` is the
  as-linked (unpatched) one, so only the generic path is analysed. Once boot code enables
  `have_pclmulqdq`, the patched kernel takes the SIMD path for `len >= 16`, which is not covered.

### crc32c
- **Doc:** `kdoc` `include/linux/crc32.h:62`: CRC-32C (Castagnoli), LSB-first.
- **Source:** `lib/crc/crc32-main.c:84`. On x86 it reaches `crc32c_arch` (`lib/crc/x86/crc32.h:39`),
  which uses the `crc32` instruction when the `have_crc32` static key is on and otherwise
  `crc32c_base` (`lib/crc/crc32-main.c:51`).
- **Proved:** the byte-wise fold `(crc >> 8) ^ table[(crc ^ b) & 255]` with the table at
  `0xffffffff8205a380`, with the same frame precondition as `crc32_le`.
- **Δ:** the same two gaps as `crc32_le`: table vs. polynomial, and only the unpatched generic path.

### xxh32_copy_state, xxh64_copy_state
- **Doc:** `kdoc` `include/linux/xxhash.h:218` / `:226`: "copy the source state into the
  destination state".
- **Source:** `lib/xxhash.c:79` / `:85`: `memcpy(dst, src, sizeof(*dst))`. The structs are
  `include/linux/xxhash.h:146` (44 bytes) and `:160` (80 bytes, including 4 bytes of padding).
- **Proved:** memory at the RET is the chain of program-order stores (8-byte pieces, plus a
  4-byte tail for xxh32). Each load reads the memory as updated by the earlier stores.
- **Δ:** — With no overlap (memcpy's contract) this is the exact copy. With overlap, the chain gives
  the precise (forward-copy) result.

### xxh64_reset
- **Doc:** `kdoc` `include/linux/xxhash.h:181`: resets the xxh64 state to start a new hash with
  the given seed.
- **Source:** `lib/xxhash.c:256`.
- **Proved:** the 10 state words become `{total_len=0, v1=seed+P1+P2, v2=seed+P2, v3=seed,
  v4=seed−P1, mem=0…}`.
- **Δ:** —

---

## 7. Data structures (`lib/rbtree.c`, `lib/plist.c`)

### rb_next / rb_prev
- **Doc:** `Documentation/core-api/rbtree.rst`, section "Iterating through the elements stored
  in an rbtree (in sort order)". It returns the next or previous node, or NULL when there are
  no more. There is no kdoc in `lib/rbtree.c:492/524`.
- **Proved:** `rb_next_post` / `rb_prev_post`, structural successor and predecessor: the
  leftmost node of the right subtree, or else the first ancestor reached from a left (or right)
  child. An empty node gives NULL.
- **Δ:** "sort order" holds only for a well-formed BST. The proof is structural and assumes no
  tree invariant.

### rb_first_postorder / rb_next_postorder
- **Doc:** `none` (`lib/rbtree.c:623`, `:604`). The header `include/linux/rbtree.h` only
  declares them for postorder iteration.
- **Proved:** the left-deepest node of the root (or NULL), and the documented postorder step
  of the source.
- **Δ:** —

### rb_replace_node / rb_replace_node_rcu
- **Doc:** `rbtree.rst`: replaces a node with a new one that has the same key, without
  re-sorting. A different key will probably corrupt the tree.
- **Source:** `lib/rbtree.c:553`, `:570`.
- **Proved:** `*new = *victim`, the children's parent pointers are set to `new`, and the parent's
  child pointer (or the root) is set to `new`.
- **Δ:** — The "same key" requirement is the caller's, and is outside the proof.

### plist_del
- **Doc:** `kdoc` `lib/plist.c:117`, "Remove a node from plist".
- **Source:** `:122`.
- **Proved:** the exact pointer updates of the source.
  - If `node->prio_list` is non-empty and the node is not last in `head`, and the next node's
    `prio_list` is empty, then the next node's `prio_list` is added after `node`'s.
  - Then `list_del_init(&node->prio_list)`.
  - Then `list_del_init(&node->node_list)`.
- **Δ:** —

---

## Summary of documentation-vs-binary findings

The same items appear under each entry's **Δ**.

| function | finding | kind |
|---|---|---|
| strcasecmp, strncasecmp | Latin-1 `_ctype` folding, vs. ASCII-only C-locale libc | libc-namesake difference |
| skip_spaces | 0xA0 counts as whitespace | doc ambiguity ("whitespace") |
| sized_strscpy | `count > INT_MAX` hits `WARN_ON_ONCE` (`ud2`) | undocumented path |
| hex_to_bin | relies on the caller zero-extending `ch` to 32 bits | ABI assumption |
| hex2bin | partial write of `dst` before `-EINVAL` | undocumented side effect |
| bin2hex | no NUL written; returns the end pointer | undocumented |
| uuid_is_valid | trailing characters after 36 are ignored | undocumented |
| int_pow, lcm | results wrap mod 2^64 | undocumented |
| iter_div_u64_rem | quotient truncated to 32 bits; `d = 0` loops forever | undocumented |
| ucs2_strnlen | counts 16-bit units, not "unicode characters" | doc inaccuracy |
| ucs2_utf8size | surrogate pairs counted as 6 bytes | undocumented (CESU-8-like) |
| kstrtobool | NULL `s` handled | undocumented (benign) |
| __bitmap_or/xor/complement/replace | tail bits past `nbits` computed, not cleared | unspecified by doc |
| find_next_clump8 | unaligned `offset` can return a clump starting below `offset` | doc silent |
| _find_first_andnot_bit | doc says "≥ size", code returns exactly `size` | doc weaker than code |
| crc16, crc_ccitt, crc32_be, crc32_le, crc32c | proved against the in-memory table, not yet against the polynomial | proof gap |
| crc32_le, crc32c | only the as-linked generic path (static key unpatched); the PCLMULQDQ path after boot patching is not covered | proof scope |
| intlog2, intlog10 | doc formula is real-valued; exact integer result proved, error bound not | proof gap |
