/* Execute the exact Alpine i386 ELF as an additional specification sanity check.
 * These checks complement the Rocq proofs; they do not validate the lifter.
 * Build without compiler builtins so each call reaches the musl binary.
 */
typedef unsigned int U;
typedef unsigned char B;
_Static_assert(sizeof(int) == 4 && sizeof(void *) == 4, "requires i386");

typedef struct { long quot, rem; } parity_ldiv_t;
typedef struct { int quot, rem; } parity_div_t;
extern parity_div_t div(int, int);
extern int atoi(const char *);
extern long atol(const char *);
extern long long atoll(const char *);
extern U ns_get32(const B *);
extern void ns_put16(U, B *), ns_put32(U, B *);
extern U ns_get16(const B *);
extern void *memset(void *, int, U);
extern void explicit_bzero(void *, U), bzero(void *, U);
extern U cfgetispeed(const void *), cfgetospeed(const void *);
extern parity_ldiv_t ldiv(long, long);

extern int toascii(int), isascii(int), isdigit(int), islower(int), isupper(int);
extern int isprint(int), isgraph(int), ispunct(int), abs(int);
extern int isalpha(int), isalnum(int), isblank(int), iscntrl(int), isspace(int);
extern int tolower(int), toupper(int), isxdigit(int);
extern int iswdigit(U), iswxdigit(U), iswcntrl(U), iswblank(U);
extern int wcscmp(const int *, const int *), wcsncmp(const int *, const int *, U);
extern long labs(long);
extern long long llabs(long long), imaxabs(long long);
extern U htonl(U), ntohl(U);
extern unsigned short htons(unsigned short), ntohs(unsigned short);
extern U strlen(const char *);
extern U strnlen(const char *, U);
extern void *wctrans(const char *), *wctrans_l(const char *, void *);
extern U wctype(const char *), wctype_l(const char *, void *);
extern U wcslen(const int *);
extern int *wcschr(const int *, int), *wcsrchr(const int *, int);
extern U wcsnlen(const int *, U);
extern int iswdigit_l(U, void *), iswxdigit_l(U, void *), iswblank_l(U, void *), iswcntrl_l(U, void *);
extern int tolower_l(int, void *), toupper_l(int, void *);
extern int isalnum_l(int, void *), ispunct_l(int, void *);
extern int isalpha_l(int, void *);
extern int isblank_l(int, void *);
extern int iscntrl_l(int, void *);
extern int isdigit_l(int, void *);
extern int isgraph_l(int, void *);
extern int islower_l(int, void *);
extern int isprint_l(int, void *);
extern int isspace_l(int, void *);
extern int isupper_l(int, void *);
extern int isxdigit_l(int, void *);

extern int memcmp(const void *, const void *, U);
extern int bcmp(const void *, const void *, U);
extern int strcmp(const char *, const char *);
extern int strcasecmp(const char *, const char *);
extern int strncmp(const char *, const char *, U);
extern int strncasecmp(const char *, const char *, U);
extern int strncasecmp_l(const char *, const char *, U, void *);
extern int strcasecmp_l(const char *, const char *, void *);
extern char *index(const char *, int), *rindex(const char *, int);
extern char *strrchr(const char *, int), *strchrnul(const char *, int), *strchr(const char *, int);
extern char *strncat(char *, const char *, U);
extern char *stpcpy(char *, const char *), *strcpy(char *, const char *);
extern char *stpncpy(char *, const char *, U), *strncpy(char *, const char *, U);
extern int strcoll(const char *, const char *);
extern int wcscoll(const int *, const int *);
extern int strcoll_l(const char *, const char *, void *);
extern int wcscoll_l(const int *, const int *, void *);
extern void *memrchr(const void *, int, U);
extern void *memchr(const void *, int, U);
extern int *wmemchr(const int *, int, U);
extern int *wmemset(int *, int, U);
extern int wmemcmp(const int *, const int *, U);
extern int ffs(int), ffsl(long), ffsll(long long);

static U first32(U x) {
    if (!x) return 0;
    U position = 1;
    while (!(x & 1)) { x >>= 1; ++position; }
    return position;
}

static U swap32(U x) {
    return (x >> 24) | ((x >> 8) & 0xff00u) |
           ((x << 8) & 0xff0000u) | (x << 24);
}

static int wide_reference(const int *a, const int *b, U count) {
    for (U i = 0; i < count; ++i) {
        if (a[i] < b[i]) return -1;
        if (a[i] > b[i]) return 1;
        if (!a[i]) return 0;
    }
    return 0;
}

/* This ELF ignores the locale word in these forwarding routines. */
static int locale_classifiers_match(U x, void *locale) {
    int upper = 65 <= x && x <= 90, lower = 97 <= x && x <= 122;
    int digit = 48 <= x && x <= 57;
    if ((U)tolower_l((int)x, locale) != (upper ? x+32 : x)) return 0;
    if ((U)toupper_l((int)x, locale) != (lower ? x-32 : x)) return 0;
    if (ispunct_l((int)x, locale) != ((33 <= x && x <= 126) && !(upper || lower || digit))) return 0;
    if (isalnum_l((int)x, locale) != (upper || lower || digit)) return 0;
    if (isalpha_l((int)x, locale) != (upper || lower)) return 0;
    if (isblank_l((int)x, locale) != (x == 9 || x == 32)) return 0;
    if (iscntrl_l((int)x, locale) != (x <= 31 || x == 127)) return 0;
    if (isdigit_l((int)x, locale) != (digit)) return 0;
    if (isgraph_l((int)x, locale) != (33 <= x && x <= 126)) return 0;
    if (islower_l((int)x, locale) != (lower)) return 0;
    if (isprint_l((int)x, locale) != (32 <= x && x <= 126)) return 0;
    if (isspace_l((int)x, locale) != ((9 <= x && x <= 13) || x == 32)) return 0;
    if (isupper_l((int)x, locale) != (upper)) return 0;
    if (isxdigit_l((int)x, locale) != (digit || (65 <= x && x <= 70) || (97 <= x && x <= 102))) return 0;
    return 1;
}

static U fold_byte(U c) {
    return c >= 65 && c <= 90 ? c+32 : c;
}

static int case_reference(const B *left, const B *right) {
    for (U i = 0; ; ++i) {
        U a = fold_byte(left[i]), b = fold_byte(right[i]);
        if (!left[i] || !right[i] || a != b) return (int)a-(int)b;
    }
}

static int bounded_case_reference(const B *left, const B *right, U count) {
    for (U i = 0; i < count; ++i) {
        U a = fold_byte(left[i]), b = fold_byte(right[i]);
        if (!left[i] || !right[i] || a != b) return (int)a-(int)b;
    }
    return 0;
}

static int name_equals(const B *input, const char *name) {
    for (U i = 0; ; ++i) {
        if (input[i] != (B)name[i]) return 0;
        if (!input[i]) return 1;
    }
}

static U transformation_reference(const B *input) {
    if (name_equals(input, "toupper")) return 1;
    if (name_equals(input, "tolower")) return 2;
    return 0;
}

static const char *classification_names[] = {"alnum", "alpha", "blank", "cntrl", "digit", "graph", "lower", "print", "punct", "space", "upper", "xdigit"};

static U classification_reference(const B *input) {
    for (U i = 0; i < 12; ++i)
        if (name_equals(input, classification_names[i])) return i+1;
    return 0;
}

static B *first_byte_or_nul_reference(B *s, int needle) {
    B target = (B)needle;
    for (U j = 0; ; ++j)
        if (!s[j] || s[j] == target) return s+j;
}

static B *first_byte_reference(B *s, int needle) {
    B target = (B)needle;
    for (U j = 0; ; ++j) {
        if (s[j] == target) return s+j;
        if (!s[j]) return (B *)0;
    }
}

static B *last_byte_reference(B *s, int needle) {
    B *last = (B *)0;
    B target = (B)needle;
    for (U j = 0; ; ++j) {
        B word = s[j];
        if (word == target) last = s+j;
        if (!word) break;
    }
    return last;
}

/* Independent unsigned long division, followed by signed word reconstruction. */
static int parity_division_case(U numerator, U denominator) {
    if (!denominator || (numerator == 0x80000000u && denominator == 0xffffffffu)) return 0;
    U nmag = numerator & 0x80000000u ? 0u-numerator : numerator;
    U dmag = denominator & 0x80000000u ? 0u-denominator : denominator;
    U quotient = 0, remainder = 0;
    for (U bit = 32; bit; --bit) {
        remainder = (remainder << 1) | ((nmag >> (bit-1)) & 1u);
        if (remainder >= dmag) { remainder -= dmag; quotient |= 1u << (bit-1); }
    }
    if ((numerator ^ denominator) & 0x80000000u) quotient = 0u-quotient;
    if (numerator & 0x80000000u) remainder = 0u-remainder;
    parity_ldiv_t result = ldiv((long)numerator, (long)denominator);
    parity_div_t int_result = div((int)numerator, (int)denominator);
    return (U)result.quot != quotient || (U)result.rem != remainder ||
           (U)int_result.quot != quotient || (U)int_result.rem != remainder;
}

static int bounded_plain_reference(const B *left, const B *right, U count) {
    for (U i = 0; i < count; ++i) {
        U a = left[i], b = right[i];
        if (a != b || a == 0) return (int)a - (int)b;
    }
    return 0;
}

static int parity_strncmp_checks(void) {
    if (strncmp((const char *)0, (const char *)0, 0) ||
        strncmp((const char *)0, "x", 0) || strncmp("y", (const char *)0, 0)) return 118;
    B left[128], right[128], saved_left[128], saved_right[128];
    for (U ao = 0; ao < 4; ++ao) for (U bo = 0; bo < 4; ++bo) {
        for (U i = 0; i < 128; ++i) left[i] = right[i] = 0xa5;
        for (U i = 0; i < 8; ++i) left[16+ao+i] = right[16+bo+i] = 0xd1;
        left[16+ao+9] = right[16+bo+9] = 0;
        for (U a = 0; a < 256; ++a) for (U b = 0; b < 256; ++b) {
            left[16+ao+8] = (B)a; right[16+bo+8] = (B)b;
            int expected = (int)a - (int)b;
            if (strncmp((char *)left+16+ao, (char *)right+16+bo, 8) != 0 ||
                strncmp((char *)left+16+ao, (char *)right+16+bo, 9) != expected ||
                strncmp((char *)left+16+ao, (char *)right+16+bo, 0xffffffffu) != expected) return 119;
            for (U i = 0; i < 128; ++i) {
                B le = i == 16+ao+8 ? (B)a : i == 16+ao+9 ? 0 : 16+ao <= i && i < 16+ao+8 ? 0xd1 : 0xa5;
                B re = i == 16+bo+8 ? (B)b : i == 16+bo+9 ? 0 : 16+bo <= i && i < 16+bo+8 ? 0xd1 : 0xa5;
                if (left[i] != le || right[i] != re) return 121;
            }
        }
    }
    for (U ao = 0; ao < 16; ++ao) for (U bo = 0; bo < 16; ++bo)
        for (U stop = 0; stop <= 64; ++stop) for (U kind = 0; kind < 5; ++kind) {
            for (U i = 0; i < 128; ++i) left[i] = right[i] = 0xa5;
            for (U i = 0; i < stop; ++i) left[16+ao+i] = right[16+bo+i] = (B)(0x80+i%63);
            left[16+ao+stop] = kind <= 1 ? 0 : kind == 2 ? 255 : kind == 3 ? 128 : 1;
            right[16+bo+stop] = kind == 0 || kind == 2 ? 0 : kind == 1 ? 255 : kind == 3 ? 127 : 2;
            left[16+ao+stop+1] = right[16+bo+stop+1] = 0;
            for (U i = 0; i < 128; ++i) { saved_left[i] = left[i]; saved_right[i] = right[i]; }
            const U bounds[] = {0, 1, stop, stop+1, stop+2, 0x7fffffffu, 0x80000000u, 0xffffffffu};
            for (U ni = 0; ni < 8; ++ni) {
                int expected = bounded_plain_reference(left+16+ao, right+16+bo, bounds[ni]);
                if (strncmp((char *)left+16+ao, (char *)right+16+bo, bounds[ni]) != expected) return 120;
            }
            for (U i = 0; i < 128; ++i)
                if (left[i] != saved_left[i] || right[i] != saved_right[i]) return 121;
        }
    return 0;
}

static int parity_zero_checks(void) {
    explicit_bzero((void *)0, 0); bzero((void *)0, 0);
    B buffer[608];
    const B patterns[] = {0, 1, 0x7f, 0x80, 0xff};
    for (U offset = 0; offset < 16; ++offset) for (U count = 0; count <= 512; ++count)
        for (U pattern = 0; pattern < 5; ++pattern) for (U which = 0; which < 2; ++which) {
            for (U i = 0; i < 608; ++i) buffer[i] = 0xa5;
            for (U i = 0; i < count; ++i) buffer[32+offset+i] = patterns[pattern];
            if (which) bzero(buffer+32+offset, count); else explicit_bzero(buffer+32+offset, count);
            for (U i = 0; i < 608; ++i) {
                B expected = 32+offset <= i && i < 32+offset+count ? 0 : 0xa5;
                if (buffer[i] != expected) return which ? 123 : 122;
            }
        }
    return 0;
}

static int parity_copy_checks(void) {
    B source[608], destination[608];
    for (U so = 0; so < 16; ++so) for (U d = 0; d < 16; ++d)
        for (U length = 0; length <= 512; ++length) for (U pattern = 0; pattern < 4; ++pattern) {
            for (U i = 0; i < 608; ++i) source[i] = 0x5a;
            for (U i = 0; i < length; ++i)
                source[32+so+i] = pattern == 0 ? 1 : pattern == 1 ? 0xff : pattern == 2 ? 0x80 : (B)(1+(i*71)%255);
            source[32+so+length] = 0;
            for (U which = 0; which < 2; ++which) {
                for (U i = 0; i < 608; ++i) destination[i] = 0xa5;
                char *result = which ? strcpy((char *)destination+32+d, (char *)source+32+so)
                                     : stpcpy((char *)destination+32+d, (char *)source+32+so);
                if (result != (char *)destination+32+d+(which ? 0 : length)) return 124;
                for (U i = 0; i < 608; ++i) {
                    B expected = 32+d <= i && i <= 32+d+length ? source[32+so+i-32-d] : 0xa5;
                    if (destination[i] != expected) return 125;
                    expected = 32+so <= i && i < 32+so+length
                        ? (pattern == 0 ? 1 : pattern == 1 ? 0xff : pattern == 2 ? 0x80 : (B)(1+((i-32-so)*71)%255))
                        : i == 32+so+length ? 0 : 0x5a;
                    if (source[i] != expected) return 126;
                }
            }
        }
    B large_source[4160], large_destination[4160];
    const U lengths[] = {513, 1023, 1024, 2047, 2048, 4095};
    for (U so = 0; so < 16; ++so) for (U d = 0; d < 16; ++d) for (U n = 0; n < 6; ++n) {
        U length = lengths[n];
        for (U i = 0; i < 4160; ++i) large_source[i] = 0x7f;
        large_source[32+so+length] = 0;
        for (U which = 0; which < 2; ++which) {
            for (U i = 0; i < 4160; ++i) large_destination[i] = 0xa5;
            char *result = which ? strcpy((char *)large_destination+32+d, (char *)large_source+32+so)
                                 : stpcpy((char *)large_destination+32+d, (char *)large_source+32+so);
            if (result != (char *)large_destination+32+d+(which ? 0 : length)) return 127;
            for (U i = 0; i < 4160; ++i) {
                B expected = 32+d <= i && i < 32+d+length ? 0x7f : i == 32+d+length ? 0 : 0xa5;
                if (large_destination[i] != expected || large_source[i] != (i == 32+so+length ? 0 : 0x7f)) return 128;
            }
        }
    }
    return 0;
}

static B bounded_copy_pattern(U i) { return (B)(1+(i*71)%255); }
static int bounded_copy_case(U so, U d, U length, U count, int large) {
    B source[4160], destination[4160];
    U capacity = large ? 4160 : 224;
    for (U i = 0; i < capacity; ++i) source[i] = 0x7f;
    for (U i = 0; i < length; ++i) source[32+so+i] = bounded_copy_pattern(i);
    source[32+so+length] = 0;
    for (U which = 0; which < 2; ++which) {
        for (U i = 0; i < capacity; ++i) destination[i] = 0xa5;
        char *result = which ? strncpy((char *)destination+32+d, (char *)source+32+so, count)
                             : stpncpy((char *)destination+32+d, (char *)source+32+so, count);
        U prefix = length < count ? length : count;
        if (result != (char *)destination+32+d+(which ? 0 : prefix)) return 129;
        for (U i = 0; i < capacity; ++i) {
            B expected = 0xa5;
            if (32+d <= i && i < 32+d+count) expected = i-32-d < prefix ? bounded_copy_pattern(i-32-d) : 0;
            if (destination[i] != expected) return 130;
            expected = 32+so <= i && i < 32+so+length ? bounded_copy_pattern(i-32-so)
                       : i == 32+so+length ? 0 : 0x7f;
            if (source[i] != expected) return 131;
        }
    }
    return 0;
}
static int parity_bounded_copy_checks(void) {
    if (stpncpy((char *)0, (char *)0, 0) || strncpy((char *)0, (char *)0, 0)) return 132;
    for (U so = 0; so < 4; ++so) for (U d = 0; d < 4; ++d)
        for (U length = 0; length <= 128; ++length) for (U count = 0; count <= 160; ++count) {
            int result = bounded_copy_case(so, d, length, count, 0);
            if (result) return result;
        }
    const U lengths[] = {0,1,2,3,4,7,8,15,16,31,32,63,64,127,128};
    const U counts[] = {0,1,2,3,4,7,8,15,16,31,32,63,64,65,127,128,129,160};
    for (U so = 0; so < 16; ++so) for (U d = 0; d < 16; ++d)
        for (U n = 0; n < 15; ++n) for (U c = 0; c < 18; ++c) {
            int result = bounded_copy_case(so, d, lengths[n], counts[c], 0);
            if (result) return result;
        }
    const U large_lengths[] = {0,1,3,63,64,65,511,512,513,1023,4095};
    const U large_counts[] = {511,512,513,1023,1024,4095};
    for (U so = 0; so < 16; ++so) for (U d = 0; d < 16; ++d)
        for (U n = 0; n < 11; ++n) for (U c = 0; c < 6; ++c) {
            int result = bounded_copy_case(so, d, large_lengths[n], large_counts[c], 1);
            if (result) return result;
        }
    return 0;
}

static int parity_network32_checks(void) {
    B buffer[48];
    const U high[] = {0,1,0x7f,0x80,0xff,0x7fff,0x8000,0xffff};
    for (U offset = 0; offset < 16; ++offset) for (U low = 0; low < 65536; ++low)
        for (U pattern = 0; pattern < 9; ++pattern) {
            U word = pattern == 8 ? (low << 16) | (low ^ 0xa5a5u) : (high[pattern] << 16) | low;
            U at = 8+offset;
            for (U i = 0; i < 48; ++i) buffer[i] = 0xa5;
            for (U i = 0; i < 4; ++i) buffer[at+i] = (B)(word >> (24-8*i));
            if (ns_get32(buffer+at) != word) return 133;
            ns_put16(word, buffer+at);
            for (U i = 0; i < 48; ++i) {
                B expected = i == at ? (B)(word >> 8) : i == at+1 ? (B)word
                             : i == at+2 ? (B)(word >> 8) : i == at+3 ? (B)word : 0xa5;
                if (buffer[i] != expected) return 134;
            }
            for (U i = 0; i < 48; ++i) buffer[i] = 0xa5;
            ns_put32(word, buffer+at);
            for (U i = 0; i < 48; ++i) {
                B expected = at <= i && i < at+4 ? (B)(word >> (24-8*(i-at))) : 0xa5;
                if (buffer[i] != expected) return 135;
            }
        }
    return 0;
}

static int decimal_case(B *bytes, U capacity, U offset) {
    B saved[1200];
    for (U i = 0; i < capacity; ++i) saved[i] = bytes[i];
    U i = offset;
    while (bytes[i] == 32 || (9 <= bytes[i] && bytes[i] <= 13)) ++i;
    int negative = bytes[i] == 45;
    if (bytes[i] == 43 || bytes[i] == 45) ++i;
    unsigned long long value = 0;
    while (48 <= bytes[i] && bytes[i] <= 57) { value = value*10+(bytes[i]-48); ++i; }
    U expected32 = negative ? 0u-(U)value : (U)value;
    unsigned long long expected64 = negative ? 0ull-value : value;
    if ((U)atoi((char *)bytes+offset) != expected32 || (U)atol((char *)bytes+offset) != expected32) return 136;
    if ((unsigned long long)atoll((char *)bytes+offset) != expected64) return 137;
    for (U j = 0; j < capacity; ++j) if (bytes[j] != saved[j]) return 138;
    return 0;
}
static int parity_decimal_checks(void) {
    B bytes[1200];
    for (U offset = 0; offset < 4; ++offset) for (U first = 0; first < 256; ++first)
        for (U second = 0; second < 256; ++second) {
            for (U i = 0; i < 64; ++i) bytes[i] = 0xa5;
            bytes[8+offset] = (B)first; bytes[9+offset] = (B)second;
            for (U i = 0; i < 12; ++i) bytes[10+offset+i] = (B)(48+(i*7)%10);
            bytes[22+offset] = 0;
            int result = decimal_case(bytes, 64, 8+offset); if (result) return result;
        }
    const U whites[] = {0,1,2,3,4,7,8,15,16,31};
    const B stops[] = {0,32,43,45,47,58,128,255};
    for (U offset = 0; offset < 16; ++offset) for (U wi = 0; wi < 10; ++wi)
        for (U sign = 0; sign < 3; ++sign) for (U length = 0; length <= 96; ++length)
            for (U stop = 0; stop < 8; ++stop) {
                for (U i = 0; i < 256; ++i) bytes[i] = 0xa5;
                U at = 16+offset, cursor = at;
                for (U i = 0; i < whites[wi]; ++i) bytes[cursor++] = i%7 == 6 ? 32 : (B)(9+i%5);
                if (sign) bytes[cursor++] = sign == 1 ? 43 : 45;
                for (U i = 0; i < length; ++i) bytes[cursor++] = (B)(48+(i*7+length)%10);
                bytes[cursor++] = stops[stop]; bytes[cursor] = 0;
                int result = decimal_case(bytes, 256, at); if (result) return result;
            }
    const char *boundaries[] = {"2147483647", "2147483648", "2147483649", "-2147483648", "-2147483649",
        "4294967295", "4294967296", "9223372036854775807", "9223372036854775808",
        "-9223372036854775808", "-9223372036854775809", "18446744073709551615", "18446744073709551616"};
    for (U offset = 0; offset < 16; ++offset) for (U n = 0; n < 13; ++n) {
        for (U i = 0; i < 256; ++i) bytes[i] = 0xa5;
        U i = 0; do { bytes[16+offset+i] = (B)boundaries[n][i]; } while (boundaries[n][i++]);
        int result = decimal_case(bytes, 256, 16+offset); if (result) return result;
    }
    for (U offset = 0; offset < 16; ++offset) for (U sign = 0; sign < 3; ++sign) {
        for (U i = 0; i < 1200; ++i) bytes[i] = 0xa5;
        U cursor = 16+offset;
        if (sign) bytes[cursor++] = sign == 1 ? 43 : 45;
        for (U i = 0; i < 1024; ++i) bytes[cursor++] = (B)(48+(i*7)%10);
        bytes[cursor] = 0;
        int result = decimal_case(bytes, 1200, 16+offset); if (result) return result;
    }
    return 0;
}

static int parity_checks(void) {
    B network[12];
    for (U offset = 0; offset < 4; ++offset) for (U word = 0; word < 65536; ++word) {
        for (U i = 0; i < 12; ++i) network[i] = 0xa5;
        network[offset] = (B)(word >> 8); network[offset+1] = (B)word;
        if (ns_get16(network+offset) != word) return 112;
        for (U i = 0; i < 12; ++i)
            if (network[i] != (i == offset ? (B)(word >> 8) : i == offset+1 ? (B)word : (B)0xa5)) return 112;
    }
    const U flag_patterns[] = {0, 1, 0x100f, 0x7fff, 0x8000, 0xffff};
    B termios[72], termios_saved[72];
    for (U offset = 0; offset < 4; ++offset) for (U word = 0; word < 65536; ++word)
        for (U pattern = 0; pattern < 6; ++pattern) {
            U flags = word | (flag_patterns[pattern] << 16);
            for (U i = 0; i < 72; ++i) termios[i] = 0xe5;
            for (U i = 0; i < 4; ++i) termios[offset+8+i] = (B)(flags >> (8*i));
            for (U i = 0; i < 72; ++i) termios_saved[i] = termios[i];
            if (cfgetispeed(termios+offset) != ((flags >> 16) & 0x100fu) ||
                cfgetospeed(termios+offset) != (flags & 0x100fu) ||
                memcmp(termios, termios_saved, 72)) return 113;
        }
    const U boundaries[] = {0, 1, 2, 3, 7, 0x7ffffffeu, 0x7fffffffu,
        0x80000000u, 0x80000001u, 0xfffffffdu, 0xfffffffeu, 0xffffffffu};
    for (U i = 0; i < 12; ++i) for (U j = 0; j < 12; ++j)
        if (parity_division_case(boundaries[i], boundaries[j])) return 114;
    U sample = 0x6d2b79f5u;
    for (U i = 0; i < 200000; ++i) {
        sample = sample * 1664525u + 1013904223u; U numerator = sample;
        sample = sample * 1664525u + 1013904223u;
        if (parity_division_case(numerator, sample)) return 114;
    }
    B filled[608];
    const U fill_values[] = {0, 1, 127, 128, 255, 256, 0x10000u, 0x12345678u, 0x80000000u, 0xffffffffu};
    if (memset((void *)0, -1, 0) != (void *)0) return 115;
    for (U offset = 0; offset < 16; ++offset) for (U count = 0; count <= 512; ++count)
        for (U vi = 0; vi < 10; ++vi) {
            for (U i = 0; i < 608; ++i) filled[i] = 0xa5;
            if (memset(filled+32+offset, (int)fill_values[vi], count) != filled+32+offset) return 116;
            for (U i = 0; i < 608; ++i) {
                B expected = 32+offset <= i && i < 32+offset+count ? (B)fill_values[vi] : (B)0xa5;
                if (filled[i] != expected) return 117;
            }
        }
    return 0;
}

/* Native checks of the exact assigned musl getenv, isolated to this process. */
extern char *getenv(const char *);
extern char **environ;
static char getenv_test_name_storage[768], getenv_test_entry_storage[4][800], getenv_test_saved_name[768], getenv_test_saved_entries[4][800];
static char *getenv_test_vector[1030];
static void getenv_test_die(unsigned code) { __asm__ volatile("int $0x80" : : "a"(1), "b"(code) : "memory"); __builtin_unreachable(); }
static void getenv_test_fill(char *p,unsigned n,unsigned c) { for(unsigned i=0;i<n;i++) p[i]=(char)c; }
static void getenv_test_copy(char *d,const char *s,unsigned n) { for(unsigned i=0;i<n;i++) d[i]=s[i]; }
static int getenv_test_same(const char *a,const char *b,unsigned n) { for(unsigned i=0;i<n;i++) if(a[i]!=b[i]) return 0; return 1; }
static unsigned getenv_test_slen(const char *p) { unsigned n=0;while(p[n]) n++;return n; }
static char *getenv_test_oracle(const char *name) {
 unsigned n=getenv_test_slen(name);if(!n) return (char*)0;
 for(unsigned i=0;i<n;i++) if(name[i]=='=') return (char*)0;
 if(!environ) return (char*)0;
 for(unsigned j=0;environ[j];j++) {
  unsigned i=0;while(i<n && environ[j][i] && name[i]==environ[j][i]) i++;
  if(i==n && environ[j][i]=='=') return environ[j]+i+1;
 }
 return (char*)0;
}
static void getenv_test_check(char *name) {
 char *expected=getenv_test_oracle(name);
 getenv_test_copy(getenv_test_saved_name,getenv_test_name_storage,sizeof getenv_test_name_storage);
 for(unsigned j=0;j<4;j++) getenv_test_copy(getenv_test_saved_entries[j],getenv_test_entry_storage[j],sizeof getenv_test_entry_storage[j]);
 if(getenv(name)!=expected) getenv_test_die(11);
 if(!getenv_test_same(getenv_test_saved_name,getenv_test_name_storage,sizeof getenv_test_name_storage)) getenv_test_die(12);
 for(unsigned j=0;j<4;j++) if(!getenv_test_same(getenv_test_saved_entries[j],getenv_test_entry_storage[j],sizeof getenv_test_entry_storage[j])) getenv_test_die(13);
}
static void getenv_test_run(void) {
 char **old=environ;
 getenv_test_fill(getenv_test_name_storage,sizeof getenv_test_name_storage,0xa5);
 for(unsigned j=0;j<4;j++) getenv_test_fill(getenv_test_entry_storage[j],sizeof getenv_test_entry_storage[j],0x5a);
 getenv_test_name_storage[32]='A';getenv_test_name_storage[33]=0;
 environ=(char**)0;getenv_test_check(getenv_test_name_storage+32);
 environ=getenv_test_vector;getenv_test_vector[0]=0;getenv_test_check(getenv_test_name_storage+32);
 for(unsigned length=0;length<=256;length++) for(unsigned alignment=0;alignment<16;alignment++) {
  getenv_test_fill(getenv_test_name_storage,sizeof getenv_test_name_storage,0xa5);
  char *name=getenv_test_name_storage+32+alignment;
  for(unsigned i=0;i<length;i++) name[i]=(char)('A'+i%26);
  name[length]=0;
  for(unsigned j=0;j<4;j++) {
   getenv_test_fill(getenv_test_entry_storage[j],sizeof getenv_test_entry_storage[j],0x5a);
   char *entry=getenv_test_entry_storage[j]+32+(alignment+5*j)%16;
   getenv_test_copy(entry,name,length);entry[length]='=';entry[length+1]=(char)('0'+j);entry[length+2]=0;
   getenv_test_vector[j]=entry;
  }
  getenv_test_vector[4]=0;
  for(unsigned selected=0;selected<5;selected++) {
   for(unsigned j=0;j<4;j++) {
    unsigned off=32+(alignment+5*j)%16;
    getenv_test_entry_storage[j][off+length]=(j==selected?'=':'_');
   }
   getenv_test_check(name);
  }
  /* A NUL before '=' and a longer prefix are both misses. */
  for(unsigned j=0;j<4;j++) getenv_test_vector[j][length]=0;
  getenv_test_check(name);
  if(length) {
   for(unsigned j=0;j<4;j++) { getenv_test_vector[j][length]='=';getenv_test_vector[j][length/2]='!'; }
   getenv_test_check(name);
   name[length/2]='=';getenv_test_check(name);
  }
 }
 for(unsigned c=1;c<256;c++) for(unsigned alignment=0;alignment<16;alignment++) {
  char *name=getenv_test_name_storage+32+alignment;name[0]=(char)c;name[1]=0;
  for(unsigned j=0;j<4;j++) { char *entry=getenv_test_entry_storage[j]+32+j;entry[0]=(char)c;entry[1]='=';entry[2]=(char)('a'+j);entry[3]=0;getenv_test_vector[j]=entry; }
  getenv_test_vector[4]=0;getenv_test_check(name);
 }
 getenv_test_name_storage[32]='K';getenv_test_name_storage[33]='E';getenv_test_name_storage[34]='Y';getenv_test_name_storage[35]=0;
 getenv_test_copy(getenv_test_entry_storage[0]+32,"KEY=value",10);getenv_test_copy(getenv_test_entry_storage[1]+32,"KEY_OTHER=miss",15);
 for(unsigned selected=0;selected<4;selected++) {
  for(unsigned j=0;j<1024;j++) getenv_test_vector[j]=getenv_test_entry_storage[1]+32;
  if(selected<3) getenv_test_vector[(unsigned[]){0,511,1023}[selected]]=getenv_test_entry_storage[0]+32;
  getenv_test_vector[1024]=0;getenv_test_check(getenv_test_name_storage+32);
 }
 environ=old;
}

/* Exact assigned musl memcpy: nonoverlapping copies, every alignment and canaries. */
extern void *memcpy(void *, const void *, U);
static unsigned char memcpy_test_storage[2][8192], memcpy_test_original[2][8192];
__attribute__((noreturn)) static void memcpy_test_die(U code) {
 __asm__ volatile("int $0x80" : : "a"(1),"b"(code) : "memory");__builtin_unreachable();
}
static void memcpy_test_one(U n,U da,U sa,U pattern,U direction) {
 unsigned char *dst=memcpy_test_storage[direction]+64+da,*src=memcpy_test_storage[1-direction]+64+sa;
 for(U which=0;which<2;which++) for(U i=0;i<8192;i++) {
  unsigned char c=which==direction?0x6d:(pattern==0?(unsigned char)(i*71+(i>>3)*17):pattern==1?0:pattern==2?255:(i&1?0x55:0xaa));
  memcpy_test_storage[which][i]=c;memcpy_test_original[which][i]=c;
 }
 if(memcpy(dst,src,n)!=dst) memcpy_test_die(21);
 for(U i=0;i<8192;i++) {
  if(memcpy_test_storage[1-direction][i]!=memcpy_test_original[1-direction][i]) memcpy_test_die(22);
  unsigned char expected=(64+da<=i && i<64+da+n)?memcpy_test_original[1-direction][64+sa+i-(64+da)]:memcpy_test_original[direction][i];
  if(memcpy_test_storage[direction][i]!=expected) memcpy_test_die(23);
 }
}
static void memcpy_test_run(void) {
 if(memcpy((void*)0,(void*)0,0)!=(void*)0) memcpy_test_die(24);
 if(memcpy(memcpy_test_storage[0],(void*)0,0)!=memcpy_test_storage[0]) memcpy_test_die(25);
 if(memcpy((void*)0,memcpy_test_storage[0],0)!=(void*)0) memcpy_test_die(26);
 for(U n=0;n<=512;n++) for(U da=0;da<16;da++) for(U sa=0;sa<16;sa++) for(U pattern=0;pattern<4;pattern++)
  memcpy_test_one(n,da,sa,pattern,n&1);
 const U sizes[]={513,1023,1024,2047,2048,4095};
 for(U t=0;t<sizeof sizes/sizeof sizes[0];t++) for(U da=0;da<16;da++) for(U sa=0;sa<16;sa++) for(U direction=0;direction<2;direction++)
  memcpy_test_one(sizes[t],da,sa,t%4,direction);

}

/* Exact assigned musl: conditional copy, binary bytes, first match and canaries. */
extern void *memccpy(void *,const void *,int,U);
static unsigned char memccpy_test_storage[2][4096],memccpy_test_original[2][4096];
__attribute__((noreturn)) static void memccpy_test_die(U c){__asm__ volatile("int $0x80"::"a"(1),"b"(c):"memory");__builtin_unreachable();}
static void memccpy_test_one(U n,U da,U sa,U needle,U hit,U direction){
 unsigned char *d=memccpy_test_storage[direction]+32+da,*s=memccpy_test_storage[1-direction]+32+sa;
 unsigned char c=(unsigned char)needle;
 for(U w=0;w<2;w++)for(U i=0;i<4096;i++)memccpy_test_storage[w][i]=w==direction?0x6d:(unsigned char)(c+1+(i%255));
 if(hit<n){s[hit]=c;if(hit+1<n)s[hit+1]=c;}
 for(U w=0;w<2;w++)for(U i=0;i<4096;i++)memccpy_test_original[w][i]=memccpy_test_storage[w][i];
 U copied=n;void *r=0;
 for(U i=0;i<n;i++)if(s[i]==c){copied=i+1;r=d+copied;break;}
 if(memccpy(d,s,(int)needle,n)!=r)memccpy_test_die(31);
 for(U i=0;i<4096;i++){
  if(memccpy_test_storage[1-direction][i]!=memccpy_test_original[1-direction][i])memccpy_test_die(32);
  unsigned char expected=(32+da<=i&&i<32+da+copied)?memccpy_test_original[1-direction][32+sa+i-(32+da)]:memccpy_test_original[direction][i];
  if(memccpy_test_storage[direction][i]!=expected)memccpy_test_die(33);
 }
}
static void memccpy_test_run(void){
 if(memccpy(0,0,0,0)!=0||memccpy(memccpy_test_storage[0],0,-1,0)!=0||memccpy(0,memccpy_test_storage[0],255,0)!=0)memccpy_test_die(34);
 const U needles[]={0,1,127,128,255,256,0xffffffff,0x123456aa};
 for(U da=0;da<16;da++)for(U sa=0;sa<16;sa++)for(U n=0;n<=40;n++)for(U c=0;c<8;c++){
  memccpy_test_one(n,da,sa,needles[c],n,n&1);
  if(n){memccpy_test_one(n,da,sa,needles[c],0,n&1);memccpy_test_one(n,da,sa,needles[c],n-1,n&1);memccpy_test_one(n,da,sa,needles[c],n/2,n&1);}
 }
 for(U c=0;c<256;c++)for(U hit=0;hit<=256;hit++)memccpy_test_one(256,c%16,(c/16)%16,c,hit,c&1);
 const U sizes[]={63,64,65,127,128,129,255,256,257,511,512,513,1023,1024,2047};
 for(U t=0;t<15;t++)for(U a=0;a<16;a++)for(U dir=0;dir<2;dir++){
  memccpy_test_one(sizes[t],a,a,0x100,t,dir);memccpy_test_one(sizes[t],a,(a+1)%16,0xffffffff,sizes[t],dir);
 }

}

/* Exact assigned musl mempcpy: nonoverlapping copies, every alignment and canaries. */
extern void *mempcpy(void *, const void *, U);
static unsigned char mempcpy_test_storage[2][8192], mempcpy_test_original[2][8192];
__attribute__((noreturn)) static void mempcpy_test_die(U code) {
 __asm__ volatile("int $0x80" : : "a"(1),"b"(code) : "memory");__builtin_unreachable();
}
static void mempcpy_test_one(U n,U da,U sa,U pattern,U direction) {
 unsigned char *dst=mempcpy_test_storage[direction]+64+da,*src=mempcpy_test_storage[1-direction]+64+sa;
 for(U which=0;which<2;which++) for(U i=0;i<8192;i++) {
  unsigned char c=which==direction?0x6d:(pattern==0?(unsigned char)(i*71+(i>>3)*17):pattern==1?0:pattern==2?255:(i&1?0x55:0xaa));
  mempcpy_test_storage[which][i]=c;mempcpy_test_original[which][i]=c;
 }
 if(mempcpy(dst,src,n)!=dst+n) mempcpy_test_die(21);
 for(U i=0;i<8192;i++) {
  if(mempcpy_test_storage[1-direction][i]!=mempcpy_test_original[1-direction][i]) mempcpy_test_die(22);
  unsigned char expected=(64+da<=i && i<64+da+n)?mempcpy_test_original[1-direction][64+sa+i-(64+da)]:mempcpy_test_original[direction][i];
  if(mempcpy_test_storage[direction][i]!=expected) mempcpy_test_die(23);
 }
}
static void mempcpy_test_run(void) {
 if(mempcpy((void*)0,(void*)0,0)!=(void*)0) mempcpy_test_die(24);
 if(mempcpy(mempcpy_test_storage[0],(void*)0,0)!=mempcpy_test_storage[0]) mempcpy_test_die(25);
 if(mempcpy((void*)0,mempcpy_test_storage[0],0)!=(void*)0) mempcpy_test_die(26);
 for(U n=0;n<=256;n++) for(U da=0;da<16;da++) for(U sa=0;sa<16;sa++) for(U pattern=0;pattern<4;pattern++)
  mempcpy_test_one(n,da,sa,pattern,n&1);
 const U sizes[]={513,1023,1024,2047,2048,4095};
 for(U t=0;t<sizeof sizes/sizeof sizes[0];t++) for(U da=0;da<16;da++) for(U sa=0;sa<16;sa++) for(U direction=0;direction<2;direction++)
  mempcpy_test_one(sizes[t],da,sa,t%4,direction);

}

/* Exact musl string-span checks: all bytes, strcspn_test_reject sizes, alignments, canaries. */
extern U strcspn(const char *,const char *);
static unsigned char strcspn_test_input[2048],strcspn_test_reject[2048],strcspn_test_input0[2048],strcspn_test_reject0[2048];
__attribute__((noreturn)) static void strcspn_test_die(U c){__asm__ volatile("int $0x80"::"a"(1),"b"(c):"memory");__builtin_unreachable();}
static void strcspn_test_one(U n,U r,U a,U b,U seed){
 unsigned char *p=strcspn_test_input+32+a,*q=strcspn_test_reject+32+b;unsigned char seen[256];
 for(U c=0;c<256;c++)seen[c]=0;
 for(U i=0;i<2048;i++){strcspn_test_input[i]=0xa5;strcspn_test_reject[i]=0x5a;}
 for(U i=0;i<n;i++){p[i]=(unsigned char)(1+((i*71+seed*13+(i>>2))%255));}p[n]=0;
 for(U i=0;i<r;i++){q[i]=(unsigned char)(1+((i*17+seed)%255));seen[q[i]]=1;}q[r]=0;
 for(U i=0;i<2048;i++){strcspn_test_input0[i]=strcspn_test_input[i];strcspn_test_reject0[i]=strcspn_test_reject[i];}
 U expected=0;while(p[expected]&&!seen[p[expected]])expected++;
 if(strcspn((const char*)p,(const char*)q)!=expected)strcspn_test_die(41);
 for(U i=0;i<2048;i++)if(strcspn_test_input[i]!=strcspn_test_input0[i]||strcspn_test_reject[i]!=strcspn_test_reject0[i])strcspn_test_die(42);
}
static void strcspn_test_run(void){
 const U sizes[]={0,1,2,3,7,31,32,33,127,255,256,511};
 for(U a=0;a<16;a++)for(U b=0;b<16;b++)for(U n=0;n<=128;n++)for(U j=0;j<12;j++)strcspn_test_one(n,sizes[j],a,b,n+j);
 for(U c=1;c<256;c++)for(U a=0;a<16;a++){
  for(U i=0;i<2048;i++){strcspn_test_input[i]=0xa5;strcspn_test_reject[i]=0x5a;}
  unsigned char *p=strcspn_test_input+32+a,*q=strcspn_test_reject+32+a;
  for(U i=0;i<256;i++){p[i]=(unsigned char)c;}p[256]=0;
  q[0]=(unsigned char)c;q[1]=0;if(strcspn((char*)p,(char*)q)!=0)strcspn_test_die(43);
  q[0]=(unsigned char)(c==255?1:c+1);if(strcspn((char*)p,(char*)q)!=256)strcspn_test_die(44);
  q[1]=(unsigned char)c;q[2]=0;if(strcspn((char*)p,(char*)q)!=0)strcspn_test_die(45);
  q[0]=0;if(strcspn((char*)p,(char*)q)!=256)strcspn_test_die(46);
 }
 for(U a=0;a<16;a++)for(U j=0;j<12;j++)strcspn_test_one(1023,sizes[j],a,(a+1)%16,j);

}

/* Exact musl bounded string copy: full returned length, truncation and canaries. */
extern U strlcpy(char *,const char *,U);
static unsigned char strlcpy_test_storage[2][8192],strlcpy_test_original[2][8192];
__attribute__((noreturn)) static void strlcpy_test_die(U c){__asm__ volatile("int $0x80"::"a"(1),"b"(c):"memory");__builtin_unreachable();}
static void strlcpy_test_one(U len,U n,U da,U sa,U pattern,U dir){
 unsigned char *d=strlcpy_test_storage[dir]+32+da,*s=strlcpy_test_storage[1-dir]+32+sa;
 for(U w=0;w<2;w++){for(U i=0;i<8192;i++){strlcpy_test_storage[w][i]=w==dir?0x6d:(unsigned char)(1+((i*71+(i>>2)*17+pattern)%255));}}
 for(U i=0;i<len;i++){if(pattern==1){s[i]=1;}if(pattern==2){s[i]=255;}}s[len]=0;
 for(U w=0;w<2;w++){for(U i=0;i<8192;i++){strlcpy_test_original[w][i]=strlcpy_test_storage[w][i];}}
 U copied=n?(len<n-1?len:n-1):0;
 if(strlcpy((char*)d,(char*)s,n)!=len){strlcpy_test_die(51);}
 for(U i=0;i<8192;i++){
  if(strlcpy_test_storage[1-dir][i]!=strlcpy_test_original[1-dir][i]){strlcpy_test_die(52);}
  unsigned char expected=strlcpy_test_original[dir][i];
  if(32+da<=i&&i<32+da+copied){expected=strlcpy_test_original[1-dir][32+sa+i-(32+da)];}
  if(n&&i==32+da+copied){expected=0;}
  if(strlcpy_test_storage[dir][i]!=expected){strlcpy_test_die(53);}
 }
}
static void strlcpy_test_run(void){
 const U counts[]={0,1,2,3,4,7,8,15,16,31,32,63,64,127,128,129,256};
 for(U len=0;len<=128;len++){for(U j=0;j<17;j++){for(U da=0;da<16;da++){for(U sa=0;sa<16;sa++){strlcpy_test_one(len,counts[j],da,sa,len%3,len&1);}}}}
 for(U a=0;a<16;a++){for(U c=1;c<256;c++){
  for(U i=0;i<257;i++){strlcpy_test_storage[0][32+a+i]=(unsigned char)c;}strlcpy_test_storage[0][32+a+257]=0;
  if(strlcpy((char*)0,(char*)(strlcpy_test_storage[0]+32+a),0)!=257){strlcpy_test_die(54);}
 }}
 const U lengths[]={255,256,257,511,512,1023,2047,4095};
 const U limits[]={0,1,2,3,4,31,32,255,512,1024,4096,0x80000000,0xffffffff};
 for(U t=0;t<8;t++){for(U j=0;j<13;j++){for(U a=0;a<16;a++){for(U dir=0;dir<2;dir++){strlcpy_test_one(lengths[t],limits[j],a,(a+j)%16,t%3,dir);}}}}

}

/* Exact musl first accept-member pointer checks: all bytes, strpbrk_test_reject sizes, alignments, canaries. */
extern char *strpbrk(const char *,const char *);
static unsigned char strpbrk_test_input[2048],strpbrk_test_reject[2048],strpbrk_test_input0[2048],strpbrk_test_reject0[2048];
__attribute__((noreturn)) static void strpbrk_test_die(U c){__asm__ volatile("int $0x80"::"a"(1),"b"(c):"memory");__builtin_unreachable();}
static void strpbrk_test_one(U n,U r,U a,U b,U seed){
 unsigned char *p=strpbrk_test_input+32+a,*q=strpbrk_test_reject+32+b;unsigned char seen[256];
 for(U c=0;c<256;c++)seen[c]=0;
 for(U i=0;i<2048;i++){strpbrk_test_input[i]=0xa5;strpbrk_test_reject[i]=0x5a;}
 for(U i=0;i<n;i++){p[i]=(unsigned char)(1+((i*71+seed*13+(i>>2))%255));}p[n]=0;
 for(U i=0;i<r;i++){q[i]=(unsigned char)(1+((i*17+seed)%255));seen[q[i]]=1;}q[r]=0;
 for(U i=0;i<2048;i++){strpbrk_test_input0[i]=strpbrk_test_input[i];strpbrk_test_reject0[i]=strpbrk_test_reject[i];}
 U expected=0;while(p[expected]&&!seen[p[expected]])expected++;
 if(strpbrk((const char*)p,(const char*)q)!=(p[expected]?(char*)p+expected:(char*)0)){strpbrk_test_die(41);}
 for(U i=0;i<2048;i++)if(strpbrk_test_input[i]!=strpbrk_test_input0[i]||strpbrk_test_reject[i]!=strpbrk_test_reject0[i])strpbrk_test_die(42);
}
static void strpbrk_test_run(void){
 const U sizes[]={0,1,2,3,7,31,32,33,127,255,256,511};
 for(U a=0;a<16;a++)for(U b=0;b<16;b++)for(U n=0;n<=128;n++)for(U j=0;j<12;j++)strpbrk_test_one(n,sizes[j],a,b,n+j);
 for(U c=1;c<256;c++)for(U a=0;a<16;a++){
  for(U i=0;i<2048;i++){strpbrk_test_input[i]=0xa5;strpbrk_test_reject[i]=0x5a;}
  unsigned char *p=strpbrk_test_input+32+a,*q=strpbrk_test_reject+32+a;
  for(U i=0;i<256;i++){p[i]=(unsigned char)c;}p[256]=0;
  q[0]=(unsigned char)c;q[1]=0;if(strpbrk((char*)p,(char*)q)!=(char*)p)strpbrk_test_die(43);
  q[0]=(unsigned char)(c==255?1:c+1);if(strpbrk((char*)p,(char*)q)!=(char*)0)strpbrk_test_die(44);
  q[1]=(unsigned char)c;q[2]=0;if(strpbrk((char*)p,(char*)q)!=(char*)p)strpbrk_test_die(45);
  q[0]=0;if(strpbrk((char*)p,(char*)q)!=(char*)0)strpbrk_test_die(46);
 }
 for(U a=0;a<16;a++)for(U j=0;j<12;j++)strpbrk_test_one(1023,sizes[j],a,(a+1)%16,j);

}

/* Encoded terminal speeds and TLS errno on the exact assigned musl ELF. */
extern int cfsetispeed(void *,U),cfsetospeed(void *,U),cfsetspeed(void *,U);
extern int *__errno_location(void);
static unsigned char cfset_test_term[128],cfset_test_saved[128];
__attribute__((noreturn)) static void cfset_test_die(U c){__asm__ volatile("int $0x80"::"a"(1),"b"(c):"memory");__builtin_unreachable();}
static int cfset_test_call(U which,void *p,U speed){if(which==0){return cfsetispeed(p,speed);}if(which==1){return cfsetospeed(p,speed);}return cfsetspeed(p,speed);}
static void cfset_test_one(U which,U align,U speed,U flag,U nullp){
 unsigned char *p=cfset_test_term+32+align;U mask=0x100f,valid=(speed&~mask)==0;
 for(U i=0;i<128;i++){cfset_test_term[i]=(unsigned char)(i*37+flag);}
 for(U i=0;i<4;i++){p[8+i]=(unsigned char)(flag>>(8*i));}
 for(U i=0;i<128;i++){cfset_test_saved[i]=cfset_test_term[i];}
 *__errno_location()=17239;
 int result=cfset_test_call(which,nullp?(void*)0:p,speed);
 if(result!=(valid?0:-1)){cfset_test_die(61);}
 if(*__errno_location()!=(valid?17239:22)){cfset_test_die(62);}
 U expected=flag;
 if(valid){if(which==0){expected=(flag&~(mask<<16))|(speed<<16);}else if(which==1){expected=(flag&~mask)|speed;}else{expected=(flag&~(mask|(mask<<16)))|speed;}}
 for(U i=0;i<128;i++){
  unsigned char want=cfset_test_saved[i];
  if(valid&&32+align+8<=i&&i<32+align+12){want=(unsigned char)(expected>>(8*(i-32-align-8)));}
  if(cfset_test_term[i]!=want){cfset_test_die(63);}
 }
}
static void cfset_test_run(void){
 U thread;__asm__ volatile("movl %%gs:0,%0":"=r"(thread));
 if((U)__errno_location()!=thread+28){cfset_test_die(64);}
 const U flags[]={0,1,0xffffffff,0x100f100f,0xeff0eff0,0x80000000,0x55aa33cc,0x12345678};
 for(U which=0;which<3;which++){
  for(U a=0;a<16;a++){for(U n=0;n<32;n++){U speed=(n&15)|((n&16)<<8);for(U f=0;f<8;f++){cfset_test_one(which,a,speed,flags[f],0);}}}
  for(U bit=0;bit<32;bit++){U speed=1U<<bit;if(speed&~0x100fU){for(U a=0;a<16;a++){cfset_test_one(which,a,speed,flags[a%8],0);cfset_test_one(which,a,speed,flags[a%8],1);}}}
  for(U speed=0;speed<65536;speed++){cfset_test_one(which,speed%16,speed,speed*2654435761U,0);if(speed&~0x100fU){cfset_test_one(which,0,speed,0,1);}}
  U state=0x1234abcd;for(U i=0;i<4096;i++){state=state*1664525U+1013904223U;cfset_test_one(which,i%16,state,~state,0);}
 }

}

/* Destructive token splitting, strsep_test_original positions and exact modified bytes. */
extern char *strsep(char **,const char *);
static unsigned char strsep_test_input[4096],strsep_test_original[4096],strsep_test_expected[4096],strsep_test_delim[1024],strsep_test_delim0[1024];
__attribute__((noreturn)) static void strsep_test_die(U c){__asm__ volatile("int $0x80"::"a"(1),"b"(c):"memory");__builtin_unreachable();}
static void strsep_test_one(U n,U r,U a,U b,U seed){
 unsigned char *p=strsep_test_input+32+a,*q=strsep_test_delim+32+b;U seen[256];
 for(U c=0;c<256;c++){seen[c]=0;}
 for(U i=0;i<4096;i++){strsep_test_input[i]=0xa5;}
 for(U i=0;i<1024;i++){strsep_test_delim[i]=0x5a;}
 for(U i=0;i<n;i++){p[i]=(unsigned char)(1+((i*71+seed*13+(i>>2))%255));}p[n]=0;
 for(U i=0;i<r;i++){q[i]=(unsigned char)(1+((i*17+seed)%255));seen[q[i]]=1;}q[r]=0;
 for(U i=0;i<4096;i++){strsep_test_original[i]=strsep_test_input[i];strsep_test_expected[i]=strsep_test_input[i];}
 for(U i=0;i<1024;i++){strsep_test_delim0[i]=strsep_test_delim[i];}
 char *cursor=(char*)p;U pos=0;
 for(U count=0;count<=n+1;count++){
  if(!cursor){if(strsep(&cursor,(char*)q)!=(char*)0||cursor!=(char*)0){strsep_test_die(71);}break;}
  U stop=pos;while(strsep_test_original[32+a+stop]&&!seen[strsep_test_original[32+a+stop]]){stop++;}
  char *token=strsep(&cursor,(char*)q);if(token!=(char*)p+pos){strsep_test_die(72);}
  if(stop<n){strsep_test_expected[32+a+stop]=0;if(cursor!=(char*)p+stop+1){strsep_test_die(73);}pos=stop+1;}else{if(cursor!=(char*)0){strsep_test_die(74);}}
  for(U i=0;i<4096;i++){if(strsep_test_input[i]!=strsep_test_expected[i]){strsep_test_die(75);}}
  for(U i=0;i<1024;i++){if(strsep_test_delim[i]!=strsep_test_delim0[i]){strsep_test_die(76);}}
 }
}
static void strsep_test_run(void){
 char *p=(char*)0;if(strsep(&p,(char*)0)!=(char*)0||p!=(char*)0){strsep_test_die(77);}
 const U sizes[]={0,1,2,3,7,31,32,127,255,256,511};
 for(U a=0;a<16;a++){for(U b=0;b<16;b++){for(U n=0;n<=64;n++){for(U j=0;j<11;j++){strsep_test_one(n,sizes[j],a,b,n+j);}}}}
 for(U a=0;a<16;a++){for(U j=0;j<11;j++){strsep_test_one(1023,sizes[j],a,(a+j)%16,j);}}
 for(U c=1;c<256;c++){
  unsigned char *s=strsep_test_input+32,*q=strsep_test_delim+32;for(U i=0;i<128;i++){s[i]=(unsigned char)c;}s[128]=0;q[0]=(unsigned char)c;q[1]=0;
  char *cursor=(char*)s;for(U i=0;i<=128;i++){char *token=strsep(&cursor,(char*)q);if(token!=(char*)s+i||*token){strsep_test_die(78);}}
  if(cursor!=(char*)0){strsep_test_die(79);}
 }

}

/* Exact musl string-span checks: all bytes, strspn_test_reject sizes, alignments, canaries. */
extern U strspn(const char *,const char *);
static unsigned char strspn_test_input[2048],strspn_test_reject[2048],strspn_test_input0[2048],strspn_test_reject0[2048];
__attribute__((noreturn)) static void strspn_test_die(U c){__asm__ volatile("int $0x80"::"a"(1),"b"(c):"memory");__builtin_unreachable();}
static void strspn_test_one(U n,U r,U a,U b,U seed){
 unsigned char *p=strspn_test_input+32+a,*q=strspn_test_reject+32+b;unsigned char seen[256];
 for(U c=0;c<256;c++)seen[c]=0;
 for(U i=0;i<2048;i++){strspn_test_input[i]=0xa5;strspn_test_reject[i]=0x5a;}
 for(U i=0;i<n;i++){p[i]=(unsigned char)(1+((i*71+seed*13+(i>>2))%255));}p[n]=0;
 for(U i=0;i<r;i++){q[i]=(unsigned char)(1+((i*17+seed)%255));seen[q[i]]=1;}q[r]=0;
 for(U i=0;i<2048;i++){strspn_test_input0[i]=strspn_test_input[i];strspn_test_reject0[i]=strspn_test_reject[i];}
 U expected=0;while(p[expected]&&seen[p[expected]])expected++;
 if(strspn((const char*)p,(const char*)q)!=expected)strspn_test_die(41);
 for(U i=0;i<2048;i++)if(strspn_test_input[i]!=strspn_test_input0[i]||strspn_test_reject[i]!=strspn_test_reject0[i])strspn_test_die(42);
}
static void strspn_test_run(void){
 if(strspn((char*)0,"")!=0){strspn_test_die(47);}
 const U sizes[]={0,1,2,3,7,31,32,33,127,255,256,511};
 for(U a=0;a<16;a++)for(U b=0;b<16;b++)for(U n=0;n<=128;n++)for(U j=0;j<12;j++)strspn_test_one(n,sizes[j],a,b,n+j);
 for(U c=1;c<256;c++)for(U a=0;a<16;a++){
  for(U i=0;i<2048;i++){strspn_test_input[i]=0xa5;strspn_test_reject[i]=0x5a;}
  unsigned char *p=strspn_test_input+32+a,*q=strspn_test_reject+32+a;
  for(U i=0;i<256;i++){p[i]=(unsigned char)c;}p[256]=0;
  q[0]=(unsigned char)c;q[1]=0;if(strspn((char*)p,(char*)q)!=256)strspn_test_die(43);
  q[0]=(unsigned char)(c==255?1:c+1);if(strspn((char*)p,(char*)q)!=0)strspn_test_die(44);
  q[1]=(unsigned char)c;q[2]=0;if(strspn((char*)p,(char*)q)!=256)strspn_test_die(45);
  q[0]=0;if(strspn((char*)p,(char*)q)!=0)strspn_test_die(46);
 }
 for(U a=0;a<16;a++)for(U j=0;j<12;j++)strspn_test_one(1023,sizes[j],a,(a+1)%16,j);

}

/* Actual static-state tokenizer: skipped delimiters, tokens and exact writes. */
extern char *strtok(char *,const char *);
static unsigned char strtok_native_input[4096],strtok_native_original[4096],strtok_native_expected[4096],strtok_native_delim[1024],strtok_native_delim0[1024];
__attribute__((noreturn)) static void strtok_native_die(U c){__asm__ volatile("int $0x80"::"a"(1),"b"(c):"memory");__builtin_unreachable();}
static void strtok_native_one(U n,U r,U a,U b,U seed){
 unsigned char *p=strtok_native_input+32+a,*q=strtok_native_delim+32+b;U seen[256];
 for(U c=0;c<256;c++){seen[c]=0;}
 for(U i=0;i<4096;i++){strtok_native_input[i]=0xa5;}
 for(U i=0;i<1024;i++){strtok_native_delim[i]=0x5a;}
 for(U i=0;i<n;i++){p[i]=(unsigned char)(1+((i*71+seed*13+(i>>2))%255));}p[n]=0;
 for(U i=0;i<r;i++){q[i]=(unsigned char)(1+((i*17+seed)%255));seen[q[i]]=1;}q[r]=0;
 for(U i=0;i<4096;i++){strtok_native_original[i]=strtok_native_input[i];strtok_native_expected[i]=strtok_native_input[i];}
 for(U i=0;i<1024;i++){strtok_native_delim0[i]=strtok_native_delim[i];}
 U pos=0;
 for(U count=0;count<=n+1;count++){
  while(pos<n&&seen[strtok_native_original[32+a+pos]]){pos++;}
  U stop=pos;while(stop<n&&!seen[strtok_native_original[32+a+stop]]){stop++;}
  char *token=strtok(count?(char*)0:(char*)p,(char*)q);
  if(token!=(pos<n?(char*)p+pos:(char*)0)){strtok_native_die(81);}
  if(pos<n&&stop<n){strtok_native_expected[32+a+stop]=0;}
  for(U i=0;i<4096;i++){if(strtok_native_input[i]!=strtok_native_expected[i]){strtok_native_die(82);}}
  for(U i=0;i<1024;i++){if(strtok_native_delim[i]!=strtok_native_delim0[i]){strtok_native_die(83);}}
  if(pos==n){for(U i=0;i<3;i++){if(strtok((char*)0,(char*)0)!=(char*)0){strtok_native_die(84);}}break;}
  pos=stop<n?stop+1:n;
 }
}
static int strtok_native_cases(void){
 if(strtok((char*)0,(char*)0)!=(char*)0){strtok_native_die(85);}
 const U sizes[]={0,1,2,3,7,31,32,127,255,256,511};
 for(U a=0;a<16;a++){for(U b=0;b<16;b++){for(U n=0;n<=64;n++){for(U j=0;j<11;j++){strtok_native_one(n,sizes[j],a,b,n+j);}}}}
 for(U a=0;a<16;a++){for(U j=0;j<11;j++){strtok_native_one(1023,sizes[j],a,(a+j)%16,j);}}
 for(U c=1;c<256;c++){
  unsigned char *s=strtok_native_input+32,*q=strtok_native_delim+32;for(U i=0;i<128;i++){s[i]=(unsigned char)c;}s[128]=0;q[0]=(unsigned char)c;q[1]=0;
  if(strtok((char*)s,(char*)q)!=(char*)0||strtok((char*)0,(char*)0)!=(char*)0){strtok_native_die(86);}
 }
 char changing[]=",,,a,b:c,,d";
 if(strtok(changing,",")!=changing+3){strtok_native_die(87);}
 if(strtok((char*)0,":")!=changing+5){strtok_native_die(88);}
 if(strtok((char*)0,",")!=changing+7){strtok_native_die(89);}
 if(strtok((char*)0,",")!=changing+10||strtok((char*)0,",")!=(char*)0){strtok_native_die(90);}
 char first[]="a,b,c",second[]="x:y";
 if(strtok(first,",")!=first||strtok(second,":")!=second||strtok((char*)0,":")!=second+2||strtok((char*)0,(char*)0)!=(char*)0){strtok_native_die(91);}
 return 0;
}

/* Actual strcpy-after-strlen append, all alignments and original canaries. */
extern char *strcat(char *,const char *);
static unsigned char strcat_native_dst[8192],strcat_native_src[4096],strcat_native_oldsrc[4096],strcat_native_expected[8192];
__attribute__((noreturn)) static void strcat_native_die(U c){__asm__ volatile("int $0x80"::"a"(1),"b"(c):"memory");__builtin_unreachable();}
static void strcat_native_one(U d,U n,U a,U b,U seed){
 unsigned char *p=strcat_native_dst+32+a,*q=strcat_native_src+32+b;
 for(U i=0;i<8192;i++){strcat_native_dst[i]=strcat_native_expected[i]=0xa5;}
 for(U i=0;i<4096;i++){strcat_native_src[i]=0x5a;}
 for(U i=0;i<d;i++){p[i]=(unsigned char)(1+((i*71+seed*13)%255));}
 p[d]=0;
 for(U i=0;i<n;i++){q[i]=(unsigned char)(1+((i*17+seed)%255));}q[n]=0;
 for(U i=0;i<8192;i++){strcat_native_expected[i]=strcat_native_dst[i];}
 for(U i=0;i<4096;i++){strcat_native_oldsrc[i]=strcat_native_src[i];}
 for(U i=0;i<=n;i++){strcat_native_expected[32+a+d+i]=q[i];}
 if(strcat((char*)p,(char*)q)!=(char*)p){strcat_native_die(101);}
 for(U i=0;i<8192;i++){if(strcat_native_dst[i]!=strcat_native_expected[i]){strcat_native_die(102);}}
 for(U i=0;i<4096;i++){if(strcat_native_src[i]!=strcat_native_oldsrc[i]){strcat_native_die(103);}}
}
static int strcat_native_cases(void){
 const U sizes[]={0,1,2,3,7,15,31,63,127,255,511,1023,2047};
 for(U a=0;a<16;a++){for(U b=0;b<16;b++){for(U i=0;i<13;i++){for(U j=0;j<13;j++){strcat_native_one(sizes[i],sizes[j],a,b,i+j);}}}}
 for(U d=0;d<=64;d++){for(U n=0;n<=64;n++){strcat_native_one(d,n,d%16,n%16,d+n);}}
 for(U c=1;c<256;c++){
  for(U i=0;i<257;i++){strcat_native_dst[32+i]=(unsigned char)c;strcat_native_src[32+i]=(unsigned char)(256-c);}
  strcat_native_dst[32+257]=0;strcat_native_src[32+257]=0;
  if(strcat((char*)strcat_native_dst+32,(char*)strcat_native_src+32)!=(char*)strcat_native_dst+32){strcat_native_die(104);}
  for(U i=0;i<257;i++){if(strcat_native_dst[32+i]!=(unsigned char)c||strcat_native_dst[32+257+i]!=(unsigned char)(256-c)){strcat_native_die(105);}}
  if(strcat_native_dst[32+514]){strcat_native_die(106);}
 }
 return 0;
}

/* Path components: independent forward separator selection and exact writes. */
extern char *basename(char *),*dirname(char *);
static unsigned char pathname_native_input[2048],pathname_native_original[2048],pathname_native_expected[2048];
__attribute__((noreturn)) static void pathname_native_die(U c){__asm__ volatile("int $0x80"::"a"(1),"b"(c):"memory");__builtin_unreachable();}
static U pathname_native_equal(const char *a,const char *b){while(*a&&*a==*b){a++;b++;}return *a==*b;}
static void pathname_native_one(U n,U a,U pattern){
 unsigned char *p=pathname_native_input+32+a;
 for(U i=0;i<2048;i++){pathname_native_input[i]=0xa5;}
 for(U i=0;i<n;i++){
  U slash=pattern<8?((pattern>>(i%3))&1):((i*71+pattern)%7==0);
  p[i]=slash?'/':(unsigned char)(1+((i*17+pattern)%255));
  if(!slash&&p[i]=='/'){p[i]=0x80;}
 }p[n]=0;
 for(U i=0;i<2048;i++){pathname_native_original[i]=pathname_native_expected[i]=pathname_native_input[i];}
 U end=n;while(end>1&&p[end-1]=='/'){end--;pathname_native_expected[32+a+end]=0;}
 U begin=0;for(U i=0;i<end;i++){if(p[i]=='/'&&i+1<end){begin=i+1;}}
 char *b=basename((char*)p);
 if(n){if(b!=(char*)p+begin){pathname_native_die(111);}}else if(!pathname_native_equal(b,".")){pathname_native_die(112);}
 for(U i=0;i<2048;i++){if(pathname_native_input[i]!=pathname_native_expected[i]){pathname_native_die(113);}}
 for(U i=0;i<2048;i++){pathname_native_input[i]=pathname_native_expected[i]=pathname_native_original[i];}
 end=n;while(end&&p[end-1]=='/'){end--;}
 U separator=0;for(U i=0;i<end;i++){if(p[i]=='/'){separator=i+1;}}
 if(!n){if(!pathname_native_equal(dirname((char*)p),".")){pathname_native_die(114);}}
 else if(!end){if(!pathname_native_equal(dirname((char*)p),"/")){pathname_native_die(115);}}
 else if(!separator){if(!pathname_native_equal(dirname((char*)p),".")){pathname_native_die(116);}}
 else{
  U cut=separator-1;while(cut&&p[cut-1]=='/'){cut--;}
  if(!cut){if(!pathname_native_equal(dirname((char*)p),"/")){pathname_native_die(117);}}
  else{pathname_native_expected[32+a+cut]=0;if(dirname((char*)p)!=(char*)p){pathname_native_die(118);}}
 }
 for(U i=0;i<2048;i++){if(pathname_native_input[i]!=pathname_native_expected[i]){pathname_native_die(119);}}
}
static int pathname_native_cases(void){
 if(!pathname_native_equal(basename((char*)0),".")||!pathname_native_equal(dirname((char*)0),".")){pathname_native_die(120);}
 for(U a=0;a<16;a++){for(U n=0;n<=128;n++){for(U p=0;p<24;p++){pathname_native_one(n,a,p);}}}
 for(U a=0;a<16;a++){for(U p=0;p<24;p++){pathname_native_one(1023,a,p);}}
 return 0;
}

/* Encoded-domain skip, truncation, compression and the signed-span boundary. */
extern int dn_skipname(const unsigned char *,const unsigned char *);
static unsigned char dns_test_buf[8192],dns_test_original[8192];
__attribute__((noreturn)) static void dns_test_die(U c){__asm__ volatile("int $0x80"::"a"(1),"b"(c):"memory");__builtin_unreachable();}
static int dns_test_expected(const unsigned char *p,U n){
 U k=0;
 while(k<n){U c=p[k];if(!c){return (int)(k+1);}if(c>=192){return k+1<n?(int)(k+2):-1;}if(c>=n-k){return -1;}k+=1+c;}
 return -1;
}
static void dns_test_one(U n,U a,U seed){
 for(U i=0;i<8192;i++){dns_test_buf[i]=(unsigned char)(i*71+seed*13+(i>>2));dns_test_original[i]=dns_test_buf[i];}
 unsigned char *p=dns_test_buf+32+a;
 if(dn_skipname(p,p+n)!=dns_test_expected(p,n)){dns_test_die(121);}
 for(U i=0;i<8192;i++){if(dns_test_buf[i]!=dns_test_original[i]){dns_test_die(122);}}
}
static void dn_skipname_test_run(void){
 if(dn_skipname((const unsigned char*)0,(const unsigned char*)0)!=-1){dns_test_die(123);}
 for(U a=0;a<16;a++){for(U n=0;n<=511;n++){for(U s=0;s<16;s++){dns_test_one(n,a,s);}}}
 for(U a=0;a<16;a++){for(U n=0;n<=4095;n+=31){dns_test_one(n,a,n);}}
 unsigned char *p=dns_test_buf+32;
 for(U c=0;c<256;c++){
  for(U i=0;i<8192;i++){dns_test_buf[i]=0;}p[0]=(unsigned char)c;
  for(U n=0;n<=513;n++){if(dn_skipname(p,p+n)!=dns_test_expected(p,n)){dns_test_die(124);}}
 }
 U address=(U)p;
 if(address>=0x70000000u){dns_test_die(125);}
 p[0]=1;p[1]=0xff;p[2]=0;
 if(dn_skipname(p,(const unsigned char*)(address+0x7fffffffu))!=3){dns_test_die(126);}
 if(dn_skipname(p,(const unsigned char*)(address+0x80000000u))!=-1){dns_test_die(127);}
 p[0]=0;if(dn_skipname(p,(const unsigned char*)(address+0x80000000u))!=1){dns_test_die(128);}
 p[0]=192;if(dn_skipname(p,(const unsigned char*)(address+0x80000000u))!=2){dns_test_die(129);}
 return;
}

__asm__(
".text\n"
".globl jump_roundtrip\n"
".type jump_roundtrip,@function\n"
"jump_roundtrip:\n"
" pushl %ebp\n"
" pushl %edi\n"
" pushl %esi\n"
" pushl %ebx\n"
" subl $12,%esp\n"
" movl 32(%esp),%edx\n"
" movl %edx,0(%esp)\n"
" movl 36(%esp),%eax\n"
" movl %eax,4(%esp)\n"
" movl $0x13579bdf,%ebx\n"
" movl $0x2468ace0,%esi\n"
" movl $0x89abcdef,%edi\n"
" movl $0xfedcba98,%ebp\n"
" std\n"
" pushl %edx\n"
" call setjmp\n"
".Lreturned:\n"
" addl $4,%esp\n"
" testl %eax,%eax\n"
" jnz .Lresumed\n"
" leal -4(%esp),%eax\n"
" movl %eax,jump_expected_sp\n"
" movl $.Lreturned,jump_expected_ip\n"
" pushl 4(%esp)\n"
" pushl 4(%esp)\n"
" movl $0xeeeeeeee,%ebx\n"
" movl $0xdddddddd,%esi\n"
" movl $0xcccccccc,%edi\n"
" movl $0xbbbbbbbb,%ebp\n"
" call longjmp\n"
" ud2\n"
".Lresumed:\n"
" movl 4(%esp),%edx\n"
" testl %edx,%edx\n"
" jnz .Lvalue\n"
" incl %edx\n"
".Lvalue:\n"
" cmpl %edx,%eax\n"
" jne .Lbad_value\n"
" cmpl $0x13579bdf,%ebx\n"
" jne .Lbad_regs\n"
" cmpl $0x2468ace0,%esi\n"
" jne .Lbad_regs\n"
" cmpl $0x89abcdef,%edi\n"
" jne .Lbad_regs\n"
" cmpl $0xfedcba98,%ebp\n"
" jne .Lbad_regs\n"
" pushfl\n"
" popl %edx\n"
" andl $0x400,%edx\n"
" cmpl $0x400,%edx\n"
" jne .Lbad_df\n"
" xorl %eax,%eax\n"
" jmp .Ldone\n"
".Lbad_value:\n"
" movl $131,%eax\n"
" jmp .Ldone\n"
".Lbad_regs:\n"
" movl $132,%eax\n"
" jmp .Ldone\n"
".Lbad_df:\n"
" movl $133,%eax\n"
".Ldone:\n"
" cld\n"
" addl $12,%esp\n"
" popl %ebx\n"
" popl %esi\n"
" popl %edi\n"
" popl %ebp\n"
" ret\n"
".size jump_roundtrip,.-jump_roundtrip\n"
".section .note.GNU-stack,\"\",@progbits\n"
".text\n"
);
/* Actual setjmp/longjmp round trips with register, SP/IP and buffer checks. */
U jump_expected_sp,jump_expected_ip;
extern int jump_roundtrip(unsigned char *,U);
static unsigned char jump_native_arena[128];
__attribute__((noreturn)) static void jump_native_done(U rc){__asm__ volatile("int $0x80"::"a"(1),"b"(rc):"memory");__builtin_unreachable();}
static U jump_native_read_word(const unsigned char *p){return (U)p[0]|((U)p[1]<<8)|((U)p[2]<<16)|((U)p[3]<<24);}
static void jump_native_one(U align,U value){
 for(U i=0;i<128;i++){jump_native_arena[i]=0xa5;}
 unsigned char *p=jump_native_arena+32+align;
 U rc=(U)jump_roundtrip(p,value);if(rc){jump_native_done(rc);}
 const U expected[]={0x13579bdf,0x2468ace0,0x89abcdef,0xfedcba98,jump_expected_sp,jump_expected_ip};
 for(U i=0;i<6;i++){if(jump_native_read_word(p+4*i)!=expected[i]){jump_native_done(134);}}
 for(U i=0;i<128;i++){if((i<32+align||i>=56+align)&&jump_native_arena[i]!=0xa5){jump_native_done(135);}}
}
static void nonlocal_test_run(void){
 const U values[]={0,1,2,127,128,255,256,257,511,512,65535,65536,0x7fffffff,0x80000000,0xffffff00,0xffffffff};
 for(U a=0;a<16;a++){for(U i=0;i<16;i++){jump_native_one(a,values[i]);}for(U v=0;v<65536;v++){jump_native_one(a,v);}U seed=0x81234761;for(U i=0;i<4096;i++){seed=seed*1664525u+1013904223u;jump_native_one(a,seed);}}
 return;
}

/* Actual comparator callbacks, first/any match, insertion and exact canaries. */
typedef int (*array_search_Comparator)(const void *,const void *);
extern void *bsearch(const void *,const void *,U,U,array_search_Comparator);
extern void *lfind(const void *,const void *,U *,U,array_search_Comparator);
extern void *lsearch(const void *,void *,U *,U,array_search_Comparator);
static B array_search_array[9216],array_search_expected[9216],array_search_key[128],array_search_key0[128];
static const B *array_search_active_key,*array_search_active_base;
static U array_search_active_n,array_search_active_width,array_search_calls,array_search_linear,array_search_bad,array_search_sign_mode;
__attribute__((noreturn)) static void array_search_done(U rc){__asm__ volatile("int $0x80"::"a"(1),"b"(rc):"memory");__builtin_unreachable();}
static void array_search_setup(const B *k,const B *p,U n,U w,U scan,U mode){array_search_active_key=k;array_search_active_base=p;array_search_active_n=n;array_search_active_width=w;array_search_calls=0;array_search_linear=scan;array_search_bad=0;array_search_sign_mode=mode;}
static int array_search_compare(const void *a,const void *b){
 U delta=(U)b-(U)array_search_active_base;
 if(a!=array_search_active_key||!array_search_active_width||delta%array_search_active_width||delta/array_search_active_width>=array_search_active_n){array_search_bad=1;return 0;}
 if(array_search_linear&&delta/array_search_active_width!=array_search_calls){array_search_bad=2;}array_search_calls++;
 B x=*(const B*)a,y=*(const B*)b;
 if(x==y){return 0;}
 if(x<y){return array_search_sign_mode?(int)0x80000000u:-53;}
 return array_search_sign_mode?0x7fffffff:256;
}
static int array_search_all_equal(const void *a,const void *b){if(a!=array_search_active_key||b!=array_search_active_base){array_search_bad=3;}array_search_calls++;return 0;}
static int array_search_none_equal(const void *a,const void *b){if(a!=array_search_active_key||b!=array_search_active_base){array_search_bad=4;}array_search_calls++;return 256;}
static void array_search_check_bytes(void){
 for(U i=0;i<9216;i++){if(array_search_array[i]!=array_search_expected[i]){array_search_done(201);}}
 for(U i=0;i<128;i++){if(array_search_key[i]!=array_search_key0[i]){array_search_done(202);}}
 if(array_search_bad){array_search_done(203);}
}
static void array_search_one(U n,U w,U align,U wanted,U mode){
 B *p=array_search_array+32+align,*k=array_search_key+32+(align^7);U cell[3]={0x13579bdf,n,0x2468ace0};
 for(U i=0;i<9216;i++){array_search_array[i]=0xa5;}
 for(U i=0;i<128;i++){array_search_key[i]=0x5a;}
 for(U i=0;i<n;i++){for(U j=0;j<w;j++){p[i*w+j]=(B)(i*11+j*71+mode);}p[i*w]=(B)((i/3)*37+17);}
 for(U j=0;j<w;j++){k[j]=(B)(wanted+j*53);}k[0]=(B)wanted;
 for(U i=0;i<9216;i++){array_search_expected[i]=array_search_array[i];}
 for(U i=0;i<128;i++){array_search_key0[i]=array_search_key[i];}
 U first=n;for(U i=0;i<n;i++){if(p[i*w]==k[0]){first=i;break;}}
 array_search_setup(k,p,n,w,1,mode);
 if(lfind(k,p,cell+1,w,array_search_compare)!=(first<n?(void*)(p+first*w):(void*)0)){array_search_done(204);}
 if(array_search_calls!=(first<n?first+1:n)||cell[1]!=n||cell[0]!=0x13579bdf||cell[2]!=0x2468ace0){array_search_done(205);}array_search_check_bytes();
 array_search_setup(k,p,n,w,1,mode);
 if(lsearch(k,p,cell+1,w,array_search_compare)!=(void*)(p+first*w)){array_search_done(206);}
 if(first==n){for(U j=0;j<w;j++){array_search_expected[32+align+n*w+j]=k[j];}}
 if(array_search_calls!=(first<n?first+1:n)||cell[1]!=(first<n?n:n+1)||cell[0]!=0x13579bdf||cell[2]!=0x2468ace0){array_search_done(207);}array_search_check_bytes();
 /* A separate ascending array_search_array, with duplicates allowed and arbitrary payload. */
 for(U i=0;i<9216;i++){array_search_array[i]=0xa5;}
 for(U i=0;i<n;i++){for(U j=0;j<w;j++){p[i*w+j]=(B)(i*13+j*67+mode);}p[i*w]=(B)(((i/3)*256)/((n+2)/3+1));}
 for(U i=0;i<9216;i++){array_search_expected[i]=array_search_array[i];}
 array_search_setup(k,p,n,w,0,mode);B *found=bsearch(k,p,n,w,array_search_compare);
 U any=0;for(U i=0;i<n;i++){if(p[i*w]==k[0]){any=1;}}
 if(!any){if(found){array_search_done(208);}}
 else if(!found||(U)found<(U)p||((U)found-(U)p)%w||((U)found-(U)p)/w>=n||*found!=*k){array_search_done(209);}
 U budget=0,remaining=n;while(remaining){budget++;remaining/=2;}
 if(array_search_calls>budget){array_search_done(210);}array_search_check_bytes();
}
static int array_search_test_run(void){
 U zero=0;
 if(bsearch((void*)0,(void*)0,0,0xffffffffu,(array_search_Comparator)0)!=(void*)0){array_search_done(211);}
 if(lfind((void*)0,(void*)0,&zero,0xffffffffu,(array_search_Comparator)0)!=(void*)0||zero){array_search_done(212);}
 if(lsearch((void*)0,(void*)0,&zero,0,(array_search_Comparator)0)!=(void*)0||zero!=1){array_search_done(213);}
 const U widths[]={1,2,3,4,7,16,31},keys[]={0,1,63,127,128,254,255};
 for(U a=0;a<16;a++){for(U n=0;n<=128;n++){for(U w=0;w<7;w++){for(U k=0;k<7;k++){array_search_one(n,widths[w],a,keys[k],(n+a+k)&1);}}}}
 for(U c=0;c<256;c++){array_search_one(255,3,c&15,c,c&1);}
 B *p=array_search_array+48;
 for(U n=1;n<=128;n++){
  array_search_setup((void*)0,p,n,0,0,0);if(bsearch((void*)0,p,n,0,array_search_all_equal)!=p||array_search_calls!=1||array_search_bad){array_search_done(214);}
  array_search_setup((void*)0,p,n,0,0,0);if(bsearch((void*)0,p,n,0,array_search_none_equal)!=(void*)0||array_search_bad){array_search_done(215);}
  U count=n;array_search_setup((void*)0,p,n,0,0,0);if(lfind((void*)0,p,&count,0,array_search_none_equal)!=(void*)0||count!=n||array_search_calls!=n||array_search_bad){array_search_done(216);}
  array_search_setup((void*)0,p,n,0,0,0);if(lsearch((void*)0,p,&count,0,array_search_none_equal)!=p||count!=n+1||array_search_calls!=n||array_search_bad){array_search_done(217);}
 }
 return 0;
}

/* Exact assigned binary: overlapping moves and forward-safe memcpy overlap. */
extern void *memmove(void *,const void *,U);
extern void *memcpy(void *,const void *,U);
static B memmove_test_actual[8192],memmove_test_original[8192];
__attribute__((noreturn))static void memmove_test_die(U code){__asm__ volatile("int $0x80"::"a"(1),"b"(code):"memory");__builtin_unreachable();}
static void memmove_test_verify(U span,U src,U dst,U n){
 for(U i=0;i<span;i++){
  B expected=(dst<=i && i-dst<n)?memmove_test_original[src+i-dst]:memmove_test_original[i];
  if(memmove_test_actual[i]!=expected){memmove_test_die(181);}
 }
 U flags;__asm__ volatile("pushfl;popl %0":"=r"(flags)::"memory");if(flags&0x400){memmove_test_die(182);}
}
static void memmove_test_one(U n,U align,int delta,U large){
 U span=large?8192:1024,src=span/2-n/2+align,dst=(U)((int)src+delta);
 if(src+n>span||dst+n>span){memmove_test_die(183);}
 for(U i=0;i<span;i++){B c=(B)(i*73+(i>>3)*19+n*11+(U)delta*7);memmove_test_actual[i]=c;memmove_test_original[i]=c;}
 if(memmove(memmove_test_actual+dst,memmove_test_actual+src,n)!=memmove_test_actual+dst){memmove_test_die(184);}memmove_test_verify(span,src,dst,n);
 /* The assembly's forward-copy domain is broader than the C memcpy contract. */
 if(delta<0||(U)delta>=n){
  for(U i=0;i<span;i++){memmove_test_actual[i]=memmove_test_original[i];}
  if(memcpy(memmove_test_actual+dst,memmove_test_actual+src,n)!=memmove_test_actual+dst){memmove_test_die(185);}memmove_test_verify(span,src,dst,n);
 }
}
static void memmove_test_run(void){
 if(memmove((void*)0,(void*)0,0)!=(void*)0){memmove_test_die(186);}
 if(memmove((void*)0,memmove_test_actual,0)!=(void*)0){memmove_test_die(187);}
 if(memmove(memmove_test_actual,(void*)0,0)!=memmove_test_actual){memmove_test_die(188);}
 for(U n=0;n<=129;n++){for(U a=0;a<16;a++){for(int d=-64;d<=64;d++){memmove_test_one(n,a,d,0);}}}
 const U sizes[]={255,256,257,511,512,513,1023,1024,2047};
 const int offsets[]={-257,-64,-17,-16,-15,-4,-3,-2,-1,0,1,2,3,4,15,16,17,64,257};
 for(U i=0;i<9;i++){for(U a=0;a<16;a++){
  for(U j=0;j<19;j++){memmove_test_one(sizes[i],a,offsets[j],1);}
  memmove_test_one(sizes[i],a,(int)sizes[i],1);memmove_test_one(sizes[i],a,-(int)sizes[i],1);
  memmove_test_one(sizes[i],a,(int)sizes[i]+1,1);memmove_test_one(sizes[i],a,-(int)sizes[i]-1,1);
 }}
 return;
}

/* Exact assigned bcopy: bcopy_test_original-source overlap, ABI DF, whole-buffer canaries. */
extern void bcopy(const void *,void *,U);
static B bcopy_test_actual[8192],bcopy_test_original[8192];
__attribute__((noreturn))static void bcopy_test_die(U code){__asm__ volatile("int $0x80"::"a"(1),"b"(code):"memory");__builtin_unreachable();}
static void bcopy_test_verify(U span,U src,U dst,U n){
 for(U i=0;i<span;i++){
  B expected=(dst<=i && i-dst<n)?bcopy_test_original[src+i-dst]:bcopy_test_original[i];
  if(bcopy_test_actual[i]!=expected){bcopy_test_die(181);}
 }
 U flags;__asm__ volatile("pushfl;popl %0":"=r"(flags)::"memory");if(flags&0x400){bcopy_test_die(182);}
}
static void bcopy_test_one(U n,U align,int delta,U large){
 U span=large?8192:1024,src=span/2-n/2+align,dst=(U)((int)src+delta);
 if(src+n>span||dst+n>span){bcopy_test_die(183);}
 for(U i=0;i<span;i++){B c=(B)(i*73+(i>>3)*19+n*11+(U)delta*7);bcopy_test_actual[i]=c;bcopy_test_original[i]=c;}
 bcopy(bcopy_test_actual+src,bcopy_test_actual+dst,n);bcopy_test_verify(span,src,dst,n);

}
static void bcopy_test_run(void){
 bcopy((void*)0,(void*)0,0);
 bcopy(bcopy_test_actual,(void*)0,0);
 bcopy((void*)0,bcopy_test_actual,0);
 for(U n=0;n<=129;n++){for(U a=0;a<16;a++){for(int d=-64;d<=64;d++){bcopy_test_one(n,a,d,0);}}}
 const U sizes[]={255,256,257,511,512,513,1023,1024,2047};
 const int offsets[]={-257,-64,-17,-16,-15,-4,-3,-2,-1,0,1,2,3,4,15,16,17,64,257};
 for(U i=0;i<9;i++){for(U a=0;a<16;a++){
  for(U j=0;j<19;j++){bcopy_test_one(sizes[i],a,offsets[j],1);}
  bcopy_test_one(sizes[i],a,(int)sizes[i],1);bcopy_test_one(sizes[i],a,-(int)sizes[i],1);
  bcopy_test_one(sizes[i],a,(int)sizes[i]+1,1);bcopy_test_one(sizes[i],a,-(int)sizes[i]-1,1);
 }}
 return;
}


/* Actual static-state tokenizer: skipped delimiters, tokens and exact writes. */
extern char *strtok_r(char *,const char *,char **);
static unsigned char strtok_r_native_input[4096],strtok_r_native_original[4096],strtok_r_native_expected[4096],strtok_r_native_delim[1024],strtok_r_native_delim0[1024];
__attribute__((noreturn)) static void strtok_r_native_die(U c){__asm__ volatile("int $0x80"::"a"(1),"b"(c):"memory");__builtin_unreachable();}
static void strtok_r_native_one(U n,U r,U a,U b,U seed){
 unsigned char *p=strtok_r_native_input+32+a,*q=strtok_r_native_delim+32+b;U seen[256];
 for(U c=0;c<256;c++){seen[c]=0;}
 for(U i=0;i<4096;i++){strtok_r_native_input[i]=0xa5;}
 for(U i=0;i<1024;i++){strtok_r_native_delim[i]=0x5a;}
 for(U i=0;i<n;i++){p[i]=(unsigned char)(1+((i*71+seed*13+(i>>2))%255));}p[n]=0;
 for(U i=0;i<r;i++){q[i]=(unsigned char)(1+((i*17+seed)%255));seen[q[i]]=1;}q[r]=0;
 for(U i=0;i<4096;i++){strtok_r_native_original[i]=strtok_r_native_input[i];strtok_r_native_expected[i]=strtok_r_native_input[i];}
 for(U i=0;i<1024;i++){strtok_r_native_delim0[i]=strtok_r_native_delim[i];}
 struct {U before;char *saved;U after;}cell={0x1234abcd,(char*)0x87654321,0xabcdef12};
 U pos=0;
 for(U count=0;count<=n+1;count++){
  while(pos<n&&seen[strtok_r_native_original[32+a+pos]]){pos++;}
  U stop=pos;while(stop<n&&!seen[strtok_r_native_original[32+a+stop]]){stop++;}
  char *token=strtok_r(count?(char*)0:(char*)p,(char*)q,&cell.saved);
  if(cell.saved!=(pos<n&&stop<n?(char*)p+stop+1:(char*)0)||cell.before!=0x1234abcd||cell.after!=0xabcdef12){strtok_r_native_die(92);}
  U flags;__asm__ volatile("pushfl;popl %0":"=r"(flags)::"memory");if(flags&0x400){strtok_r_native_die(93);}
  if(token!=(pos<n?(char*)p+pos:(char*)0)){strtok_r_native_die(81);}
  if(pos<n&&stop<n){strtok_r_native_expected[32+a+stop]=0;}
  for(U i=0;i<4096;i++){if(strtok_r_native_input[i]!=strtok_r_native_expected[i]){strtok_r_native_die(82);}}
  for(U i=0;i<1024;i++){if(strtok_r_native_delim[i]!=strtok_r_native_delim0[i]){strtok_r_native_die(83);}}
  if(pos==n){for(U i=0;i<3;i++){if(strtok_r((char*)0,(char*)0,&cell.saved)!=(char*)0){strtok_r_native_die(84);}}break;}
  pos=stop<n?stop+1:n;
 }
}
static int strtok_r_native_cases(void){
 char *saved=(char*)0;
 if(strtok_r((char*)0,(char*)0,&saved)!=(char*)0||saved!=(char*)0){strtok_r_native_die(85);}
 const U sizes[]={0,1,2,3,7,31,32,127,255,256,511};
 for(U a=0;a<16;a++){for(U b=0;b<16;b++){for(U n=0;n<=64;n++){for(U j=0;j<11;j++){strtok_r_native_one(n,sizes[j],a,b,n+j);}}}}
 for(U a=0;a<16;a++){for(U j=0;j<11;j++){strtok_r_native_one(1023,sizes[j],a,(a+j)%16,j);}}
 for(U c=1;c<256;c++){
  unsigned char *s=strtok_r_native_input+32,*q=strtok_r_native_delim+32;
  for(U i=0;i<128;i++){s[i]=(unsigned char)c;}s[128]=0;q[0]=(unsigned char)c;q[1]=0;
  if(strtok_r((char*)s,(char*)q,&saved)!=(char*)0||saved!=(char*)0||strtok_r((char*)0,(char*)0,&saved)!=(char*)0){strtok_r_native_die(86);}
 }
 char changing[]=",,,a,b:c,,d";
 if(strtok_r(changing,",",&saved)!=changing+3||saved!=changing+5){strtok_r_native_die(87);}
 if(strtok_r((char*)0,":",&saved)!=changing+5||saved!=changing+7){strtok_r_native_die(88);}
 if(strtok_r((char*)0,",",&saved)!=changing+7||saved!=changing+9){strtok_r_native_die(89);}
 if(strtok_r((char*)0,",",&saved)!=changing+10||saved!=(char*)0||strtok_r((char*)0,(char*)0,&saved)!=(char*)0){strtok_r_native_die(90);}
 char first[]="a,b,c",second[]="x:y";char *left=(char*)0,*right=(char*)0;
 if(strtok_r(first,",",&left)!=first||left!=first+2||strtok_r(second,":",&right)!=second||right!=second+2){strtok_r_native_die(91);}
 if(strtok_r((char*)0,",",&left)!=first+2||left!=first+4||strtok_r((char*)0,":",&right)!=second+2||right!=(char*)0){strtok_r_native_die(94);}
 if(strtok_r((char*)0,",",&left)!=first+4||left!=(char*)0||strtok_r((char*)0,(char*)0,&right)!=(char*)0){strtok_r_native_die(95);}
 /* Inactive continuation performs no scanner call and preserves arbitrary DF. */
 U flags;__asm__ volatile("std":::"cc","memory");char *ret=strtok_r((char*)0,(char*)0,&saved);
 __asm__ volatile("pushfl;popl %0;cld":"=r"(flags)::"cc","memory");
 if(ret!=(char*)0||!(flags&0x400)||saved!=(char*)0){strtok_r_native_die(96);}
 return 0;
}

static int run(void) {
    {int r=strtok_r_native_cases();if(r)return r;}
    bcopy_test_run();
    memmove_test_run();
    { int r=array_search_test_run(); if(r) return r; }
    nonlocal_test_run();
    dn_skipname_test_run();
    { int r = pathname_native_cases(); if (r) return r; }
    { int r = strcat_native_cases(); if (r) return r; }
    { int r = strtok_native_cases(); if (r) return r; }
    strspn_test_run();
    strsep_test_run();
    cfset_test_run();
    strpbrk_test_run();
    strlcpy_test_run();
    strcspn_test_run();
    mempcpy_test_run();
    memccpy_test_run();
    memcpy_test_run();
    getenv_test_run();
    int decimal_result = parity_decimal_checks();
    if (decimal_result) return decimal_result;
    int network32_result = parity_network32_checks();
    if (network32_result) return network32_result;
    int bounded_copy_result = parity_bounded_copy_checks();
    if (bounded_copy_result) return bounded_copy_result;
    int copy_result = parity_copy_checks();
    if (copy_result) return copy_result;
    int parity_result = parity_checks();
    if (parity_result) return parity_result;
    int zeroing_result = parity_zero_checks();
    if (zeroing_result) return zeroing_result;
    int strncmp_result = parity_strncmp_checks();
    if (strncmp_result) return strncmp_result;
    const U values[] = {0, 1, 127, 128, 255, 256, 0x12345678u,
                        0x7fffffffu, 0x80000000u, 0xffffffffu};
    for (U i = 0; i < sizeof(values) / sizeof(values[0]); ++i) {
        U x = values[i], magnitude = x < 0x80000000u ? x : 0u - x;
        int alnum = (65 <= x && x <= 90) || (97 <= x && x <= 122) || (48 <= x && x <= 57);
        if (ispunct((int)x) != ((33 <= x && x <= 126) && !alnum)) return 56;
        for (U locale = 0; locale < 10; ++locale)
            if (!locale_classifiers_match(x, (void *)values[locale])) return 55;
        if (htonl(x) != swap32(x) || ntohl(x) != swap32(x)) return 1;
        if ((U)abs((int)x) != magnitude || (U)labs((long)x) != magnitude) return 2;
        if ((U)ffs((int)x) != first32(x) || (U)ffsl((long)x) != first32(x)) return 18;
    }
    for (U x = 0; x < 65536; ++x) {
        U swapped = ((x & 255) << 8) | (x >> 8);
        if (htons((unsigned short)x) != swapped || ntohs((unsigned short)x) != swapped) return 3;
        if ((U)ffs((int)x) != first32(x) || (U)ffsl((long)x) != first32(x)) return 18;
    }
    for (U i = 0; i < 1024; ++i) {
        U x = i < 512 ? i : (0xffffffffu - (i - 512));
        if ((U)toascii((int)x) != (x & 127)) return 4;
        if (isascii((int)x) != (x <= 127)) return 5;
        if (isdigit((int)x) != (48 <= x && x <= 57)) return 6;
        if (islower((int)x) != (97 <= x && x <= 122)) return 7;
        if (isupper((int)x) != (65 <= x && x <= 90)) return 8;
        if (isprint((int)x) != (32 <= x && x <= 126)) return 9;
        if (isgraph((int)x) != (33 <= x && x <= 126)) return 10;
        U upper = 65 <= x && x <= 90, lower = 97 <= x && x <= 122;
        U digit = 48 <= x && x <= 57;
        if (ispunct((int)x) != ((33 <= x && x <= 126) && !(upper || lower || digit))) return 56;
        if ((U)isalpha((int)x) != (upper || lower)) return 26;
        if ((U)isalnum((int)x) != (upper || lower || digit)) return 27;
        if ((U)isblank((int)x) != (x == 9 || x == 32)) return 28;
        if ((U)iscntrl((int)x) != (x <= 31 || x == 127)) return 29;
        if ((U)isspace((int)x) != ((9 <= x && x <= 13) || x == 32)) return 30;
        if ((U)tolower((int)x) != (upper ? x+32 : x)) return 31;
        if ((U)toupper((int)x) != (lower ? x-32 : x)) return 32;
        if ((U)isxdigit((int)x) != (digit || (65 <= x && x <= 70) || (97 <= x && x <= 102))) return 35;
        for (U locale = 0; locale < 10; ++locale)
            if (!locale_classifiers_match(x, (void *)values[locale])) return 55;
    }
    B a[256], b[256];
    for (U alignment = 0; alignment < 4; ++alignment) {
        for (U n = 0; n < 160; ++n) {
            for (U j = 0; j < 256; ++j) a[j] = (B)(1 + j % 255);
            a[alignment + n] = 0;
            if (strlen((const char *)a + alignment) != n) return 11;
            for (U bound = 0; bound <= n+3; ++bound) {
                U expected = n < bound ? n : bound;
                if (strnlen((const char *)a + alignment, bound) != expected) return 49;
            }
        }
    }
    for (U n = 0; n < 128; ++n) {
        for (U j = 0; j < 256; ++j) a[j] = b[j] = (B)(j * 17);
        if (memcmp(a, b, n) != 0) return 12;
        if (bcmp(a, b, n) != 0) return 38;
        for (U first = 0; first < n; ++first) {
            B old = a[first];
            a[first] = 200; b[first] = 3;
            if (memcmp(a, b, n) != 197 || memcmp(b, a, n) != -197) return 13;
            if (bcmp(a, b, n) != 197 || bcmp(b, a, n) != -197) return 39;
            a[first] = b[first] = old;
        }
    }
    for (U left = 0; left < 4; ++left) for (U right = 0; right < 4; ++right) {
        for (U n = 0; n < 128; ++n) {
            for (U j = 0; j < n; ++j) a[left+j] = b[right+j] = (B)(1+j%255);
            a[left+n] = b[right+n] = 0;
            if (strcoll((char *)a+left, (char *)b+right) != 0) return 105;
            if (strcmp((char *)a+left, (char *)b+right) != 0) return 20;
            for (U locale = 0; locale < 10; ++locale)
                if (strcoll_l((char *)a+left, (char *)b+right, (void *)values[locale]) != 0) return 57;
            for (U first = 0; first < n; ++first) {
                B old = a[left+first];
                a[left+first] = 200; b[right+first] = 3;
                if (strcmp((char *)a+left, (char *)b+right) != 197 ||
                    strcmp((char *)b+right, (char *)a+left) != -197) return 21;
                if (strcoll((char *)a+left, (char *)b+right) != 197 ||
                    strcoll((char *)b+right, (char *)a+left) != -197) return 106;
                for (U locale = 0; locale < 10; ++locale)
                    if (strcoll_l((char *)a+left, (char *)b+right, (void *)values[locale]) != 197 ||
                        strcoll_l((char *)b+right, (char *)a+left, (void *)values[locale]) != -197) return 58;
                a[left+first] = b[right+first] = old;
            }
            b[right+n] = 100; b[right+n+1] = 0;
            if (strcmp((char *)a+left, (char *)b+right) != -100) return 22;
            if (strcoll_l((char *)a+left, (char *)b+right, (void *)0xffffffffu) != -100) return 59;
            if (strcoll((char *)a+left, (char *)b+right) != -100) return 107;
        }
    }
    for (U n = 0; n < 128; ++n) {
        for (U j = 0; j < n; ++j) a[j] = (B)(j%17);
        for (U value = 0; value < 256; ++value) {
            B *expected = (B *)0;
            for (U j = n; j > 0; --j) if (a[j-1] == value) { expected = a+j-1; break; }
            if (memrchr(a, (int)value-256, n) != expected) return 23;
        }
    }
    for (U offset = 0; offset < 4; ++offset) for (U n = 0; n < 128; ++n) {
        for (U j = 0; j < 256; ++j) a[j] = (B)(j*73+19);
        for (U value = 0; value < 256; ++value) {
            B *expected = (B *)0;
            for (U j = 0; j < n; ++j)
                if (a[offset+j] == value) { expected = a+offset+j; break; }
            if (memchr(a+offset, (int)value-256, n) != expected) return 46;
        }
        for (U first = 0; first < n; ++first) {
            for (U j = 0; j < 256; ++j) a[j] = 0xa5;
            a[offset+first] = 0x3c;
            a[offset+n-1] = 0x3c;
            if (memchr(a+offset, 0x123c, n) != a+offset+first) return 47;
        }
    }
    if (memchr((void *)0, 42, 0) != (void *)0) return 48;
    if (strnlen((const char *)0, 0) != 0) return 50;
    int wa[52], wb[52];
    const int wide_values[] = {-1, 1, (int)0x80000000u, 0x7fffffff, 42, -42};
    for (U n = 0; n < 48; ++n) {
        for (U j = 0; j < n; ++j) wa[j] = wb[j] = wide_values[j%6];
        wa[n] = wb[n] = 0;
        if (wcscoll(wa, wb) != 0) return 108;
        if (wcscmp(wa, wb) != 0 || wcsncmp(wa, wb, n+1) != 0) return 33;
        for (U locale = 0; locale < 10; ++locale)
            if (wcscoll_l(wa, wb, (void *)values[locale]) != 0) return 60;
        for (U first = 0; first < n; ++first) {
            int old = wa[first];
            for (U aindex = 0; aindex < 6; ++aindex) for (U bindex = 0; bindex < 6; ++bindex) {
                wa[first] = wide_values[aindex]; wb[first] = wide_values[bindex];
                if (wcscoll(wa, wb) != wide_reference(wa, wb, n+1)) return 109;
                if (wcscmp(wa, wb) != wide_reference(wa, wb, n+1)) return 33;
                for (U locale = 0; locale < 10; ++locale)
                    if (wcscoll_l(wa, wb, (void *)values[locale]) != wide_reference(wa, wb, n+1)) return 61;
                for (U count = 0; count <= n+2; ++count)
                    if (wcsncmp(wa, wb, count) != wide_reference(wa, wb, count)) return 34;
            }
            wa[first] = wb[first] = old;
        }
        wb[n] = -42; wb[n+1] = 0;
        if (wcscoll(wa, wb) != 1) return 110;
        if (wcscmp(wa, wb) != 1) return 33;
        if (wcscoll_l(wa, wb, (void *)0xffffffffu) != 1) return 62;
        for (U count = 0; count <= n+2; ++count)
            if (wcsncmp(wa, wb, count) != wide_reference(wa, wb, count)) return 34;
    }
    B transform[20], transform_saved[20];
    const char *transform_names[] = {"toupper", "tolower"};
    for (U offset = 0; offset < 4; ++offset) for (U name = 0; name < 2; ++name) {
        for (U changed = 0; changed < 8; ++changed) for (U value = 0; value < 256; ++value) {
            for (U i = 0; i < 20; ++i) transform[i] = 0xa5;
            for (U i = 0; i < 8; ++i) transform[offset+i] = (B)transform_names[name][i];
            transform[offset+changed] = (B)value;
            transform[offset+8] = 0;
            for (U i = 0; i < 20; ++i) transform_saved[i] = transform[i];
            if ((U)wctrans((char *)transform+offset) != transformation_reference(transform+offset)) return 87;
            for (U locale = 0; locale < 10; ++locale)
                if ((U)wctrans_l((char *)transform+offset, (void *)values[locale]) !=
                    transformation_reference(transform+offset)) return 89;
            for (U i = 0; i < 20; ++i) if (transform[i] != transform_saved[i]) return 88;
        }
    }
    for (U offset = 0; offset < 4; ++offset) for (U name = 0; name < 12; ++name) {
        U length = name == 11 ? 6 : 5;
        for (U changed = 0; changed <= length; ++changed) for (U value = 0; value < 256; ++value) {
            for (U i = 0; i < 20; ++i) transform[i] = 0xa5;
            for (U i = 0; i <= length; ++i) transform[offset+i] = (B)classification_names[name][i];
            transform[offset+changed] = (B)value;
            transform[offset+length+1] = 0;
            for (U i = 0; i < 20; ++i) transform_saved[i] = transform[i];
            if (wctype((char *)transform+offset) != classification_reference(transform+offset)) return 90;
            for (U locale = 0; locale < 10; ++locale)
                if (wctype_l((char *)transform+offset, (void *)values[locale]) !=
                    classification_reference(transform+offset)) return 92;
            for (U i = 0; i < 20; ++i) if (transform[i] != transform_saved[i]) return 91;
        }
    }
    if (strncasecmp((const char *)0, (const char *)0, 0) != 0 ||
        strncasecmp((const char *)0, "X", 0) != 0 || strncasecmp("Y", (const char *)0, 0) != 0) return 98;
    for (U locale = 0; locale < 10; ++locale)
        if (strncasecmp_l((const char *)0, (const char *)0, 0, (void *)values[locale]) != 0 ||
            strncasecmp_l((const char *)0, "X", 0, (void *)values[locale]) != 0 ||
            strncasecmp_l("Y", (const char *)0, 0, (void *)values[locale]) != 0) return 101;
    B append_dst[160], append_src[80], append_expected[160], append_saved[80];
    for (U doff = 0; doff < 4; ++doff) for (U soff = 0; soff < 4; ++soff)
        for (U dn = 0; dn <= 48; ++dn) for (U sn = 0; sn <= 48; ++sn) {
            const U counts[] = {0, 1, sn ? sn-1 : 0, sn, sn+1, 0xffffffffu};
            for (U ci = 0; ci < 6; ++ci) {
                for (U i = 0; i < 160; ++i) append_dst[i] = append_expected[i] = 0xa5;
                for (U i = 0; i < 80; ++i) append_src[i] = append_saved[i] = 0xe5;
                for (U i = 0; i < dn; ++i) append_dst[doff+i] = append_expected[doff+i] = (B)(1+(i*17)%255);
                append_dst[doff+dn] = append_expected[doff+dn] = 0;
                for (U i = 0; i < sn; ++i) append_src[soff+i] = append_saved[soff+i] = (B)(1+(i*73)%255);
                append_src[soff+sn] = append_saved[soff+sn] = 0;
                U copied = sn < counts[ci] ? sn : counts[ci];
                for (U i = 0; i < copied; ++i) append_expected[doff+dn+i] = append_src[soff+i];
                append_expected[doff+dn+copied] = 0;
                if ((B *)strncat((char *)append_dst+doff,
                                ci ? (char *)append_src+soff : (const char *)0, counts[ci]) != append_dst+doff ||
                    memcmp(append_dst, append_expected, 160) || memcmp(append_src, append_saved, 80)) return 111;
            }
        }
    B case_left[96], case_right[96], saved_left[96], saved_right[96];
    for (U aoff = 0; aoff < 4; ++aoff) for (U boff = 0; boff < 4; ++boff) {
        for (U sample = 0; sample < 2; ++sample) {
            U prefix = sample ? 17 : 0;
            for (U i = 0; i < 96; ++i) case_left[i] = case_right[i] = 0xa5;
            for (U i = 0; i < prefix; ++i) {
                case_left[aoff+i] = (B)(65+(i*7)%26);
                case_right[boff+i] = (B)(case_left[aoff+i]+(i%3 ? 32 : 0));
            }
            case_left[aoff+prefix+1] = case_right[boff+prefix+1] = 0;
            for (U a = 0; a < 256; ++a) for (U b = 0; b < 256; ++b) {
                case_left[aoff+prefix] = (B)a;
                case_right[boff+prefix] = (B)b;
                int expected = case_reference(case_left+aoff, case_right+boff);
                if (strcasecmp((char *)case_left+aoff, (char *)case_right+boff) != expected) return 93;
                const U bounds[] = {0, 1, prefix, prefix+1, prefix+2, 0xffffffffu};
                for (U ci = 0; ci < 6; ++ci) {
                    int bounded = bounded_case_reference(case_left+aoff, case_right+boff, bounds[ci]);
                    if (strncasecmp((char *)case_left+aoff, (char *)case_right+boff, bounds[ci]) != bounded) return 99;
                    if (ci == 0 || ci == 3 || ci == 5)
                        for (U locale = 0; locale < 10; ++locale)
                            if (strncasecmp_l((char *)case_left+aoff, (char *)case_right+boff,
                                             bounds[ci], (void *)values[locale]) != bounded) return 102;
                }
                for (U locale = 0; locale < 10; ++locale)
                    if (strcasecmp_l((char *)case_left+aoff, (char *)case_right+boff,
                                     (void *)values[locale]) != expected) return 96;
            }
        }
        for (U n = 0; n <= 64; ++n) {
            for (U i = 0; i < 96; ++i) case_left[i] = case_right[i] = 0xe5;
            for (U i = 0; i < n; ++i) {
                case_left[aoff+i] = (B)(65+(i*11)%26);
                case_right[boff+i] = (B)(case_left[aoff+i]+(i%2 ? 32 : 0));
            }
            case_left[aoff+n] = case_right[boff+n] = 0;
            for (U stop = 0; stop <= n; ++stop) {
                B old = case_right[boff+stop];
                case_right[boff+stop] = 0;
                for (U i = 0; i < 96; ++i) { saved_left[i] = case_left[i]; saved_right[i] = case_right[i]; }
                int expected = case_reference(case_left+aoff, case_right+boff);
                if (strcasecmp((char *)case_left+aoff, (char *)case_right+boff) != expected ||
                    strcasecmp((char *)case_right+boff, (char *)case_left+aoff) != -expected) return 94;
                for (U locale = 0; locale < 10; ++locale)
                    if (strcasecmp_l((char *)case_left+aoff, (char *)case_right+boff,
                                     (void *)values[locale]) != expected) return 97;
                if (strncasecmp((char *)case_left+aoff, (char *)case_right+boff, stop+1) !=
                        bounded_case_reference(case_left+aoff, case_right+boff, stop+1) ||
                    strncasecmp((char *)case_left+aoff, (char *)case_right+boff, 0xffffffffu) != expected) return 100;
                for (U locale = 0; locale < 10; ++locale)
                    if (strncasecmp_l((char *)case_left+aoff, (char *)case_right+boff,
                                     stop+1, (void *)values[locale]) !=
                            bounded_case_reference(case_left+aoff, case_right+boff, stop+1) ||
                        strncasecmp_l((char *)case_left+aoff, (char *)case_right+boff,
                                     0xffffffffu, (void *)values[locale]) != expected) return 103;
                if (memcmp(case_left, saved_left, 96) || memcmp(case_right, saved_right, 96)) return 95;
                case_right[boff+stop] = old;
            }
        }
    }
    B rsearch[144];
    for (U offset = 0; offset < 4; ++offset) for (U n = 0; n <= 128; ++n) {
        for (U j = 0; j < 144; ++j) rsearch[j] = (B)(1+(j*73)%255);
        rsearch[offset+n] = 0;
        for (U v = 0; v < 512; ++v) {
            int needle = (int)v-256;
            if ((B *)strrchr((char *)rsearch+offset, needle) !=
                last_byte_reference(rsearch+offset, needle)) return 72;
            if ((B *)rindex((char *)rsearch+offset, needle) !=
                last_byte_reference(rsearch+offset, needle)) return 104;
            if ((B *)strchrnul((char *)rsearch+offset, needle) !=
                first_byte_or_nul_reference(rsearch+offset, needle)) return 77;
            if ((B *)strchr((char *)rsearch+offset, needle) !=
                first_byte_reference(rsearch+offset, needle)) return 82;
            if ((B *)index((char *)rsearch+offset, needle) !=
                first_byte_reference(rsearch+offset, needle)) return 104;
        }
        for (U v = 0; v < 10; ++v) {
            if ((B *)strrchr((char *)rsearch+offset, (int)values[v]) !=
                last_byte_reference(rsearch+offset, (int)values[v])) return 73;
            if ((B *)rindex((char *)rsearch+offset, (int)values[v]) !=
                last_byte_reference(rsearch+offset, (int)values[v])) return 104;
            if ((B *)strchrnul((char *)rsearch+offset, (int)values[v]) !=
                first_byte_or_nul_reference(rsearch+offset, (int)values[v])) return 78;
            if ((B *)strchr((char *)rsearch+offset, (int)values[v]) !=
                first_byte_reference(rsearch+offset, (int)values[v])) return 83;
            if ((B *)index((char *)rsearch+offset, (int)values[v]) !=
                first_byte_reference(rsearch+offset, (int)values[v])) return 104;
        }
        for (U last = 0; last < n; ++last) {
            for (U j = 0; j < 144; ++j) rsearch[j] = 0xa5;
            rsearch[offset] = rsearch[offset+last] = 0xff;
            rsearch[offset+n] = 0;
            rsearch[offset+n+1] = 0xff;
            if ((B *)strrchr((char *)rsearch+offset, -1) != rsearch+offset+last ||
                (B *)strrchr((char *)rsearch+offset, 0x1234ff) != rsearch+offset+last) return 74;
            if ((B *)rindex((char *)rsearch+offset, -1) != rsearch+offset+last ||
                (B *)rindex((char *)rsearch+offset, 0x1234ff) != rsearch+offset+last) return 104;
            if ((B *)strrchr((char *)rsearch+offset, 256) != rsearch+offset+n) return 75;
            if ((B *)rindex((char *)rsearch+offset, 256) != rsearch+offset+n) return 104;
            rsearch[offset+n+1] = 2;
            if (strrchr((char *)rsearch+offset, 2) != (char *)0) return 76;
            if (rindex((char *)rsearch+offset, 2) != (char *)0) return 104;
        }
    }
    for (U offset = 0; offset < 4; ++offset) for (U n = 1; n <= 128; ++n) {
        for (U first = 0; first < n; ++first) {
            for (U j = 0; j < 144; ++j) rsearch[j] = 0x80;
            rsearch[offset+first] = rsearch[offset+n-1] = 0xff;
            rsearch[offset+n] = 0;
            rsearch[offset+n+1] = 2;
            if ((B *)strchrnul((char *)rsearch+offset, -1) != rsearch+offset+first) return 79;
            if ((B *)strchrnul((char *)rsearch+offset, 256) != rsearch+offset+n) return 80;
            if ((B *)strchrnul((char *)rsearch+offset, 2) != rsearch+offset+n) return 81;
            if ((B *)strchr((char *)rsearch+offset, -1) != rsearch+offset+first ||
                (B *)strchr((char *)rsearch+offset, 0x1234ff) != rsearch+offset+first) return 84;
            if ((B *)index((char *)rsearch+offset, -1) != rsearch+offset+first ||
                (B *)index((char *)rsearch+offset, 0x1234ff) != rsearch+offset+first) return 104;
            if ((B *)strchr((char *)rsearch+offset, 256) != rsearch+offset+n) return 85;
            if ((B *)index((char *)rsearch+offset, 256) != rsearch+offset+n) return 104;
            if (strchr((char *)rsearch+offset, 2) != (char *)0) return 86;
            if (index((char *)rsearch+offset, 2) != (char *)0) return 104;
        }
    }
    int search[80];
    const int search_values[] = {1, -1, (int)0x80000000u, 0x7fffffff, 0x100,
                                 0x10000, -42, 42, 0xff00};
    for (U offset = 0; offset < 4; ++offset) for (U n = 0; n <= 64; ++n) {
        for (U j = 0; j < 80; ++j) search[j] = search_values[(j*5)%9];
        search[offset+n] = 0;
        for (U v = 0; v < 10; ++v) {
            int needle = (int)values[v];
            int *expected = (int *)0;
            for (U j = 0; ; ++j) {
                int word = search[offset+j];
                if (word == needle) { expected = search+offset+j; break; }
                if (!word) break;
            }
            if (wcschr(search+offset, needle) != expected) return 63;
            int *last = (int *)0;
            for (U j = 0; ; ++j) {
                int word = search[offset+j];
                if (word == needle) last = search+offset+j;
                if (!word) break;
            }
            if (wcsrchr(search+offset, needle) != last) return 67;
        }
        for (U first = 0; first < n; ++first) {
            for (U j = 0; j < 80; ++j) search[j] = 0x100;
            search[offset+n] = 0;
            search[offset+first] = search[offset+n-1] = 0x12345678;
            if (wcschr(search+offset, 0x12345678) != search+offset+first) return 64;
            if (wcschr(search+offset, 0) != search+offset+n) return 65;
            search[offset+n+1] = -42;
            if (wcschr(search+offset, -42) != (int *)0) return 66;
            if (wcsrchr(search+offset, 0x12345678) != search+offset+n-1) return 68;
            if (wcsrchr(search+offset, 0) != search+offset+n) return 69;
            if (wcsrchr(search+offset, -42) != (int *)0) return 70;
        }
    }
    for (U offset = 0; offset < 4; ++offset) for (U n = 1; n <= 64; ++n) {
        for (U last = 0; last < n; ++last) {
            for (U j = 0; j < 80; ++j) search[j] = 0x100;
            search[offset] = search[offset+last] = (int)0x80000000u;
            search[offset+n] = 0;
            search[offset+n+1] = (int)0x80000000u;
            if (wcsrchr(search+offset, (int)0x80000000u) != search+offset+last) return 71;
        }
    }
    int filled[136];
    for (U offset = 0; offset < 4; ++offset) for (U n = 0; n <= 128; ++n) {
        for (U value = 0; value < 10; ++value) {
            for (U j = 0; j < 136; ++j) filled[j] = 0x13579bdf;
            if (wmemset(filled+offset, (int)values[value], n) != filled+offset) return 24;
            for (U j = 0; j < 136; ++j) {
                U expected = offset <= j && j < offset+n ? values[value] : 0x13579bdf;
                if ((U)filled[j] != expected) return 25;
            }
        }
    }
    for (U offset = 0; offset < 4; ++offset) for (U n = 0; n <= 128; ++n) {
        for (U j = 0; j < 136; ++j) filled[j] = (int)(0x80000000u+j*257u);
        filled[offset+n] = 0;
        if (wcslen(filled+offset) != n) return 40;
        for (U bound = 0; bound <= n+3; ++bound) {
            U expected = n < bound ? n : bound;
            if (wcsnlen(filled+offset, bound) != expected) return 51;
        }
    }
    if (wcsnlen((const int *)0, 0) != 0) return 52;
    int wide[] = {0, -1, 0x7fffffff, (int)0x80000000u, 42, -1};
    for (U n = 0; n <= 6; ++n) {
        for (U which = 0; which < 6; ++which) {
            int *expected = (int *)0;
            for (U j = 0; j < n; ++j) {
                if (wide[j] == wide[which]) { expected = wide + j; break; }
            }
            if (wmemchr(wide, wide[which], n) != expected) return 14;
        }
        if (wmemchr(wide, 12345, n) != (int *)0) return 15;
        if (wmemcmp(wide, wide, n) != 0) return 16;
    }
    for (U i = 0; i < 6; ++i) for (U j = 0; j < 6; ++j) {
        int expected = wide[i] < wide[j] ? -1 : wide[i] > wide[j] ? 1 : 0;
        if (wmemcmp(wide + i, wide + j, 1) != expected) return 17;
    }
    for (U lo = 0; lo < 10; ++lo) for (U hi = 0; hi < 10; ++hi) {
        U low = values[lo], high = values[hi];
        unsigned long long bits = ((unsigned long long)high << 32) | low;
        U expected = low ? first32(low) : high ? 32 + first32(high) : 0;
        if ((U)ffsll((long long)bits) != expected) return 19;
        unsigned long long magnitude = bits < (1ull<<63) ? bits : 0ull-bits;
        if ((unsigned long long)llabs((long long)bits) != magnitude) return 36;
        if ((unsigned long long)imaxabs((long long)bits) != magnitude) return 37;
    }
    for (U c = 0; c <= 0x110000u; ++c) {
        int digit = 48 <= c && c <= 57;
        int hex = digit || (65 <= c && c <= 70) || (97 <= c && c <= 102);
        int control = c <= 31 || (127 <= c && c <= 159) ||
            (8232 <= c && c <= 8233) || (65529 <= c && c <= 65531);
        if (iswdigit(c) != digit) return 41;
        if (iswxdigit(c) != hex) return 42;
        if (iswcntrl(c) != control || iswcntrl_l(c, (void *)0xffffffffu) != control) return 43;
        if (iswblank(c) != (c == 9 || c == 32)) return 45;
        if (iswdigit_l(c, (void *)0xffffffffu) != digit ||
            iswxdigit_l(c, (void *)0xffffffffu) != hex ||
            iswblank_l(c, (void *)0xffffffffu) != (c == 9 || c == 32)) return 53;
    }
    for (U i = 0; i < 10; ++i) {
        U c = values[i];
        int digit = 48 <= c && c <= 57;
        int hex = digit || (65 <= c && c <= 70) || (97 <= c && c <= 102);
        int control = c <= 31 || (127 <= c && c <= 159) ||
            (8232 <= c && c <= 8233) || (65529 <= c && c <= 65531);
        if (iswdigit(c) != digit || iswxdigit(c) != hex || iswcntrl(c) != control ||
            iswblank(c) != (c == 9 || c == 32)) return 44;
        for (U locale = 0; locale < 10; ++locale) {
            if (iswcntrl_l(c, (void *)values[locale]) != control ||
                iswdigit_l(c, (void *)values[locale]) != digit ||
                iswxdigit_l(c, (void *)values[locale]) != hex ||
                iswblank_l(c, (void *)values[locale]) != (c == 9 || c == 32)) return 54;
        }
    }
    return 0;
}

static void say(const char *message, U length) {
    int result;
    __asm__ volatile("int $0x80" : "=a"(result) : "0"(4), "b"(1), "c"(message), "d"(length) : "memory");
}

__attribute__((noreturn, force_align_arg_pointer)) void _start(void) {
    int result = run();
    static const char pass[] = "CoqEtTu: native Alpine i386 checks passed\n";
    static const char fail[] = "CoqEtTu: native Alpine i386 check failed (see exit code)\n";
    if (result) say(fail, sizeof(fail) - 1); else say(pass, sizeof(pass) - 1);
    __asm__ volatile("int $0x80" : : "a"(1), "b"(result) : "memory");
    __builtin_unreachable();
}
