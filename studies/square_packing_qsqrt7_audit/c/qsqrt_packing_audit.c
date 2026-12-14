/*
 * Independent ISO C11 zero-float exact verifier for quadratic-field unit-square
 * packings, strict-stabbing D4 racks, D4 orbit decompositions, and Krzyz
 * Laguerre extremals.
 *
 * Zero floating-point arithmetic, zero <math.h> / -lm linkage, zero dynamic
 * heap allocations. Uses native __int128 for exact Q(sqrt(d)) arithmetic and
 * fixed 512-bit signed integers for continuous-angle rational slab sweeping.
 *
 * Build:
 *   gcc -std=c11 -O2 -Wall -Wextra -Werror -o qsqrt_packing_audit qsqrt_packing_audit.c
 *   gcc -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
 *       -Wall -Wextra -Werror -o qsqrt_packing_audit_san qsqrt_packing_audit.c
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

__extension__ typedef __int128 i128;
__extension__ typedef unsigned __int128 u128;

static void die(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(2);
}

/* =========================================================================
 * 1. Checked __int128 Exact Rational & Quadratic Field Q(sqrt(d)) Engine
 * ========================================================================= */

static u128 i128_abs_u(i128 x) {
    if (x < 0) {
        return (u128)(-(x + 1)) + 1;
    }
    return (u128)x;
}

static i128 i128_add(i128 a, i128 b) {
    i128 out;
    if (__builtin_add_overflow(a, b, &out)) {
        die("i128 addition overflow");
    }
    return out;
}

static i128 i128_sub(i128 a, i128 b) {
    i128 out;
    if (__builtin_sub_overflow(a, b, &out)) {
        die("i128 subtraction overflow");
    }
    return out;
}

static i128 i128_mul(i128 a, i128 b) {
    i128 out;
    if (__builtin_mul_overflow(a, b, &out)) {
        die("i128 multiplication overflow");
    }
    return out;
}

static u128 u128_gcd(u128 a, u128 b) {
    while (b != 0) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static void print_u128(u128 v) {
    if (v == 0) {
        putchar('0');
        return;
    }
    char buf[48];
    int n = 0;
    while (v > 0) {
        buf[n++] = (char)('0' + (int)(v % 10));
        v /= 10;
    }
    while (n > 0) {
        putchar(buf[--n]);
    }
}

static void print_i128(i128 v) {
    if (v < 0) {
        putchar('-');
        print_u128(i128_abs_u(v));
    } else {
        print_u128((u128)v);
    }
}

typedef struct {
    i128 num;
    i128 den; /* strictly positive, gcd(|num|, den) == 1 */
} frac_t;

static frac_t f_make(i128 num, i128 den) {
    if (den == 0) {
        die("zero denominator in frac_t");
    }
    if (den < 0) {
        num = i128_sub(0, num);
        den = i128_sub(0, den);
    }
    if (num == 0) {
        frac_t z = {0, 1};
        return z;
    }
    u128 g = u128_gcd(i128_abs_u(num), (u128)den);
    frac_t r = {num / (i128)g, den / (i128)g};
    return r;
}

static frac_t f_int(i128 v) {
    frac_t r = {v, 1};
    return r;
}

static frac_t f_neg(frac_t a) {
    frac_t r = {i128_sub(0, a.num), a.den};
    return r;
}

static frac_t f_add(frac_t a, frac_t b) {
    u128 g = u128_gcd((u128)a.den, (u128)b.den);
    i128 ad = a.den / (i128)g;
    i128 bd = b.den / (i128)g;
    i128 num = i128_add(i128_mul(a.num, bd), i128_mul(b.num, ad));
    i128 den = i128_mul(ad, b.den);
    return f_make(num, den);
}

static frac_t f_sub(frac_t a, frac_t b) {
    return f_add(a, f_neg(b));
}

static frac_t f_mul(frac_t a, frac_t b) {
    if (a.num == 0 || b.num == 0) {
        return f_int(0);
    }
    u128 g1 = u128_gcd(i128_abs_u(a.num), (u128)b.den);
    u128 g2 = u128_gcd(i128_abs_u(b.num), (u128)a.den);
    i128 num = i128_mul(a.num / (i128)g1, b.num / (i128)g2);
    i128 den = i128_mul(a.den / (i128)g2, b.den / (i128)g1);
    return f_make(num, den);
}

static frac_t f_div(frac_t a, frac_t b) {
    if (b.num == 0) {
        die("division by zero in frac_t");
    }
    frac_t inv = {b.den, b.num};
    if (inv.den < 0) {
        inv.num = i128_sub(0, inv.num);
        inv.den = i128_sub(0, inv.den);
    }
    return f_mul(a, inv);
}

static int f_cmp(frac_t a, frac_t b) {
    if (a.num == b.num && a.den == b.den) {
        return 0;
    }
    u128 g = u128_gcd((u128)a.den, (u128)b.den);
    i128 lhs = i128_mul(a.num, b.den / (i128)g);
    i128 rhs = i128_mul(b.num, a.den / (i128)g);
    return (lhs > rhs) - (lhs < rhs);
}

typedef struct {
    frac_t a;
    frac_t b;
    int d;
} qsqrt_t;

static qsqrt_t qs_make(frac_t a, frac_t b, int d) {
    qsqrt_t r = {a, b, d};
    return r;
}

static qsqrt_t qs_rat(frac_t a, int d) {
    return qs_make(a, f_int(0), d);
}

static qsqrt_t qs_neg(qsqrt_t x) {
    return qs_make(f_neg(x.a), f_neg(x.b), x.d);
}

static qsqrt_t qs_add(qsqrt_t x, qsqrt_t y) {
    if (x.d != y.d) {
        die("field mismatch in qs_add");
    }
    return qs_make(f_add(x.a, y.a), f_add(x.b, y.b), x.d);
}

static qsqrt_t qs_sub(qsqrt_t x, qsqrt_t y) {
    if (x.d != y.d) {
        die("field mismatch in qs_sub");
    }
    return qs_make(f_sub(x.a, y.a), f_sub(x.b, y.b), x.d);
}

static qsqrt_t qs_mul(qsqrt_t x, qsqrt_t y) {
    if (x.d != y.d) {
        die("field mismatch in qs_mul");
    }
    frac_t d_f = f_int(x.d);
    frac_t a = f_add(f_mul(x.a, y.a), f_mul(d_f, f_mul(x.b, y.b)));
    frac_t b = f_add(f_mul(x.a, y.b), f_mul(x.b, y.a));
    return qs_make(a, b, x.d);
}

static qsqrt_t qs_div(qsqrt_t x, qsqrt_t y) {
    if (x.d != y.d) {
        die("field mismatch in qs_div");
    }
    frac_t d_f = f_int(y.d);
    frac_t nrm = f_sub(f_mul(y.a, y.a), f_mul(d_f, f_mul(y.b, y.b)));
    if (nrm.num == 0) {
        die("zero norm in qs_div");
    }
    qsqrt_t conj = qs_make(y.a, f_neg(y.b), y.d);
    qsqrt_t num = qs_mul(x, conj);
    return qs_make(f_div(num.a, nrm), f_div(num.b, nrm), x.d);
}

static int qs_sign(qsqrt_t x) {
    if (x.a.num == 0 && x.b.num == 0) {
        return 0;
    }
    if (x.a.num >= 0 && x.b.num >= 0) {
        return 1;
    }
    if (x.a.num <= 0 && x.b.num <= 0) {
        return -1;
    }
    frac_t a2 = f_mul(x.a, x.a);
    frac_t db2 = f_mul(f_int(x.d), f_mul(x.b, x.b));
    int cmp = f_cmp(a2, db2);
    if (x.a.num > 0) {
        return (cmp > 0) ? 1 : -1;
    }
    return (cmp < 0) ? 1 : -1;
}

static qsqrt_t qs_abs(qsqrt_t x) {
    return (qs_sign(x) < 0) ? qs_neg(x) : x;
}

static bool qs_eq(qsqrt_t x, qsqrt_t y) {
    return x.d == y.d && f_cmp(x.a, y.a) == 0 && f_cmp(x.b, y.b) == 0;
}

static int qs_cmp(qsqrt_t x, qsqrt_t y) {
    return qs_sign(qs_sub(x, y));
}

typedef struct {
    qsqrt_t cx, cy;
    qsqrt_t ux, uy;
} tile_t;

typedef struct {
    int n;
    int d;
    int valid;
    int norm_fails;
    int wall_fails;
    int pair_fails;
    int tight_walls;
    int tight_pairs;
} pack_audit_t;

static qsqrt_t dot2(qsqrt_t ax, qsqrt_t ay, qsqrt_t bx, qsqrt_t by) {
    return qs_add(qs_mul(ax, bx), qs_mul(ay, by));
}

static pack_audit_t verify_packing_exact_c(qsqrt_t side, const tile_t *tiles, int n) {
    int d = side.d;
    qsqrt_t one = qs_rat(f_int(1), d);
    qsqrt_t half = qs_rat(f_make(1, 2), d);

    pack_audit_t out = {n, d, 0, 0, 0, 0, 0, 0};

    for (int i = 0; i < n; i++) {
        qsqrt_t ux = tiles[i].ux, uy = tiles[i].uy;
        qsqrt_t vx = qs_neg(uy), vy = ux;
        if (!qs_eq(dot2(ux, uy, ux, uy), one)) {
            out.norm_fails++;
        }
        qsqrt_t rx = qs_mul(qs_add(qs_abs(ux), qs_abs(vx)), half);
        qsqrt_t ry = qs_mul(qs_add(qs_abs(uy), qs_abs(vy)), half);
        qsqrt_t gaps[4] = {
            qs_sub(tiles[i].cx, rx),
            qs_sub(qs_sub(side, tiles[i].cx), rx),
            qs_sub(tiles[i].cy, ry),
            qs_sub(qs_sub(side, tiles[i].cy), ry)
        };
        for (int w = 0; w < 4; w++) {
            int s = qs_sign(gaps[w]);
            if (s < 0) {
                out.wall_fails++;
            } else if (s == 0) {
                out.tight_walls++;
            }
        }
    }

    for (int i = 0; i < n; i++) {
        qsqrt_t uix = tiles[i].ux, uiy = tiles[i].uy;
        qsqrt_t vix = qs_neg(uiy), viy = uix;
        for (int j = i + 1; j < n; j++) {
            qsqrt_t ujx = tiles[j].ux, ujy = tiles[j].uy;
            qsqrt_t vjx = qs_neg(ujy), vjy = ujx;
            qsqrt_t dx = qs_sub(tiles[j].cx, tiles[i].cx);
            qsqrt_t dy = qs_sub(tiles[j].cy, tiles[i].cy);
            qsqrt_t axes[4][2] = {
                {uix, uiy}, {vix, viy}, {ujx, ujy}, {vjx, vjy}
            };
            int best_s = -1;
            for (int a = 0; a < 4; a++) {
                qsqrt_t ax = axes[a][0], ay = axes[a][1];
                qsqrt_t proj = qs_abs(dot2(dx, dy, ax, ay));
                qsqrt_t ri = qs_mul(
                    qs_add(qs_abs(dot2(uix, uiy, ax, ay)), qs_abs(dot2(vix, viy, ax, ay))),
                    half
                );
                qsqrt_t rj = qs_mul(
                    qs_add(qs_abs(dot2(ujx, ujy, ax, ay)), qs_abs(dot2(vjx, vjy, ax, ay))),
                    half
                );
                int s = qs_sign(qs_sub(proj, qs_add(ri, rj)));
                if (s > best_s) {
                    best_s = s;
                }
            }
            if (best_s < 0) {
                out.pair_fails++;
            } else if (best_s == 0) {
                out.tight_pairs++;
            }
        }
    }
    out.valid = (out.norm_fails == 0 && out.wall_fails == 0 && out.pair_fails == 0) ? 1 : 0;
    return out;
}

static void print_pack_line(const char *name, pack_audit_t r) {
    printf("PACKING %s n=%d d=%d valid=%d tight_walls=%d tight_pairs=%d "
           "norm_fails=%d wall_fails=%d pair_fails=%d\n",
           name, r.n, r.d, r.valid, r.tight_walls, r.tight_pairs,
           r.norm_fails, r.wall_fails, r.pair_fails);
}

/* =========================================================================
 * 2. Packing Builders (Exact Rational Coordinates)
 * ========================================================================= */

static int build_axis_grid(int n, int k, int d, qsqrt_t *side_out, tile_t *tiles) {
    *side_out = qs_rat(f_int(k), d);
    qsqrt_t ux = qs_rat(f_int(1), d), uy = qs_rat(f_int(0), d);
    int idx = 0;
    for (int row = 0; row < k && idx < n; row++) {
        for (int col = 0; col < k && idx < n; col++) {
            tiles[idx].cx = qs_rat(f_make(2 * col + 1, 2), d);
            tiles[idx].cy = qs_rat(f_make(2 * row + 1, 2), d);
            tiles[idx].ux = ux;
            tiles[idx].uy = uy;
            idx++;
        }
    }
    return idx;
}

static int build_gobel_cavity(int k, qsqrt_t *side_out, tile_t *tiles) {
    int d = 2;
    *side_out = qs_make(f_int(k), f_make(1, 2), d);
    qsqrt_t uax = qs_rat(f_int(1), d), uay = qs_rat(f_int(0), d);
    qsqrt_t utx = qs_make(f_int(0), f_make(1, 2), d), uty = utx;
    qsqrt_t half = qs_rat(f_make(1, 2), d);
    qsqrt_t gap = qs_make(f_int(0), f_make(1, 2), d);
    int p = k / 2;
    int idx = 0;
    for (int row = 0; row < k; row++) {
        qsqrt_t cy = qs_add(qs_rat(f_int(row), d), half);
        if (row >= p) {
            cy = qs_add(cy, gap);
        }
        for (int col = 0; col < k; col++) {
            qsqrt_t cx = qs_add(qs_rat(f_int(col), d), half);
            if (col >= p) {
                cx = qs_add(cx, gap);
            }
            tiles[idx].cx = cx;
            tiles[idx].cy = cy;
            tiles[idx].ux = uax;
            tiles[idx].uy = uay;
            idx++;
        }
    }
    qsqrt_t ct = qs_make(f_int(p), f_make(1, 4), d);
    tiles[idx].cx = ct;
    tiles[idx].cy = ct;
    tiles[idx].ux = utx;
    tiles[idx].uy = uty;
    return idx + 1;
}

static int build_s18_six_tilt(qsqrt_t *side_out, tile_t *tiles) {
    int d = 7;
    *side_out = qs_make(f_make(7, 2), f_make(1, 2), d);
    qsqrt_t uax = qs_rat(f_int(1), d), uay = qs_rat(f_int(0), d);
    qsqrt_t utx = qs_make(f_make(1, 4), f_make(1, 4), d);
    qsqrt_t uty = qs_make(f_make(-1, 4), f_make(1, 4), d);

    static const int64_t raw[18][9] = {
        {0,   1,  2,   0,  1,   5,   2,  0,  1},
        {0,   1,  2,   0,  1,   1,   2,  0,  1},
        {0,   1,  2,   0,  1, 203,  50,  0,  1},
        {0,  22, 25,   0,  1,   3,   2,  0,  1},
        {1,  23, 12,  -1,  6,   5,   2,  1,  4},
        {1, 751,400,  -3,200, 341, 200,  3, 16},
        {0,   3,  2,   0,  1,   1,   2,  0,  1},
        {0,   3,  2,   0,  1,   3,   1,  1,  2},
        {1,  25, 16,   5, 16,  19,  16,  1, 16},
        {1,   7,  3,   1, 24,  17,   8,  1,  2},
        {0,   2,  1,   1,  2,   1,   2,  0,  1},
        {0,   2,  1,   1,  2,   3,   1,  1,  2},
        {1,  11,  6,   5, 12,   5,   4,  1,  2},
        {1,  19, 12,   2,  3,   1,   1,  1,  4},
        {0,   3,  1,   1,  2,  59, 100,  0,  1},
        {0,   3,  1,   1,  2,   3,   1,  1,  2},
        {0,   3,  1,   1,  2,   1,   1,  1,  2},
        {0, 197, 50,   0,  1,   2,   1,  1,  2}
    };
    for (int i = 0; i < 18; i++) {
        tiles[i].cx = qs_make(f_make(raw[i][1], raw[i][2]), f_make(raw[i][3], raw[i][4]), d);
        tiles[i].cy = qs_make(f_make(raw[i][5], raw[i][6]), f_make(raw[i][7], raw[i][8]), d);
        tiles[i].ux = raw[i][0] ? utx : uax;
        tiles[i].uy = raw[i][0] ? uty : uay;
    }
    return 18;
}

static int build_s18_eight_tilt(qsqrt_t *side_out, tile_t *tiles) {
    int d = 7;
    qsqrt_t H = qs_make(f_make(7, 2), f_make(1, 2), d);
    *side_out = H;
    qsqrt_t uax = qs_rat(f_int(1), d), uay = qs_rat(f_int(0), d);
    qsqrt_t utx = qs_make(f_make(1, 4), f_make(1, 4), d);
    qsqrt_t uty = qs_make(f_make(-1, 4), f_make(1, 4), d);
    qsqrt_t vtx = qs_neg(uty), vty = utx;
    qsqrt_t half = qs_rat(f_make(1, 2), d);

    qsqrt_t p15x = qs_make(f_make(19, 16), f_make(1, 16), d);
    qsqrt_t p15y = qs_make(f_make(47, 16), f_make(3, 16), d);
    qsqrt_t p8x  = qs_make(f_make(49, 16), f_make(-3, 16), d);
    qsqrt_t p8y  = qs_make(f_make(27, 16), f_make(9, 16), d);

    tile_t base[9] = {
        {half, half, uax, uay},
        {half, qs_rat(f_make(3, 2), d), uax, uay},
        {half, qs_rat(f_make(5, 2), d), uax, uay},
        {qs_rat(f_make(3, 2), d), half, uax, uay},
        {half, qs_sub(H, half), uax, uay},
        {p15x, p15y, utx, uty},
        {qs_sub(p15x, vtx), qs_sub(p15y, vty), utx, uty},
        {p8x, p8y, utx, uty},
        {qs_add(p8x, vtx), qs_add(p8y, vty), utx, uty}
    };
    int idx = 0;
    for (int i = 0; i < 9; i++) {
        tiles[idx++] = base[i];
        tile_t opp = {qs_sub(H, base[i].cx), qs_sub(H, base[i].cy), base[i].ux, base[i].uy};
        tiles[idx++] = opp;
    }
    return idx;
}

/* =========================================================================
 * 3. Fixed 512-Bit Exact Signed Integer & Rational Engine (Zero Heap, Zero -lm)
 *    Used for exact continuous-angle rational stabbing slab sweeps.
 * ========================================================================= */

#define LIMBS 8

typedef struct {
    uint64_t w[LIMBS]; /* unsigned 512-bit magnitude, little-endian */
} u512_t;

typedef struct {
    u512_t mag;
    int neg; /* 0 for >= 0, 1 for < 0 (zero always has neg=0) */
} i512_t;

static u512_t u512_zero(void) {
    u512_t z;
    memset(&z, 0, sizeof(z));
    return z;
}

static u512_t u512_from_u64(uint64_t v) {
    u512_t r = u512_zero();
    r.w[0] = v;
    return r;
}

static bool u512_is_zero(u512_t a) {
    uint64_t acc = 0;
    for (int i = 0; i < LIMBS; i++) {
        acc |= a.w[i];
    }
    return acc == 0;
}

static int u512_cmp(u512_t a, u512_t b) {
    for (int i = LIMBS - 1; i >= 0; i--) {
        if (a.w[i] != b.w[i]) {
            return (a.w[i] > b.w[i]) ? 1 : -1;
        }
    }
    return 0;
}

static u512_t u512_add(u512_t a, u512_t b) {
    u512_t r;
    u128 carry = 0;
    for (int i = 0; i < LIMBS; i++) {
        u128 s = (u128)a.w[i] + (u128)b.w[i] + carry;
        r.w[i] = (uint64_t)s;
        carry = s >> 64;
    }
    if (carry != 0) {
        die("u512 addition overflow");
    }
    return r;
}

static u512_t u512_sub(u512_t a, u512_t b) {
    /* Requires a >= b */
    u512_t r;
    uint64_t borrow = 0;
    for (int i = 0; i < LIMBS; i++) {
        u128 ai = a.w[i];
        u128 bi = (u128)b.w[i] + borrow;
        if (ai < bi) {
            r.w[i] = (uint64_t)((((u128)1 << 64) + ai) - bi);
            borrow = 1;
        } else {
            r.w[i] = (uint64_t)(ai - bi);
            borrow = 0;
        }
    }
    if (borrow != 0) {
        die("u512 subtraction underflow");
    }
    return r;
}

static u512_t u512_mul(u512_t a, u512_t b) {
    uint64_t prod[2 * LIMBS];
    memset(prod, 0, sizeof(prod));
    for (int i = 0; i < LIMBS; i++) {
        if (a.w[i] == 0) {
            continue;
        }
        u128 carry = 0;
        for (int j = 0; j < LIMBS; j++) {
            u128 cur = (u128)a.w[i] * (u128)b.w[j] + (u128)prod[i + j] + carry;
            prod[i + j] = (uint64_t)cur;
            carry = cur >> 64;
        }
        int k = i + LIMBS;
        while (carry != 0) {
            if (k >= 2 * LIMBS) {
                die("u512 internal mul carry overflow");
            }
            u128 cur = (u128)prod[k] + carry;
            prod[k] = (uint64_t)cur;
            carry = cur >> 64;
            k++;
        }
    }
    for (int i = LIMBS; i < 2 * LIMBS; i++) {
        if (prod[i] != 0) {
            die("u512 multiplication overflow (>512 bits)");
        }
    }
    u512_t r;
    memcpy(r.w, prod, sizeof(r.w));
    return r;
}

static int u512_bitlen(u512_t a) {
    for (int i = LIMBS - 1; i >= 0; i--) {
        if (a.w[i] != 0) {
            return i * 64 + (64 - __builtin_clzll(a.w[i]));
        }
    }
    return 0;
}

static u512_t u512_shl1(u512_t a) {
    u512_t r;
    uint64_t carry = 0;
    for (int i = 0; i < LIMBS; i++) {
        r.w[i] = (a.w[i] << 1) | carry;
        carry = a.w[i] >> 63;
    }
    return r;
}

static u512_t u512_shr1(u512_t a) {
    u512_t r;
    uint64_t carry = 0;
    for (int i = LIMBS - 1; i >= 0; i--) {
        r.w[i] = (a.w[i] >> 1) | (carry << 63);
        carry = a.w[i] & 1ULL;
    }
    return r;
}

static void u512_divmod(u512_t num, u512_t den, u512_t *q_out, u512_t *r_out) {
    if (u512_is_zero(den)) {
        die("u512 division by zero");
    }
    u512_t q = u512_zero();
    u512_t rem = u512_zero();
    int bits = u512_bitlen(num);
    for (int bit = bits - 1; bit >= 0; bit--) {
        rem = u512_shl1(rem);
        rem.w[0] |= (num.w[bit / 64] >> (bit % 64)) & 1ULL;
        if (u512_cmp(rem, den) >= 0) {
            rem = u512_sub(rem, den);
            q.w[bit / 64] |= (1ULL << (bit % 64));
        }
    }
    if (q_out) {
        *q_out = q;
    }
    if (r_out) {
        *r_out = rem;
    }
}

static u512_t u512_gcd(u512_t a, u512_t b) {
    if (u512_is_zero(a)) return b;
    if (u512_is_zero(b)) return a;
    int shift = 0;
    while (((a.w[0] | b.w[0]) & 1ULL) == 0) {
        a = u512_shr1(a);
        b = u512_shr1(b);
        shift++;
    }
    while ((a.w[0] & 1ULL) == 0) {
        a = u512_shr1(a);
    }
    while (!u512_is_zero(b)) {
        while ((b.w[0] & 1ULL) == 0) {
            b = u512_shr1(b);
        }
        if (u512_cmp(a, b) > 0) {
            u512_t tmp = a;
            a = b;
            b = tmp;
        }
        b = u512_sub(b, a);
    }
    for (int i = 0; i < shift; i++) {
        a = u512_shl1(a);
    }
    return a;
}

static i512_t i512_from_i64(int64_t v) {
    i512_t r;
    if (v < 0) {
        r.neg = 1;
        r.mag = u512_from_u64((uint64_t)(-(v + 1)) + 1ULL);
    } else {
        r.neg = 0;
        r.mag = u512_from_u64((uint64_t)v);
    }
    return r;
}

static i512_t i512_neg(i512_t a) {
    if (!u512_is_zero(a.mag)) {
        a.neg ^= 1;
    }
    return a;
}

static i512_t i512_add(i512_t a, i512_t b) {
    i512_t r;
    if (a.neg == b.neg) {
        r.mag = u512_add(a.mag, b.mag);
        r.neg = u512_is_zero(r.mag) ? 0 : a.neg;
        return r;
    }
    int c = u512_cmp(a.mag, b.mag);
    if (c == 0) {
        r.mag = u512_zero();
        r.neg = 0;
    } else if (c > 0) {
        r.mag = u512_sub(a.mag, b.mag);
        r.neg = a.neg;
    } else {
        r.mag = u512_sub(b.mag, a.mag);
        r.neg = b.neg;
    }
    return r;
}

static i512_t i512_mul(i512_t a, i512_t b) {
    i512_t r;
    r.mag = u512_mul(a.mag, b.mag);
    r.neg = u512_is_zero(r.mag) ? 0 : (a.neg ^ b.neg);
    return r;
}

static int i512_cmp(i512_t a, i512_t b) {
    if (a.neg != b.neg) {
        return a.neg ? -1 : 1;
    }
    int c = u512_cmp(a.mag, b.mag);
    return a.neg ? -c : c;
}

typedef struct {
    i512_t num;
    u512_t den; /* strictly positive */
} q512_t;

static q512_t q5_make(i512_t num, u512_t den) {
    if (u512_is_zero(den)) {
        die("zero den in q512_t");
    }
    if (u512_is_zero(num.mag)) {
        q512_t z = {i512_from_i64(0), u512_from_u64(1)};
        return z;
    }
    u512_t g = u512_gcd(num.mag, den);
    if (u512_cmp(g, u512_from_u64(1)) > 0) {
        u512_t qn, qd;
        u512_divmod(num.mag, g, &qn, NULL);
        u512_divmod(den, g, &qd, NULL);
        num.mag = qn;
        den = qd;
    }
    q512_t r = {num, den};
    return r;
}

static q512_t q5_frac(int64_t n, int64_t d) {
    if (d < 0) {
        n = -n;
        d = -d;
    }
    return q5_make(i512_from_i64(n), u512_from_u64((uint64_t)d));
}

static q512_t q5_neg(q512_t a) {
    a.num = i512_neg(a.num);
    return a;
}

static q512_t q5_add(q512_t a, q512_t b) {
    u512_t g = u512_gcd(a.den, b.den);
    u512_t ad, bd;
    u512_divmod(a.den, g, &ad, NULL);
    u512_divmod(b.den, g, &bd, NULL);
    i512_t bd_i = {bd, 0};
    i512_t ad_i = {ad, 0};
    i512_t num = i512_add(i512_mul(a.num, bd_i), i512_mul(b.num, ad_i));
    u512_t den = u512_mul(ad, b.den);
    return q5_make(num, den);
}

static q512_t q5_sub(q512_t a, q512_t b) {
    return q5_add(a, q5_neg(b));
}

static q512_t q5_mul(q512_t a, q512_t b) {
    if (u512_is_zero(a.num.mag) || u512_is_zero(b.num.mag)) {
        return q5_frac(0, 1);
    }
    u512_t g1 = u512_gcd(a.num.mag, b.den);
    u512_t g2 = u512_gcd(b.num.mag, a.den);
    u512_t an, bd, bn, ad;
    u512_divmod(a.num.mag, g1, &an, NULL);
    u512_divmod(b.den, g1, &bd, NULL);
    u512_divmod(b.num.mag, g2, &bn, NULL);
    u512_divmod(a.den, g2, &ad, NULL);
    i512_t num = {u512_mul(an, bn), a.num.neg ^ b.num.neg};
    u512_t den = u512_mul(ad, bd);
    return q5_make(num, den);
}

static q512_t q5_div(q512_t a, q512_t b) {
    if (u512_is_zero(b.num.mag)) {
        die("division by zero in q512_t");
    }
    i512_t inv_num = {b.den, b.num.neg};
    q512_t inv = {inv_num, b.num.mag};
    return q5_mul(a, inv);
}

static int q5_cmp(q512_t a, q512_t b) {
    if (a.num.neg != b.num.neg) {
        return a.num.neg ? -1 : 1;
    }
    u512_t g = u512_gcd(a.den, b.den);
    u512_t ad, bd;
    u512_divmod(a.den, g, &ad, NULL);
    u512_divmod(b.den, g, &bd, NULL);
    i512_t lhs = {u512_mul(a.num.mag, bd), a.num.neg};
    i512_t rhs = {u512_mul(b.num.mag, ad), b.num.neg};
    return i512_cmp(lhs, rhs);
}

/* =========================================================================
 * 4. Strict-Stabbing Rack, Pairwise Distance & D4 Orbit Auditor
 * ========================================================================= */

typedef struct {
    frac_t x, y;
} pt128_t;

typedef struct {
    q512_t x, y;
} pt512_t;

static int cmp_pt128(const void *p1, const void *p2) {
    const pt128_t *a = (const pt128_t *)p1;
    const pt128_t *b = (const pt128_t *)p2;
    int cx = f_cmp(a->x, b->x);
    if (cx != 0) return cx;
    return f_cmp(a->y, b->y);
}

static int cmp_q5(const void *p1, const void *p2) {
    return q5_cmp(*(const q512_t *)p1, *(const q512_t *)p2);
}

typedef struct {
    q512_t lo, hi;
} iv512_t;

static int cmp_iv512(const void *p1, const void *p2) {
    const iv512_t *a = (const iv512_t *)p1;
    const iv512_t *b = (const iv512_t *)p2;
    int c = q5_cmp(a->lo, b->lo);
    if (c != 0) return c;
    return q5_cmp(a->hi, b->hi);
}

static int generate_d4_marks_c(
    frac_t cap,
    const int (*orbits)[2],
    int n_orbits,
    int scale,
    pt128_t *out,
    int max_out
) {
    int count = 0;
    for (int oi = 0; oi < n_orbits; oi++) {
        int a = orbits[oi][0], b = orbits[oi][1];
        for (int sw = 0; sw < 2; sw++) {
            frac_t bx = f_mul(f_make(sw ? b : a, scale), cap);
            frac_t by = f_mul(f_make(sw ? a : b, scale), cap);
            for (int fx = 0; fx < 2; fx++) {
                for (int fy = 0; fy < 2; fy++) {
                    pt128_t pt = {fx ? f_sub(cap, bx) : bx, fy ? f_sub(cap, by) : by};
                    bool dup = false;
                    for (int k = 0; k < count; k++) {
                        if (f_cmp(out[k].x, pt.x) == 0 && f_cmp(out[k].y, pt.y) == 0) {
                            dup = true;
                            break;
                        }
                    }
                    if (!dup) {
                        if (count >= max_out) die("marks buffer overflow");
                        out[count++] = pt;
                    }
                }
            }
        }
    }
    qsort(out, (size_t)count, sizeof(pt128_t), cmp_pt128);
    return count;
}

static q512_t frac_to_q5(frac_t f) {
    if (f.num > (i128)INT64_MAX || f.num < (i128)INT64_MIN || f.den > (i128)INT64_MAX) {
        die("frac_to_q5 range exceeded");
    }
    return q5_frac((int64_t)f.num, (int64_t)f.den);
}

static void uv_q5(q512_t t, q512_t *c_out, q512_t *s_out) {
    q512_t one = q5_frac(1, 1);
    q512_t two = q5_frac(2, 1);
    q512_t t2 = q5_mul(t, t);
    q512_t den = q5_add(one, t2);
    *c_out = q5_div(q5_sub(one, t2), den);
    *s_out = q5_div(q5_mul(two, t), den);
}

static bool slab_covered_c(
    q512_t cap,
    const pt512_t *marks,
    int n_marks,
    q512_t t_lo,
    q512_t t_hi,
    q512_t erosion
) {
    q512_t one = q5_frac(1, 1);
    q512_t two = q5_frac(2, 1);
    q512_t t_mid = q5_div(q5_add(t_lo, t_hi), two);
    q512_t c, s, c1, s1, c2, s2;
    uv_q5(t_mid, &c, &s);
    uv_q5(t_lo, &c1, &s1);
    uv_q5(t_hi, &c2, &s2);
    q512_t sum1 = q5_add(c1, s1);
    q512_t sum2 = q5_add(c2, s2);
    q512_t half_wall = q5_div((q5_cmp(sum1, sum2) <= 0) ? sum1 : sum2, two);
    q512_t rad = q5_div(q5_sub(one, erosion), q5_mul(two, q5_add(one, q5_sub(t_hi, t_lo))));

    pt512_t rot_marks[32];
    for (int i = 0; i < n_marks; i++) {
        rot_marks[i].x = q5_add(q5_mul(c, marks[i].x), q5_mul(s, marks[i].y));
        rot_marks[i].y = q5_add(q5_mul(q5_neg(s), marks[i].x), q5_mul(c, marks[i].y));
    }

    q512_t lo_w = half_wall;
    q512_t hi_w = q5_sub(cap, half_wall);
    q512_t raw_p[4][2] = {{lo_w, lo_w}, {hi_w, lo_w}, {hi_w, hi_w}, {lo_w, hi_w}};
    pt512_t poly[4];
    for (int i = 0; i < 4; i++) {
        poly[i].x = q5_add(q5_mul(c, raw_p[i][0]), q5_mul(s, raw_p[i][1]));
        poly[i].y = q5_add(q5_mul(q5_neg(s), raw_p[i][0]), q5_mul(c, raw_p[i][1]));
    }

    q512_t slope_even = q5_div(q5_neg(s), c);
    bool has_slope_odd = !u512_is_zero(s.num.mag);
    q512_t slope_odd = has_slope_odd ? q5_div(c, s) : q5_frac(0, 1);

    q512_t xl = poly[0].x, xr = poly[0].x;
    for (int i = 1; i < 4; i++) {
        if (q5_cmp(poly[i].x, xl) < 0) xl = poly[i].x;
        if (q5_cmp(poly[i].x, xr) > 0) xr = poly[i].x;
    }

    q512_t cuts[128];
    int n_cuts = 0;
    for (int i = 0; i < 4; i++) {
        cuts[n_cuts++] = poly[i].x;
    }
    for (int i = 0; i < n_marks; i++) {
        q512_t e0 = q5_sub(rot_marks[i].x, rad);
        q512_t e1 = q5_add(rot_marks[i].x, rad);
        if (q5_cmp(e0, xl) > 0 && q5_cmp(e0, xr) < 0) cuts[n_cuts++] = e0;
        if (q5_cmp(e1, xl) > 0 && q5_cmp(e1, xr) < 0) cuts[n_cuts++] = e1;
    }
    qsort(cuts, (size_t)n_cuts, sizeof(q512_t), cmp_q5);
    /* Deduplicate cuts */
    int u_cuts = 0;
    for (int i = 0; i < n_cuts; i++) {
        if (u_cuts == 0 || q5_cmp(cuts[i], cuts[u_cuts - 1]) != 0) {
            cuts[u_cuts++] = cuts[i];
        }
    }

    for (int ci = 0; ci + 1 < u_cuts; ci++) {
        q512_t left = cuts[ci];
        q512_t right = cuts[ci + 1];
        q512_t ys[16];
        int n_ys = 0;
        for (int i = 0; i < 4; i++) {
            if (q5_cmp(poly[i].x, left) >= 0 && q5_cmp(poly[i].x, right) <= 0) {
                ys[n_ys++] = poly[i].y;
            }
        }
        for (int idx = 0; idx < 4; idx++) {
            q512_t x0 = poly[idx].x, y0 = poly[idx].y;
            q512_t x1 = poly[(idx + 1) % 4].x;
            if (q5_cmp(x0, x1) == 0) continue;
            q512_t slp = (idx % 2 == 0) ? slope_even : slope_odd;
            q512_t lox = (q5_cmp(x0, x1) < 0) ? x0 : x1;
            q512_t hix = (q5_cmp(x0, x1) < 0) ? x1 : x0;
            q512_t ws[2] = {left, right};
            for (int wi = 0; wi < 2; wi++) {
                if (q5_cmp(ws[wi], lox) > 0 && q5_cmp(ws[wi], hix) < 0) {
                    ys[n_ys++] = q5_add(y0, q5_mul(slp, q5_sub(ws[wi], x0)));
                }
            }
        }
        if (n_ys == 0) die("empty vertical slice");
        q512_t cur_end = ys[0], target = ys[0];
        for (int i = 1; i < n_ys; i++) {
            if (q5_cmp(ys[i], cur_end) < 0) cur_end = ys[i];
            if (q5_cmp(ys[i], target) > 0) target = ys[i];
        }
        iv512_t ivs[32];
        int n_ivs = 0;
        for (int i = 0; i < n_marks; i++) {
            q512_t ml = q5_sub(rot_marks[i].x, rad);
            q512_t mr = q5_add(rot_marks[i].x, rad);
            if (q5_cmp(ml, left) <= 0 && q5_cmp(mr, right) >= 0) {
                ivs[n_ivs].lo = q5_sub(rot_marks[i].y, rad);
                ivs[n_ivs].hi = q5_add(rot_marks[i].y, rad);
                n_ivs++;
            }
        }
        qsort(ivs, (size_t)n_ivs, sizeof(iv512_t), cmp_iv512);
        for (int i = 0; i < n_ivs; i++) {
            if (q5_cmp(ivs[i].lo, cur_end) > 0) break;
            if (q5_cmp(ivs[i].hi, cur_end) > 0) cur_end = ivs[i].hi;
            if (q5_cmp(cur_end, target) >= 0) break;
        }
        if (q5_cmp(cur_end, target) < 0) {
            return false;
        }
    }
    return true;
}

typedef struct {
    q512_t lo, hi;
    int depth;
} frame_t;

typedef struct {
    int strict_stabbing;
    int rows;
    int max_depth;
} stab_res_t;

static stab_res_t verify_strict_stabbing_c(
    frac_t cap_f,
    const pt128_t *marks128,
    int n_marks,
    frac_t erosion_f,
    int max_depth
) {
    q512_t cap = frac_to_q5(cap_f);
    q512_t erosion = frac_to_q5(erosion_f);
    pt512_t marks[32];
    for (int i = 0; i < n_marks; i++) {
        marks[i].x = frac_to_q5(marks128[i].x);
        marks[i].y = frac_to_q5(marks128[i].y);
    }

    frame_t stack[64];
    int top = 0;
    stack[top].lo = q5_frac(0, 1);
    stack[top].hi = q5_frac(5, 12);
    stack[top].depth = 0;
    top++;

    stab_res_t res = {1, 0, 0};
    q512_t two = q5_frac(2, 1);
    while (top > 0) {
        frame_t cur = stack[--top];
        if (slab_covered_c(cap, marks, n_marks, cur.lo, cur.hi, erosion)) {
            res.rows++;
            if (cur.depth > res.max_depth) res.max_depth = cur.depth;
        } else if (cur.depth >= max_depth) {
            res.strict_stabbing = 0;
            return res;
        } else {
            if (top + 2 > 64) die("stabbing stack overflow");
            q512_t mid = q5_div(q5_add(cur.lo, cur.hi), two);
            stack[top].lo = mid;
            stack[top].hi = cur.hi;
            stack[top].depth = cur.depth + 1;
            top++;
            stack[top].lo = cur.lo;
            stack[top].hi = mid;
            stack[top].depth = cur.depth + 1;
            top++;
        }
    }
    return res;
}

typedef struct {
    int subsets;
    int orbits;
    int orb_8;
    int orb_4;
    int orb_2;
    uint32_t canon_list[256];
    int perms[8][32];
} orbit_res_t;

static int cmp_u32(const void *p1, const void *p2) {
    uint32_t a = *(const uint32_t *)p1;
    uint32_t b = *(const uint32_t *)p2;
    return (a > b) - (a < b);
}

static orbit_res_t decompose_d4_orbits_c(frac_t cap, const pt128_t *marks, int m, int k_sub) {
    orbit_res_t res;
    memset(&res, 0, sizeof(res));

    int pi = 0;
    for (int sw = 0; sw < 2; sw++) {
        for (int fx = 0; fx < 2; fx++) {
            for (int fy = 0; fy < 2; fy++) {
                for (int i = 0; i < m; i++) {
                    frac_t nx = sw ? marks[i].y : marks[i].x;
                    frac_t ny = sw ? marks[i].x : marks[i].y;
                    if (fx) nx = f_sub(cap, nx);
                    if (fy) ny = f_sub(cap, ny);
                    int found = -1;
                    for (int j = 0; j < m; j++) {
                        if (f_cmp(marks[j].x, nx) == 0 && f_cmp(marks[j].y, ny) == 0) {
                            found = j;
                            break;
                        }
                    }
                    if (found < 0) die("rack not D4 invariant");
                    res.perms[pi][i] = found;
                }
                pi++;
            }
        }
    }

    /* Enumerate all k_sub-element subsets via Gosper's hack */
    uint32_t limit = (uint32_t)1U << m;
    uint32_t mask = ((uint32_t)1U << k_sub) - 1U;
    uint32_t canon_arr[2048];
    int n_sub = 0;

    while (mask < limit) {
        uint32_t best = UINT32_MAX;
        for (int g = 0; g < 8; g++) {
            uint32_t mapped = 0;
            for (int i = 0; i < m; i++) {
                if ((mask >> i) & 1U) {
                    mapped |= (uint32_t)1U << res.perms[g][i];
                }
            }
            if (mapped < best) best = mapped;
        }
        if (n_sub >= 2048) die("subset buffer overflow");
        canon_arr[n_sub++] = best;

        uint32_t c = mask & (~mask + 1U);
        uint32_t r = mask + c;
        if (r == 0) break;
        mask = (((r ^ mask) >> 2) / c) | r;
    }

    res.subsets = n_sub;
    qsort(canon_arr, (size_t)n_sub, sizeof(uint32_t), cmp_u32);

    int idx = 0;
    while (idx < n_sub) {
        int end = idx + 1;
        while (end < n_sub && canon_arr[end] == canon_arr[idx]) {
            end++;
        }
        int sz = end - idx;
        if (res.orbits >= 256) die("orbit buffer overflow");
        res.canon_list[res.orbits++] = canon_arr[idx];
        if (sz == 8) res.orb_8++;
        else if (sz == 4) res.orb_4++;
        else if (sz == 2) res.orb_2++;
        else die("unexpected D4 orbit size");
        idx = end;
    }
    return res;
}

static void verify_injection_c(
    const char *label,
    const pt128_t *marks,
    int n_marks,
    const tile_t *tiles,
    int n_tiles,
    const orbit_res_t *orb
) {
    int d = tiles[0].cx.d;
    qsqrt_t half = qs_rat(f_make(1, 2), d);
    uint32_t chosen_mask = 0;
    bool valid = true;

    for (int t = 0; t < n_tiles; t++) {
        qsqrt_t ux = tiles[t].ux, uy = tiles[t].uy;
        qsqrt_t vx = qs_neg(uy), vy = ux;
        qsqrt_t best_dist = qs_rat(f_int(0), d);
        int best_idx = -1;
        int ties = 0;
        for (int i = 0; i < n_marks; i++) {
            qsqrt_t dx = qs_sub(tiles[t].cx, qs_rat(marks[i].x, d));
            qsqrt_t dy = qs_sub(tiles[t].cy, qs_rat(marks[i].y, d));
            qsqrt_t du = qs_abs(dot2(dx, dy, ux, uy));
            qsqrt_t dv = qs_abs(dot2(dx, dy, vx, vy));
            qsqrt_t linf = (qs_cmp(du, dv) >= 0) ? du : dv;
            if (best_idx < 0 || qs_cmp(linf, best_dist) < 0) {
                best_dist = linf;
                best_idx = i;
                ties = 1;
            } else if (qs_cmp(linf, best_dist) == 0) {
                ties++;
            }
        }
        if (best_idx < 0 || qs_cmp(best_dist, half) >= 0 || ties != 1 || ((chosen_mask >> best_idx) & 1U)) {
            valid = false;
            break;
        }
        chosen_mask |= (uint32_t)1U << best_idx;
    }

    int orbit_idx = -1;
    if (valid) {
        uint32_t canon = UINT32_MAX;
        for (int g = 0; g < 8; g++) {
            uint32_t mapped = 0;
            for (int i = 0; i < n_marks; i++) {
                if ((chosen_mask >> i) & 1U) {
                    mapped |= (uint32_t)1U << orb->perms[g][i];
                }
            }
            if (mapped < canon) canon = mapped;
        }
        for (int o = 0; o < orb->orbits; o++) {
            if (orb->canon_list[o] == canon) {
                orbit_idx = o;
                break;
            }
        }
    }
    printf("INJECTION %s valid=%d mask=%" PRIu32 " orbit_idx=%d\n",
           label, valid ? 1 : 0, valid ? chosen_mask : 0U, orbit_idx);
}

/* =========================================================================
 * 5. Exact Rational Krzyz Laguerre Extremals k = 1..12
 * ========================================================================= */

static i128 fact_i128(int n) {
    i128 r = 1;
    for (int i = 2; i <= n; i++) {
        r = i128_mul(r, i);
    }
    return r;
}

static i128 comb_i128(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    i128 num = 1;
    for (int i = 1; i <= k; i++) {
        num = i128_mul(num, n - k + i) / i;
    }
    return num;
}

static frac_t laguerre_alpha1_c(int m, frac_t x) {
    frac_t total = f_int(0);
    frac_t xpow = f_int(1);
    for (int j = 0; j <= m; j++) {
        i128 c = comb_i128(m + 1, m - j);
        if (j % 2 == 1) c = i128_sub(0, c);
        frac_t term = f_mul(f_make(c, fact_i128(j)), xpow);
        total = f_add(total, term);
        xpow = f_mul(xpow, x);
    }
    return total;
}

static void audit_laguerre_c(void) {
    frac_t ode[13];
    ode[0] = f_int(1);
    ode[1] = f_int(2);
    for (int k = 2; k <= 12; k++) {
        frac_t t1 = f_mul(f_int(4 - 2 * k), ode[k - 1]);
        frac_t t2 = f_mul(f_int(k - 2), ode[k - 2]);
        ode[k] = f_div(f_sub(t1, t2), f_int(k));
    }
    int all_exact = 1;
    frac_t lag[13];
    for (int k = 1; k <= 12; k++) {
        i128 sgn = ((k - 1) % 2 == 0) ? 2 : -2;
        lag[k] = f_mul(f_make(sgn, k), laguerre_alpha1_c(k - 1, f_int(2)));
        if (f_cmp(lag[k], ode[k]) != 0) {
            all_exact = 0;
        }
    }
    printf("LAGUERRE k=1..12 all_exact=%d", all_exact);
    for (int k = 1; k <= 12; k++) {
        printf(" c%d=", k);
        print_i128(lag[k].num);
        putchar('/');
        print_i128(lag[k].den);
    }
    putchar('\n');
}

/* =========================================================================
 * 6. Main Entry Point
 * ========================================================================= */

int main(void) {
    qsqrt_t side;
    tile_t tiles[20];
    int n;

    n = build_axis_grid(2, 2, 2, &side, tiles);
    print_pack_line("s2", verify_packing_exact_c(side, tiles, n));

    n = build_axis_grid(3, 2, 2, &side, tiles);
    print_pack_line("s3", verify_packing_exact_c(side, tiles, n));

    n = build_gobel_cavity(2, &side, tiles);
    print_pack_line("s5", verify_packing_exact_c(side, tiles, n));

    n = build_gobel_cavity(3, &side, tiles);
    print_pack_line("s10", verify_packing_exact_c(side, tiles, n));

    n = build_gobel_cavity(4, &side, tiles);
    print_pack_line("gobel17", verify_packing_exact_c(side, tiles, n));

    qsqrt_t s18_side6;
    tile_t s18_tiles6[20];
    build_s18_six_tilt(&s18_side6, s18_tiles6);
    print_pack_line("s18_6tilt", verify_packing_exact_c(s18_side6, s18_tiles6, 18));

    qsqrt_t s18_side8;
    tile_t s18_tiles8[20];
    build_s18_eight_tilt(&s18_side8, s18_tiles8);
    print_pack_line("s18_8tilt", verify_packing_exact_c(s18_side8, s18_tiles8, 18));

    /* Non-vacuous uniform contraction mutation by 10^-6 */
    qsqrt_t shrunk_side = qs_sub(s18_side6, qs_rat(f_make(1, 1000000), 7));
    qsqrt_t ratio = qs_div(shrunk_side, s18_side6);
    tile_t shrunk_tiles[20];
    for (int i = 0; i < 18; i++) {
        shrunk_tiles[i] = s18_tiles6[i];
        shrunk_tiles[i].cx = qs_mul(s18_tiles6[i].cx, ratio);
        shrunk_tiles[i].cy = qs_mul(s18_tiles6[i].cy, ratio);
    }
    pack_audit_t mut = verify_packing_exact_c(shrunk_side, shrunk_tiles, 18);
    printf("MUTATION s18_6tilt_shrunk_1e6 valid=%d wall_fails=%d pair_fails=%d\n",
           mut.valid, mut.wall_fails, mut.pair_fails);

    /* Strict-stabbing racks: s(2), s(5), s(10), s(18) */
    frac_t cap2 = f_make(1999, 1000);
    pt128_t marks2[1] = {{f_div(cap2, f_int(2)), f_div(cap2, f_int(2))}};
    stab_res_t st2 = verify_strict_stabbing_c(cap2, marks2, 1, f_make(1, 100000), 16);
    printf("RACK s2_1mark marks=1 pairs=0 pairs_lt_1=0 strict_stabbing=%d rows=%d max_depth=%d\n",
           st2.strict_stabbing, st2.rows, st2.max_depth);

    frac_t cap5 = f_make(2706, 1000);
    frac_t p5 = f_make(9997, 10000);
    pt128_t marks5[4] = {
        {p5, p5}, {f_sub(cap5, p5), p5}, {p5, f_sub(cap5, p5)}, {f_sub(cap5, p5), f_sub(cap5, p5)}
    };
    qsort(marks5, 4, sizeof(pt128_t), cmp_pt128);
    int lt5 = 0;
    for (int i = 0; i < 4; i++) {
        for (int j = i + 1; j < 4; j++) {
            frac_t dx = f_sub(marks5[i].x, marks5[j].x);
            frac_t dy = f_sub(marks5[i].y, marks5[j].y);
            if (f_cmp(f_add(f_mul(dx, dx), f_mul(dy, dy)), f_int(1)) < 0) lt5++;
        }
    }
    stab_res_t st5 = verify_strict_stabbing_c(cap5, marks5, 4, f_make(1, 100000), 16);
    printf("RACK s5_4mark marks=4 pairs=6 pairs_lt_1=%d strict_stabbing=%d rows=%d max_depth=%d\n",
           lt5, st5.strict_stabbing, st5.rows, st5.max_depth);

    static const int orbs10[4][2] = {{490, 490}, {1000, 460}, {760, 760}, {1000, 1000}};
    frac_t cap10 = f_make(370711, 100000);
    pt128_t marks10[32];
    int n10 = generate_d4_marks_c(cap10, orbs10, 4, 2000, marks10, 32);
    int lt10 = 0;
    for (int i = 0; i < n10; i++) {
        for (int j = i + 1; j < n10; j++) {
            frac_t dx = f_sub(marks10[i].x, marks10[j].x);
            frac_t dy = f_sub(marks10[i].y, marks10[j].y);
            if (f_cmp(f_add(f_mul(dx, dx), f_mul(dy, dy)), f_int(1)) < 0) lt10++;
        }
    }
    stab_res_t st10 = verify_strict_stabbing_c(cap10, marks10, n10, f_make(1, 10000), 16);
    orbit_res_t o10 = decompose_d4_orbits_c(cap10, marks10, n10, 10);
    printf("RACK s10_13mark marks=%d pairs=%d pairs_lt_1=%d strict_stabbing=%d rows=%d max_depth=%d "
           "subsets=%d orbits=%d orb_8=%d orb_4=%d orb_2=%d\n",
           n10, n10 * (n10 - 1) / 2, lt10, st10.strict_stabbing, st10.rows, st10.max_depth,
           o10.subsets, o10.orbits, o10.orb_8, o10.orb_4, o10.orb_2);

    static const int orbs18[5][2] = {{390, 390}, {617, 617}, {797, 359}, {1000, 716}, {1000, 1000}};
    frac_t cap18 = f_make(4822876, 1000000);
    pt128_t marks18[32];
    int n18 = generate_d4_marks_c(cap18, orbs18, 5, 2000, marks18, 32);
    int lt18 = 0;
    frac_t min_d2 = f_int(0);
    bool has_min = false;
    for (int i = 0; i < n18; i++) {
        for (int j = i + 1; j < n18; j++) {
            frac_t dx = f_sub(marks18[i].x, marks18[j].x);
            frac_t dy = f_sub(marks18[i].y, marks18[j].y);
            frac_t d2 = f_add(f_mul(dx, dx), f_mul(dy, dy));
            if (f_cmp(d2, f_int(1)) < 0) lt18++;
            if (!has_min || f_cmp(d2, min_d2) < 0) {
                min_d2 = d2;
                has_min = true;
            }
        }
    }
    stab_res_t st18 = verify_strict_stabbing_c(cap18, marks18, n18, f_make(1, 100000), 16);
    orbit_res_t o18 = decompose_d4_orbits_c(cap18, marks18, n18, 18);
    printf("RACK s18_21mark marks=%d pairs=%d pairs_lt_1=%d min_d2=",
           n18, n18 * (n18 - 1) / 2, lt18);
    print_i128(min_d2.num);
    putchar('/');
    print_i128(min_d2.den);
    printf(" strict_stabbing=%d rows=%d max_depth=%d subsets=%d orbits=%d "
           "orb_8=%d orb_4=%d orb_2=%d\n",
           st18.strict_stabbing, st18.rows, st18.max_depth,
           o18.subsets, o18.orbits, o18.orb_8, o18.orb_4, o18.orb_2);

    verify_injection_c("s18_6tilt_to_rack21", marks18, n18, s18_tiles6, 18, &o18);
    verify_injection_c("s18_8tilt_to_rack21", marks18, n18, s18_tiles8, 18, &o18);

    audit_laguerre_c();
    return 0;
}
