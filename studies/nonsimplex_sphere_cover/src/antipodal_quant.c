/* Legacy direction interface. A code identifies a signed coordinate. The
 * reconstruction vector is a choice of decoder, independent of the
 * diameter certificate.  At ties we use the first eligible coordinate. */
#include <float.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>

/* In signed coordinates solve x = alpha*u + beta*v + residual,
 * with residual zero in positions k and j. Its two remaining entries
 * must be nonnegative. The larger entry picks the axis ray. */
static unsigned branch(const double *a, const double *u, const double *v,
                       unsigned k, int flip, double tol)
{
    for (unsigned j = 0; j < 4; j++) {
        if (j == k)
            continue;
        double det = u[k] * v[j] - u[j] * v[k];
        double alpha = a[k] * flip * v[j] - a[j] * v[k];
        double beta = u[k] * a[j] - u[j] * a[k] * flip;
        if (det <= 0 || alpha < -tol || beta < -tol)
            continue;
        double best = -DBL_MAX;
        unsigned winner = 4;
        for (unsigned i = 0; i < 4; i++) {
            if (i == k || i == j)
                continue;
            double r = det * a[i] - alpha * u[i] - beta * v[i];
            if (r < -tol) {
                winner = 4;
                break;
            }
            if (r > best) {
                best = r;
                winner = i;
            }
        }
        if (winner < 4)
            return winner;
    }
    return 4;
}

static unsigned select_axis(const float *x, unsigned m, int deformed)
{
    if (!deformed) {
        unsigned j = 0;
        for (unsigned i = 1; i < m; i++)
            if (fabs(x[i]) > fabs(x[j]))
                j = i;
        return 2 * j + (x[j] < 0);
    }
    unsigned offset = 0;
    if (m == 8) {
        double left = 0, right = 0;
        for (unsigned i = 0; i < 4; i++) {
            left += (double)x[i] * x[i];
            right += (double)x[i + 4] * x[i + 4];
        }
        if (right > left)
            offset = 4;
    }
    x += offset;

    /* The displaced facet ray may cross the plane x_k=0. Only s_k
     * can disagree with the orthant. Enumerate that sign and solve
     * two equations for each adjacent pair of rays. */
    double a[4], scale = 0;
    int parity = 1;
    for (unsigned i = 0; i < 4; i++) {
        a[i] = fabs(x[i]);
        scale += a[i];
        if (signbit(x[i]))
            parity = -parity;
    }
    double tol = 64 * DBL_EPSILON * scale;
    for (unsigned k = 0; k < 4; k++) {
        for (int flip = 1; flip >= -1; flip -= 2) {
            int e = parity * flip * (k < 2 ? 1 : -1);
            const double tau = 1292.0 / 5473.0;
            double w[4], b[4], p[4];
            for (unsigned i = 0; i < 4; i++) {
                w[i] = 1 + tau * (i / 2 == k / 2 ? e : -e);
                b[i] = p[i] = 1;
            }
            b[k] = e > 0 ? .72 : .32;
            b[k ^ 1u] = e > 0 ? 1.48 : .68 + tau;
            p[k] = .06 * e;
            p[k ^ 1u] = 1.25;
            unsigned winner = branch(a, w, b, k, flip, tol);
            if (winner == 4)
                winner = branch(a, b, p, k, flip, tol);
            if (winner < 4)
                return 2 * (offset + winner) + (x[winner] < 0);
        }
    }
    return 2 * m;  /* No cone found. Never substitute a different encoder. */
}

/* Optional second code on the orthogonal residual.  Repeating the
 * first code means "skip refinement".  The blend is fixed at 4:3. */
int antipodal_encode(const float *x, size_t n, unsigned m, int deformed,
                     int refine, uint8_t *codes)
{
    if (!x || !codes || (m != 4 && m != 8))
        return 0;
    for (size_t row = 0; row < n; row++, x += m) {
        unsigned first = select_axis(x, m, deformed);
        if (first >= 2 * m)
            return 0;
        unsigned j = first / 2;
        unsigned code = first;
        if (refine) {
            float residual[8];
            for (unsigned k = 0; k < m; k++)
                residual[k] = k == j ? 0 : x[k];
            unsigned second = select_axis(residual, m, deformed);
            if (second >= 2 * m)
                return 0;
            if (3 * fabs(residual[second / 2]) <= fabs(x[j]))
                second = first;
            code += 2 * m * second;
        }
        codes[row] = (uint8_t)code;
    }
    return 1;
}

int antipodal_decode(const uint8_t *codes, size_t n, unsigned m,
                     int refine, float *y)
{
    if (!codes || !y || (m != 4 && m != 8))
        return 0;
    for (size_t row = 0; row < n; row++, y += m) {
        unsigned first = codes[row] % (2 * m);
        unsigned second = refine ? codes[row] / (2 * m) : first;
        if (second >= 2 * m || (!refine && codes[row] != first) ||
            (first != second && first / 2 == second / 2))
            return 0;
        for (unsigned i = 0; i < m; i++)
            y[i] = 0;
        y[first / 2] = (first & 1 ? -1 : 1) * (first == second ? 1.f : .8f);
        if (first != second)
            y[second / 2] = second & 1 ? -.6f : .6f;
    }
    return 1;
}

/* One KV row is three heads of 64 consecutive channels. For the
 * transformed formats the caller can supply a shared 192-vector bias.
 * Its entries must be fixed before encoding the first row. */
enum { AXIS8, COVER, CUBE16, PARITY16, OCT_CROWN16, D4_24, E8_240 };
enum { RAW, HAD64, GT192 };
enum { CHANNELS = 192 };

/* Magnitudes by codebook and sign parity (even, odd). Parity uses
 * (1 +/- t)/(2 sqrt(1+t^2)), t = sqrt(5)-2. The crown uses 1/sqrt(2),
 * 1-1/sqrt(2) and sqrt((sqrt(2)-1)/2). Bit i negates coordinate i. */
static const float magnitude[3][2][4] = {
    {{.5f, .5f, .5f, .5f}, {.5f, .5f, .5f, .5f}},
    {{.601500955f, .601500955f, .371748034f, .371748034f},
     {.371748034f, .371748034f, .601500955f, .601500955f}},
    {{.292893219f, .455089861f, .707106781f, .455089861f},
     {.707106781f, .455089861f, .292893219f, .455089861f}}
};

static unsigned parity8(unsigned code)
{
    code ^= code >> 4;
    code ^= code >> 2;
    return (code ^ (code >> 1)) & 1;
}

/* At fixed parity the optimal signs agree with x, except that when
 * parity is wrong we must flip the least costly coordinate. Compare
 * these two candidates, preferring unchanged signs at a tie. */
static unsigned nibble(const float *x, int method)
{
    unsigned signs = 0;
    for (unsigned j = 0; j < 4; j++)
        signs |= (unsigned)!!signbit(x[j]) << j;
    unsigned p = parity8(signs);
    const float *same = magnitude[method - CUBE16][p];
    const float *other = magnitude[method - CUBE16][p ^ 1];
    float cost[4], score = 0, alt = 0;
    for (unsigned j = 0; j < 4; j++) {
        score += same[j] * fabsf(x[j]);
        cost[j] = other[j] * fabsf(x[j]);
        alt += cost[j];
    }
    /* The first minimum wins ties. Bitwise tests avoid a branch on
     * the two competing pairs of costs. */
    unsigned right = ((cost[2] < cost[0]) & (cost[2] < cost[1]))
                   | ((cost[3] < cost[0]) & (cost[3] < cost[1]));
    unsigned flip = (1 - right) * (cost[1] < cost[0])
                  + right * (2 + (cost[3] < cost[2]));
    return signs ^ ((unsigned)(alt - 2 * cost[flip] > score) << flip);
}

static void unpack_nibble(unsigned code, int method, float *y)
{
    const float *w = magnitude[method - CUBE16][parity8(code)];
    for (unsigned j = 0; j < 4; j++)
        y[j] = w[j] * (1 - 2 * (int)((code >> j) & 1));
}

/* D roots use the two largest absolute entries. Number coordinate
 * pairs lexicographically, storing the signs in the low two bits.
 * E8 adds the half roots with even sign parity (last sign inferred). */
static unsigned root_code(const float *x, unsigned m)
{
    unsigned i = 0, j = 1;
    if (fabsf(x[1]) > fabsf(x[0])) {
        i = 1;
        j = 0;
    }
    for (unsigned k = 2; k < m; k++) {
        if (fabsf(x[k]) > fabsf(x[i])) {
            j = i;
            i = k;
        } else if (fabsf(x[k]) > fabsf(x[j])) {
            j = k;
        }
    }
    if (m == 8) {
        unsigned signs = 0, least = 0;
        float sum = 0;
        for (unsigned k = 0; k < 8; k++) {
            signs |= (unsigned)!!signbit(x[k]) << k;
            sum += fabsf(x[k]);
            if (fabsf(x[k]) < fabsf(x[least]))
                least = k;
        }
        unsigned odd = parity8(signs);
        if (sum - 2 * odd * fabsf(x[least]) > 2 * (fabsf(x[i]) + fabsf(x[j])))
            return 112 + ((signs ^ (odd << least)) & 127);
    }
    if (i > j) {
        unsigned tmp = i;
        i = j;
        j = tmp;
    }
    unsigned pair = i * (2 * m - i - 1) / 2 + (j - i - 1);
    return 4 * pair + 2 * (x[i] < 0) + (x[j] < 0);
}

static void unpack_root(unsigned code, unsigned m, float *y)
{
    if (code >= 112) {
        unsigned signs = code - 112;
        signs |= parity8(signs) << 7;
        for (unsigned k = 0; k < 8; k++)
            y[k] = (signs >> k) & 1 ? -.353553391f : .353553391f;
        return;
    }
    unsigned pair = code >> 2, i = 0;
    while (pair >= m - i - 1) {
        pair -= m - i - 1;
        i++;
    }
    for (unsigned k = 0; k < m; k++)
        y[k] = 0;
    y[i] = code & 2 ? -.707106781f : .707106781f;
    y[i + 1 + pair] = code & 1 ? -.707106781f : .707106781f;
}

/* The normalized Sylvester transform and the symmetric three-head
 * transform commute and are involutions. The same routine inverts. */
static void transform_row(float *x, int transform)
{
    if (transform == RAW)
        return;
    for (unsigned stride = 1; stride < 64; stride *= 2)
        for (unsigned base = 0; base < CHANNELS; base += 2 * stride)
            for (unsigned i = base; i < base + stride; i++) {
                float a = x[i], b = x[i + stride];
                x[i] = a + b;
                x[i + stride] = a - b;
            }
    for (unsigned i = 0; i < CHANNELS; i++)
        x[i] *= .125f;
    if (transform == GT192) {
        /* H3 = 2J/3 - reverse, where J has all entries one. */
        for (unsigned i = 0; i < 64; i++) {
            float a = x[i], b = x[i + 64], c = x[i + 128];
            float mean2 = (2.f / 3.f) * (a + b + c);
            x[i] = mean2 - c;
            x[i + 64] = mean2 - b;
            x[i + 128] = mean2 - a;
        }
    }
}

/* Each stream starts at a byte boundary, least significant bits first.
 * It contains 48 (or 24) equal-width fields, so no padding is needed. */
static void pack(const uint16_t *fields, unsigned count, unsigned width,
                 uint8_t *out)
{
    uint32_t acc = 0;
    unsigned bits = 0;
    for (unsigned i = 0; i < count; i++) {
        acc |= (uint32_t)fields[i] << bits;
        bits += width;
        while (bits >= 8) {
            *out++ = (uint8_t)acc;
            acc >>= 8;
            bits -= 8;
        }
    }
}

static void unpack(const uint8_t *in, unsigned count, unsigned width,
                   uint16_t *fields)
{
    uint32_t acc = 0;
    unsigned bits = 0;
    for (unsigned i = 0; i < count; i++) {
        while (bits < width) {
            acc |= (uint32_t)*in++ << bits;
            bits += 8;
        }
        fields[i] = (uint16_t)(acc & ((UINT32_C(1) << width) - 1));
        bits -= width;
        acc >>= width;
    }
}

/* Unsigned E5, bias 15, subnormals and all exponents finite. Use
 * nearest-even in the default rounding mode, rejecting overflow. */
static unsigned encode_norm(float x, unsigned frac)
{
    int exponent;
    frexpf(fmaxf(x, 0x1p-14f), &exponent);
    exponent--;
    return ((unsigned)(exponent + 14) << frac)
        + (unsigned)lrintf(ldexpf(x, (int)frac - exponent));
}

static float decode_norm(unsigned word, unsigned frac)
{
    int exponent = (int)(word >> frac) - 15;
    if (exponent < -14)
        exponent = -14;
    unsigned digits = word - ((unsigned)(exponent + 14) << frac);
    return ldexpf((float)digits, exponent - (int)frac);
}

static int valid_layout(size_t rows, int method, int transform, int bits_per4)
{
    return rows <= SIZE_MAX / (CHANNELS * sizeof(float))
        && method >= AXIS8 && method <= E8_240
        && transform >= RAW && transform <= GT192
        && (bits_per4 == 12 || (bits_per4 == 9 && method <= OCT_CROWN16));
}

static const unsigned direction_bits[] = {3, 3, 4, 4, 4, 5, 8};

/* Input and output buffers must be disjoint. Each row costs 54 bytes
 * at 9 bits per four coordinates, or 72 at 12. Direction bytes come
 * first. Nibbles store the earlier block in the low four bits. */
int kv_encode(const float *x, size_t rows, int method, int transform,
              int bits_per4, const float *bias, uint8_t *packed)
{
    if (!x || !packed || !valid_layout(rows, method, transform, bits_per4))
        return 0;
    unsigned m = method == E8_240 ? 8 : 4, n = CHANNELS / m;
    unsigned width = direction_bits[method], norm_bits = bits_per4 * m / 4 - width;
    for (size_t row = 0; row < rows; row++, x += CHANNELS, packed += 6 * bits_per4) {
        float z[CHANNELS];
        uint16_t fields[CHANNELS / 4];
        for (unsigned j = 0; j < CHANNELS; j++)
            z[j] = x[j] - (bias ? bias[j] : 0);
        transform_row(z, transform);
        for (unsigned i = 0; i < n; i++) {
            float sum = 0;
            for (unsigned j = i*m; j < (i+1)*m; j++)
                sum += z[j] * z[j];
            if (!(sum < 0x1p34f))
                return 0;
            unsigned word = encode_norm(sqrtf(sum), norm_bits - 5);
            if (word >= (1u << norm_bits))
                return 0;
            fields[i] = (uint16_t)word;
        }
        pack(fields, n, norm_bits, packed + n * width / 8);
        if (width == 4) {
            for (unsigned i = 0; i < n; i += 2)
                packed[i/2] = (uint8_t)(nibble(z + 4*i, method)
                                    | (nibble(z + 4*i + 4, method) << 4));
        } else {
            for (unsigned i = 0; i < n; i++) {
                unsigned id = method <= COVER ? select_axis(z + 4*i, 4, method)
                                              : root_code(z + i*m, m);
                if (id >= (1u << width))
                    return 0;
                fields[i] = (uint16_t)id;
            }
            pack(fields, n, width, packed);
        }
    }
    return 1;
}

int kv_decode(const uint8_t *packed, size_t rows, int method, int transform,
              int bits_per4, const float *bias, float *out)
{
    if (!packed || !out || !valid_layout(rows, method, transform, bits_per4))
        return 0;
    unsigned m = method == E8_240 ? 8 : 4, n = CHANNELS / m;
    unsigned width = direction_bits[method], norm_bits = bits_per4 * m / 4 - width;
    for (size_t row = 0; row < rows; row++, out += CHANNELS, packed += 6 * bits_per4) {
        uint16_t fields[CHANNELS / 4];
        if (width == 4) {
            for (unsigned i = 0; i < n; i += 2) {
                unpack_nibble(packed[i/2] & 15, method, out + 4*i);
                unpack_nibble(packed[i/2] >> 4, method, out + 4*i + 4);
            }
        } else {
            unpack(packed, n, width, fields);
            for (unsigned i = 0; i < n; i++) {
                unsigned id = fields[i];
                float *y = out + i*m;
                if (method <= COVER) {
                    for (unsigned j = 0; j < 4; j++)
                        y[j] = 0;
                    y[id >> 1] = id & 1 ? -1 : 1;
                } else {
                    if (id >= (m == 4 ? 24u : 240u))
                        return 0;
                    unpack_root(id, m, y);
                }
            }
        }
        unpack(packed + n * width / 8, n, norm_bits, fields);
        for (unsigned i = 0; i < n; i++) {
            float scale = decode_norm(fields[i], norm_bits - 5);
            for (unsigned j = i*m; j < (i+1)*m; j++)
                out[j] *= scale;
        }
        transform_row(out, transform);
        if (bias)
            for (unsigned j = 0; j < CHANNELS; j++)
                out[j] += bias[j];
    }
    return 1;
}

#ifdef TEST_QUANT
#include <stdio.h>
#include <string.h>

#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "codec test failed on line %d: %s\n", __LINE__, #expr); \
    return 1; \
} } while (0)

static int test_packets(void)
{
    float x[2 * CHANNELS], y[2 * CHANNELS], bias[CHANNELS];
    uint8_t buf[2 * 72 + 1];
    for (unsigned i = 0; i < CHANNELS; i++)
        bias[i] = (float)(i % 7) / 8;
    for (unsigned i = 0; i < 2 * CHANNELS; i++)
        x[i] = ((int)(i * 37 % 71) - 35) / 16.f;

    /* Every norm bit pattern must be canonical, including subnormals. */
    for (unsigned frac = 0; frac <= 11; frac++)
        for (unsigned w = 0; w < (32u << frac); w++)
            CHECK(encode_norm(decode_norm(w, frac), frac) == w);

    for (int tr = RAW; tr <= GT192; tr++) {
        memcpy(y, x, sizeof(x));
        transform_row(y, tr);
        transform_row(y, tr);
        for (unsigned j = 0; j < CHANNELS; j++)
            CHECK(fabsf(y[j] - x[j]) < 1e-5f);
        for (int bits = 9; bits <= 12; bits += 3)
            for (int method = AXIS8; method <= E8_240; method++) {
                if (bits == 9 && method >= D4_24)
                    continue;
                memset(buf, 0xad, sizeof(buf));
                CHECK(kv_encode(x, 2, method, tr, bits, bias, buf));
                CHECK(buf[12*bits] == 0xad);
                CHECK(kv_decode(buf, 2, method, tr, bits, bias, y));
                for (unsigned row = 0; row < 2; row++) {
                    float target[CHANNELS], *decoded = y + CHANNELS*row;
                    for (unsigned j = 0; j < CHANNELS; j++) {
                        target[j] = x[CHANNELS*row + j] - bias[j];
                        decoded[j] -= bias[j];
                    }
                    transform_row(target, tr);
                    transform_row(decoded, tr);
                    unsigned m = method == E8_240 ? 8 : 4;
                    unsigned frac = bits * m / 4 - direction_bits[method] - 5;
                    for (unsigned i = 0; i < CHANNELS; i += m) {
                        float a = 0, b = 0, dot = 0;
                        for (unsigned j = i; j < i + m; j++) {
                            a += target[j] * target[j];
                            b += decoded[j] * decoded[j];
                            dot += target[j] * decoded[j];
                        }
                        float norm = decode_norm(encode_norm(sqrtf(a), frac), frac);
                        CHECK(fabsf(sqrtf(b) - norm) < 1e-5f && dot >= -1e-6f);
                    }
                }
            }
    }

    /* Exercise all possible packed direction bytes at both rates. */
    for (int method = CUBE16; method <= OCT_CROWN16; method++)
        for (unsigned byte = 0; byte < 256; byte++) {
            for (unsigned i = 0; i < CHANNELS; i += 8) {
                unpack_nibble(byte & 15, method, x + i);
                unpack_nibble(byte >> 4, method, x + i + 4);
            }
            for (int bits = 9; bits <= 12; bits += 3) {
                CHECK(kv_encode(x, 1, method, RAW, bits, NULL, buf));
                for (unsigned i = 0; i < 24; i++)
                    CHECK(buf[i] == byte);
                CHECK(kv_decode(buf, 1, method, RAW, bits, NULL, y));
                CHECK(memcmp(x, y, CHANNELS * sizeof(float)) == 0);
            }
        }

    /* Compare constant-time sign correction with full dot-product search. */
    for (int method = CUBE16; method <= E8_240; method++) {
        unsigned count = method == E8_240 ? 240 : method == D4_24 ? 24 : 16;
        unsigned m = method == E8_240 ? 8 : 4;
        float book[240][8];
        for (unsigned k = 0; k < count; k++) {
            if (count == 16) {
                unpack_nibble(k, method, book[k]);
                CHECK(nibble(book[k], method) == k);
            } else {
                unpack_root(k, m, book[k]);
                CHECK(root_code(book[k], m) == k);
            }
        }
        uint32_t seed = 123;
        for (unsigned trial = 0; trial < 4096; trial++) {
            for (unsigned j = 0; j < m; j++) {
                seed = seed * UINT32_C(1664525) + UINT32_C(1013904223);
                x[j] = ((int)(seed >> 27) - 16) / 16.f;
            }
            unsigned id = count == 16 ? nibble(x, method) : root_code(x, m);
            CHECK(id < count);
            for (unsigned k = 0; k < count; k++) {
                double diff = 0;
                for (unsigned j = 0; j < m; j++)
                    diff += (book[k][j] - book[id][j]) * x[j];
                CHECK(diff < 1e-6);
            }
        }
    }
    memset(buf, 0xff, sizeof(buf));
    CHECK(!kv_decode(buf, 1, D4_24, RAW, 12, NULL, y));
    CHECK(!kv_decode(buf, 1, E8_240, RAW, 12, NULL, y));
    CHECK(!kv_encode(x, 1, D4_24, HAD64, 9, NULL, buf));
    CHECK(!kv_encode(x, 1, PARITY16, RAW, 8, NULL, buf));
    CHECK(!kv_decode(buf, 1, -1, RAW, 9, NULL, y));
    x[0] = NAN;
    CHECK(!kv_encode(x, 1, CUBE16, RAW, 9, NULL, buf));
    x[0] = 0x1p17f;
    CHECK(!kv_encode(x, 1, CUBE16, RAW, 9, NULL, buf));
    return 0;
}

static int test_cells(void)
{
    const double tau = 1292.0 / 5473.0;
    unsigned count = 0;
    for (unsigned mask = 0; mask < 16; mask++) {
        int s[4], parity = 1;
        for (unsigned t = 0; t < 4; t++) {
            s[t] = (mask >> t) & 1 ? -1 : 1;
            parity *= s[t];
        }
        int e[4] = {parity, parity, -parity, -parity};
        double w[4];
        for (unsigned t = 0; t < 4; t++)
            w[t] = 1.0 + tau * e[t];
        for (unsigned k = 0; k < 4; k++) {
            double b[4] = {1.0, 1.0, 1.0, 1.0};
            double p[4] = {1.0, 1.0, 1.0, 1.0};
            b[k] = e[k] > 0 ? 0.72 : 0.32;
            b[k ^ 1u] = e[k] > 0 ? 1.48 : 0.68 + tau;
            p[k] = 0.06 * e[k];
            p[k ^ 1u] = 1.25;
            for (unsigned i = 0; i < 4; i++) {
                if (i == k)
                    continue;
                for (unsigned j = i + 1; j < 4; j++) {
                    if (j == k)
                        continue;
                    unsigned pair[2] = {i, j};
                    for (unsigned idx = 0; idx < 2; idx++) {
                        unsigned winner = pair[idx];
                        double r[4] = {0.0, 0.0, 0.0, 0.0};
                        r[i] = 1.0;
                        r[j] = 1.0;
                        r[winner] += 0.5;
                        for (int half = 0; half < 2; half++) {
                            float v4[4], v8l[8], v8r[8];
                            for (unsigned t = 0; t < 4; t++) {
                                double inside = half == 0 ? w[t] + 2.0 * b[t] + r[t]
                                                          : b[t] + 10.0 * p[t] + r[t];
                                v4[t] = (float)(inside * s[t]);
                                v8l[t] = v4[t];
                                v8l[t + 4] = 0.5f * v4[t];
                                v8r[t] = 0.5f * v4[t];
                                v8r[t + 4] = v4[t];
                            }
                            uint8_t want = (uint8_t)(2 * winner + (s[winner] < 0));
                            uint8_t got = 255;
                            CHECK(antipodal_encode(v4, 1, 4, 1, 0, &got));
                            CHECK(got == want);
                            CHECK(antipodal_encode(v8l, 1, 8, 1, 0, &got));
                            CHECK(got == want);
                            CHECK(antipodal_encode(v8r, 1, 8, 1, 0, &got));
                            CHECK(got == (uint8_t)(want + 8));
                            count++;
                        }
                    }
                }
            }
        }
    }
    CHECK(count == 768);
    return 0;
}

int main(void)
{
    CHECK(test_cells() == 0);
    uint32_t state = 1;
    for (unsigned m = 4; m <= 8; m += 4)
        for (int refine = 0; refine <= 1; refine++)
            for (int deformed = 0; deformed <= 1; deformed++)
                for (int t = 0; t < 5000; t++) {
                    float x[16], y[16];
                    uint8_t code[2];
                    for (unsigned i = 0; i < m; i++) {
                        state = state * UINT32_C(1664525) + UINT32_C(1013904223);
                        x[i] = t < 16 ? (float)(i == (unsigned)t % m)
                                      : (float)((int)(state >> 27) - 16);
                        x[i + m] = -x[i];
                    }
                    if (!antipodal_encode(x, 2, m, deformed, refine, code) ||
                        !antipodal_decode(code, 2, m, refine, y))
                        return 1;
                    double norm = 0, dot = 0;
                    for (unsigned i = 0; i < m; i++) {
                        if (y[i] != -y[i + m])
                            return 1;
                        norm += y[i] * y[i];
                        dot += x[i] * y[i];
                    }
                    if (fabs(1 - norm) > 1e-6 || dot <= 0)
                        return 1;
                }
    CHECK(test_packets() == 0);
    puts("antipodal round trips and packed KV codec checks passed");
    return 0;
}
#endif
