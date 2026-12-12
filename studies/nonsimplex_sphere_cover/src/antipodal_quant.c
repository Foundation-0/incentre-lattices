/* Direction codes only.  A code identifies a signed coordinate.  The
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

#ifdef TEST_QUANT
#include <stdio.h>

int main(void)
{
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
    puts("antipodal round trips passed");
    return 0;
}
#endif
