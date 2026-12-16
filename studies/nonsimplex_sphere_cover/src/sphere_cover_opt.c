/* Candidate search only. Independent exact checks live in verify_exact_q.py
   and odd.py. Sign masks mark negative coordinates, support masks nonzeros. */
#include <errno.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

enum { D = 8, N = 1 << D };
typedef struct { double x[D]; } Vec;
typedef struct { double t, z, h; } Shape;
typedef struct { Vec g[8]; int size; } Cone;

static int weight(int s)
{
    int count = 0;
    for (; s; s &= s - 1)
        ++count;
    return count;
}

static int sign_at(int s, int i) { return 1 - 2 * ((s >> i) & 1); }
static int parity(int s) { return 1 - 2 * (weight(s) & 1); }

/* Fixed length and zero padding keep the arithmetic suitable for SLP. */
static double dot(Vec a, Vec b)
{
    double sum = 0;
    for (int i = 0; i < D; ++i)
        sum += a.x[i] * b.x[i];
    return sum;
}

static Vec add(Vec a, double factor, Vec b)
{
    for (int i = 0; i < D; ++i)
        a.x[i] += factor * b.x[i];
    return a;
}

static Vec unit(Vec a)
{
    double norm = sqrt(dot(a, a));
    return add((Vec){{0}}, norm ? 1 / norm : 0, a);
}

/* Sign conjugation moves the shared colour to +e_0 and the first orthant
   to positive. ep is the original product of signs times eta at that colour. */
static Cone cube4(Shape p, int ep, int signs)
{
    Cone a = {.size = 8};
    ep *= parity(signs);
    for (int j = 0; j < 4; ++j) {
        int s = sign_at(signs, j), d = j < 2 ? ep : -ep;
        a.g[0].x[j] = s * (1 + p.t * d);
        for (int k = 1; k < 4; ++k) {
            a.g[k].x[j] = s * (j == k ? p.h * d : j == (k ^ 1) ? p.z : 1);
            a.g[k+3].x[j] = s * (j == k || j == 0);
        }
    }
    a.g[7].x[0] = 1;
    return a;
}

/* R = +/- (2 vv'/|v|² - I). v=0 selects the sign diagonal instead. */
static double bilinear(const Cone *a, const Cone *b, double c, int signs,
                       Vec v, int polarity)
{
    double den = dot(v, v), slack = INFINITY;
    for (int j = 0; j < b->size; ++j) {
        Vec y = b->g[j];
        if (den) {
            y = add(add(y, -c * polarity, y), 2 * c * polarity * dot(v,y) / den, v);
        } else {
            for (int d = 0; d < 4; ++d)
                y.x[d] *= 1 + c * sign_at(signs, d);
        }
        for (int i = 0; i < a->size; ++i) {
            double q = dot(a->g[i], y);
            if (q < slack)
                slack = q;
        }
    }
    return slack;
}

static double reflected(const Cone *a, const Cone *b, double c, int signs)
{
    if (signs == 14) {
        Vec v = add(a->g[0], 1, b->g[0]);
        return bilinear(a, b, c, signs, v, 1);
    }
    double best = bilinear(a, b, c, signs, (Vec){{0}}, 1);
    if (best >= 0)
        return best;
    /* Search general rational reflection normals, including those outside
       the plane of the full rays. The 4th coordinate varies fastest. */
    for (int n = 1; n <= 4; ++n)
        for (int i = -4; i <= 4; ++i)
            for (int j = -4; j <= 4; ++j)
                for (int k = -4; k <= 4; ++k) {
                    Vec v = {{n,i,j,k}};
                    for (int p = -1; p <= 1; p += 2) {
                        double q = bilinear(a, b, c, signs, v, p);
                        if (q > best)
                            best = q;
                        if (best >= 0)
                            return best;
                    }
                }
    return best;
}

static double pair_c(int m, double t)
{
    return (m - 2.0) * (1 - t*t) / (m * (1 + t*t));
}

static Shape refine(int asymmetric)
{
    double lo = 0, hi = 0.3;
    Shape best = {0,1,0};
    for (int step = 0; step < 44; ++step) {
        double t = (lo + hi) / 2, c = pair_c(4, t);
        /* Smallest admissible z from the tight full/partial test. */
        double z = 2 * ((1-c) + (1+c)*t) / ((1+c) - (1-c)*t);
        Shape p = {t, asymmetric && z > 1 ? z : 1, 0};
        int ok = 1;
        for (int ep = -1; ep <= 1 && ok; ep += 2) {
            Cone a = cube4(p, ep, 0);
            for (int signs = 14; signs >= 0; signs -= 2) {
                Cone b = cube4(p, ep, signs);
                if (reflected(&a, &b, c, signs) < -1e-13) {
                    ok = 0;
                    break;
                }
            }
        }
        if (ok) {
            lo = t;
            best = p;
        } else {
            hi = t;
        }
    }
    return best;
}

/* Approximate projection onto nonnegative spans by coordinate descent.
   Each update minimizes squared residual in one nonnegative coefficient. */
static Vec project(const Cone *a, Vec y)
{
    Vec residual = y;
    double w[8] = {0};
    for (int step = 0; step < 24; ++step) {
        double change = 0;
        for (int j = 0; j < a->size; ++j) {
            double d = dot(residual,a->g[j]);
            if (d < -w[j])
                d = -w[j];
            if (d != 0) {
                residual = add(residual, -d, a->g[j]);
                w[j] += d;
                change += d*d;
            }
        }
        if (change < 1e-18)
            break;
    }
    Vec p = add(y,-1,residual);
    return dot(p,p) < 1e-24 ? (Vec){{0}} : unit(p);
}

static double adverse(Cone a, Cone b)
{
    for (int i = 0; i < a.size; ++i)
        a.g[i] = unit(a.g[i]);
    for (int i = 0; i < b.size; ++i)
        b.g[i] = unit(b.g[i]);
    double worst = 0;
    for (int j = 0; j < b.size; ++j) {
        Vec y = b.g[j];
        double prev = 0;
        for (int k = 0; k < 16; ++k) {
            Vec x = project(&a, add((Vec){{0}},-1,y));
            y = project(&b, add((Vec){{0}},-1,x));
            double score = -dot(x,y);
            if (score > worst)
                worst = score;
            if (score <= prev + 1e-10)
                break;
            prev = score;
        }
    }
    return worst;
}

static double shifted(Shape p)
{
    double worst = 0;
    for (int ep = -1; ep <= 1; ep += 2) {
        Cone a = cube4(p, ep, 0);
        for (int signs = 0; signs < 16; signs += 2) {
            if (sign_at(signs,2) > sign_at(signs,3))
                continue;
            double score = adverse(a, cube4(p,ep,signs));
            if (score > worst)
                worst = score;
        }
    }
    return worst;
}

static Shape pattern_search(void)
{
    Shape p = {0.24,1.28,0.05};
    double best = shifted(p);
    for (double step = 0.01; step > 0.000001; step *= 0.5) {
        Shape centre = p;
        for (int i = -1; i <= 1; ++i)
            for (int j = -1; j <= 1; ++j)
                for (int k = -1; k <= 1; ++k) {
                    Shape q = {centre.t+i*step, centre.z+j*step, centre.h+k*step};
                    double score = shifted(q);
                    if (score < best) {
                        p = q;
                        best = score;
                    }
                }
    }
    return p;
}

/* The 24-cell normal cone at e_i+e_j has the two axial rays and
   (e_i+e_j +/- e_k +/- e_l). Sign changes give every D4 root. */
static Cone d4(int i, int j, int signs)
{
    Cone a = {.size = 6};
    a.g[0].x[i] = sign_at(signs,i);
    a.g[1].x[j] = sign_at(signs,j);
    for (int k = 0; k < 4; ++k) {
        int free_bit = 0;
        for (int d = 0; d < 4; ++d)
            a.g[k+2].x[d] = d == i || d == j ?
                sign_at(signs,d) : sign_at(k, free_bit++);
    }
    return a;
}

static void triangles(void)
{
    /* One signed triangle per omitted coordinate. Quotient the global
       sign of each triangle and keep only partitions into 24 roots. */
    int count = 0;
    double best = INFINITY;
    for (int mask = 0; mask < 256; ++mask) {
        Cone parts[4][3];
        int used = 0;
        for (int skip = 0; skip < 4; ++skip) {
            int bits = mask >> (2*skip), signs = 0, col = 0, k = 0;
            for (int i = 0; i < 4; ++i)
                if (i != skip && col++ > 0)
                    signs |= ((bits >> (col-2)) & 1) << i;
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < i; ++j)
                    if (i != skip && j != skip) {
                        int root = i*(i-1)/2 + j;
                        int opposite = sign_at(signs,i) != sign_at(signs,j);
                        used |= 1 << (2*root + opposite);
                        parts[skip][k++] = d4(i,j,signs);
                    }
        }
        if (used != 4095)
            continue;
        ++count;
        double worst = 0;
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 3; ++j)
                for (int k = 0; k <= j; ++k)
                    worst = fmax(worst, adverse(parts[i][j], parts[i][k]));
        best = fmin(best, worst);
    }
    printf("  \"d4\": {\"partitions\": %d, \"estimated_C\": %.10f},\n", count, best);
}

/* Look for obstructions on the six broken edges, from the full ray
   via a bridge to each three-coordinate ray. Both orderings are visited. */
static double bridge_score(Shape p)
{
    double worst = 0;
    for (int ep = -1; ep <= 1; ep += 2)
        for (int s = 0; s < 16; s += 2) {
            Cone cones[2] = {cube4(p,ep,0),cube4(p,ep,s)};
            for (int i = 0; i < 2; ++i) {
                int signs = i ? s : 0;
                for (int j = 1; j <= 3; ++j) {
                    int high = ep * parity(signs) * (j == 1 ? 1 : -1) > 0;
                    Vec w = {{1,1,1,1}};
                    w.x[j] = high ? 0.72 : 0.32;
                    w.x[j^1] = high ? 1.48 : 0.68 + p.t;
                    for (int d = 0; d < 4; ++d)
                        w.x[d] *= sign_at(signs,d);
                    cones[i].g[3+j] = w;
                }
                for (int j = 0; j < 7; ++j)
                    cones[i].g[j] = unit(cones[i].g[j]);
            }
            for (int j = 1; j <= 3; ++j)
                for (int i = 0; i <= j; i += j) {
                    Vec x = cones[1].g[i], y = cones[1].g[3+j];
                    double r = dot(x,y);
                    for (int k = 0; k < 7; ++k) {
                        double u = -dot(cones[0].g[k],x), v = -dot(cones[0].g[k],y);
                        double score = fmax(u,v);
                        if (u > r*v && v > r*u)
                            score = sqrt((u*u+v*v-2*r*u*v)/(1-r*r));
                        worst = fmax(worst,score);
                    }
                }
        }
    return worst;
}

enum family { PARITY, WALSH, HAMMING, RM_SHIFT };

/* A syndrome for the length-eight extended Hamming code, RM(1,3).
   A complement has the same syndrome. Nonzero Walsh rows are balanced. */
static int direction(enum family code, int m, int s, int i)
{
    int row = 0, phase = parity(s & ((1 << (m & ~1)) - 1));
    if (code == PARITY)
        return phase * (i < m/2 ? 1 : i < 2*(m/2) ? -1 : 0);
    if (code == WALSH)
        return parity(s & 0x55) * parity(3 & i);
    if (code == RM_SHIFT)
        s ^= 0x04;
    for (int j = 0; j < 8; ++j)
        if (s & (1 << j))
            row ^= j;
    return parity(s) * parity((row ? row : 1) & i);
}

/* Interior ray of every nonempty proper face. Recursively subtract its
   maximal multiple and repeat on the smaller support. The nested fan
   allows larger weights on minority coordinates at each depth. */
static Vec partial(int m, int support, double delta)
{
    Vec p = {{0}};
    int imbalance = 0, level = m - weight(support);
    for (int i = 0; i < m; ++i)
        if (support & (1 << i))
            imbalance += direction(PARITY,m,0,i);
    for (int i = 0; i < m; ++i)
        if (support & (1 << i)) {
            int minority = imbalance * direction(PARITY,m,0,i) < 0;
            p.x[i] = 1 + (minority ? delta / level : 0);
        }
    return unit(p);
}

/* Necessary ray tests. A sign-conjugated partial has fixed magnitudes.
   In any shared colour its worst partner disagrees everywhere else. */
static double ray_score(int m, enum family code, double t, double delta)
{
    int n = 1 << m;
    Vec w[N], p[N];
    double worst = 0;
    for (int s = 0; s < n; ++s) {
        Vec v = {{0}};
        for (int i = 0; i < m; ++i)
            v.x[i] = sign_at(s,i) * (1 + t * direction(code,m,s,i));
        w[s] = unit(v);
        if (s && s < n-1)
            p[s] = partial(m,s,delta);
        for (int r = 0; r < s; ++r)
            if ((s ^ r) != n-1)
                worst = fmax(worst,-dot(w[s],w[r]));
    }
    for (int i = 0; i < m; ++i)
        for (int a = 1; a < n-1; ++a) {
            if (!(a & (1 << i)))
                continue;
            Vec x = p[a];
            x.x[i] *= -1;
            for (int b = 1; b <= a; ++b)
                if (b & (1 << i))
                    worst = fmax(worst,dot(x,p[b]));
            for (int s = 0; s < n; ++s) {
                Vec y = w[s];
                for (int j = 0; j < m; ++j)
                    y.x[j] = fabs(y.x[j]);
                worst = fmax(worst,dot(x,y));
            }
        }
    return worst;
}

/* In the balanced parity family, opposite orthants reduce by symmetry to
   one pair. Measure both mixed and partial bilinear slack on unit rays. */
static double opposite(int m, double t, double delta)
{
    int n = (1 << m) - 1;
    Vec a[N], b[N], v = {{0}}, x = {{0}}, y = {{0}};
    double c = pair_c(m,t), least = INFINITY;
    for (int j = 0; j < m; ++j) {
        int eta = direction(PARITY,m,0,j);
        x.x[j] = 1 + t*eta;
        y.x[j] = (j ? -1 : 1) * (1 - t*eta);
    }
    v = unit(add(x,1,y));
    a[n] = unit(x);
    b[n] = unit(y);
    for (int s = 1; s < n; s += 2) {
        a[s] = b[s] = partial(m,s,delta);
        for (int j = 1; j < m; ++j)
            b[s].x[j] *= -1;
    }
    for (int s = 1; s <= n; s += 2) {
        Vec row = add(add((Vec){{0}},1-c,a[s]), 2*c*dot(v,a[s]), v);
        for (int r = 1; r <= n; r += 2)
            if (s != n || r != n)
                least = fmin(least, dot(row,b[r]));
    }
    return least;
}

static void higher(void)
{
    const char *name[] = {"parity","walsh","hamming","rm_shift"};
    printf("  \"necessary_ray_tests\": [\n");
    for (int m = 5; m <= 8; ++m)
        for (int code = PARITY; code <= (m == 8 ? RM_SHIFT : PARITY); ++code) {
            double best = INFINITY, tau = 0, delta = 0;
            for (int i = 1; i <= 12; ++i)
                for (int j = 0; j <= 6; ++j) {
                    double c = ray_score(m,code,i/48.0,j/20.0);
                    if (c < best) {
                        best = c;
                        tau = i/48.0;
                        delta = j/20.0;
                    }
                }
            printf("    {\"m\": %d, \"family\": \"%s\", \"tau\": %.8f, "
                   "\"delta\": %.2f, \"ray_C\": %.10f}%s\n",
                   m, name[code], tau, delta, best, code == RM_SHIFT ? "" : ",");
        }
    printf("  ],\n  \"opposite_parity_screen\": [\n");
    for (int m = 6; m <= 8; m += 2) {
        int last = 0;
        double delta = 0;
        for (int i = 1; i <= 64; ++i)
            for (int j = 0; j <= 30; ++j)
                if (opposite(m,i/256.0,j/100.0) >= 0) {
                    last = i;
                    delta = j/100.0;
                    break;
                }
        printf("    {\"m\": %d, \"tau\": %.8f, \"delta\": %.2f, "
               "\"unweighted_slack_at_eighth\": %.10f}%s\n",
               m, last/256.0, delta, opposite(m,0.125,0), m == 8 ? "" : ",");
    }
    printf("  ],\n");
}

/* Group all flags with the same omitted coordinate and segment.
   Two endpoints and 1+4+6+4 smaller supports give 17 generators. */
enum { GROUP = 17, MAX_AXES = 128 };
typedef struct { Vec g[GROUP]; } Group;
typedef struct { int h, z; } Knot;
typedef struct {
    int p, q, scale, segments;
    Knot plus[2], minus[2], shared;
} Split;

static Group group6(const Split *u, double z4, int phase, int signs, int k, int segment)
{
    Group a = {0};
    int e = phase * parity(signs) * (k < 3 ? 1 : -1);
    for (int i = 0; i < 2; i++) {
        int r = segment + i;
        Knot b;
        int scale = u->scale;
        if (r == 0) {
            /* Use the other group as unit throughout the path. */
            scale = u->q - e*u->p;
            b = (Knot){u->q + e*u->p, u->q + e*u->p};
        } else if (r == u->segments) {
            b = (Knot){e*u->shared.h, u->shared.z};
        } else {
            b = (e > 0 ? u->plus : u->minus)[r-1];
        }
        for (int j = 0; j < 6; j++) {
            int entry = j == k ? b.h : j/3 == k/3 ? b.z : scale;
            a.g[i].x[j] = sign_at(signs,j) * (double)entry / scale;
        }
    }
    int n = 2;
    for (int s = 1; s < 64; s += 2) {
        int count = weight(s);
        if (count > 4 || (s & (1 << k)))
            continue;
        int balance = weight(s & 7) - weight(s >> 3);
        for (int j = 0; j < 6; j++)
            if (s & (1 << j)) {
                int minority = (j < 3 ? balance : -balance) < 0;
                a.g[n].x[j] = sign_at(signs,j) * (count == 4 && minority ? z4 : 1);
            }
        n++;
    }
    return a;
}

static int passes6(const Group *a, const Group *b, double c, Vec v)
{
    double f = 2*c/dot(v,v);
    for (int i = 0; i < GROUP; i++) {
        Vec x = a->g[i];
        Vec row = add(add(x,-c,x),f*dot(x,v),v);
        for (int j = 0; j < GROUP; j++)
            if (dot(row,b->g[j]) < -1e-12)
                return 0;
    }
    return 1;
}

/* Find an axis in the chart v_0 = 1 using central ellipsoid cuts.
   We restrict to positive projections. For x.y < 0 the feasible side is
   sqrt((v.x)(v.y)) >= |v| sqrt(-(1-C)(x.y)/(2C)). The difference is
   concave, so its gradient at a violation gives a separating half-space.
   A slight inward offset allows rounding. Failure is inconclusive. */
static int find6(const Group *a, const Group *b, double c, Vec *out)
{
    Vec v = {{1}}, shape[6] = {0};
    for (int i = 1; i < 6; i++)
        shape[i].x[i] = 4;
    for (int it = 0; it < 800; it++) {
        double norm = sqrt(dot(v,v)), worst = 0;
        Vec g = {{0}};
        for (int i = 0; i < GROUP; i++) {
            Vec x = a->g[i];
            double dx = dot(x,v);
            for (int j = 0; j < GROUP; j++) {
                Vec y = b->g[j];
                double dy = dot(y,v);
                if (fmin(dx,dy) <= 0) {
                    g = dx < dy ? x : y;
                    worst = -1;
                    break;
                }
                double k = -(1-c)*dot(x,y)/(2*c);
                if (k <= 0)
                    continue;
                double p = sqrt(dx*dy), q = sqrt(k)+1e-8;
                if (p - norm*q < worst) {
                    worst = p - norm*q;
                    g = add(add(add((Vec){{0}},dy/(2*p),x),dx/(2*p),y),-q/norm,v);
                }
            }
        }
        if (!worst) {
            /* Find a short integer direction in the feasible patch. */
            for (int scale = 1; scale <= 10000000; scale = scale < 1000 ? scale+1 : 10*scale) {
                Vec w = {{0}};
                for (int i = 0; i < 6; i++)
                    w.x[i] = round(v.x[i]*scale);
                if (passes6(a,b,c,w)) {
                    *out = w;
                    return 1;
                }
            }
            return 0;
        }
        Vec d = {{0}};
        for (int i = 1; i < 6; i++)
            d.x[i] = dot(shape[i],g);
        double radius = dot(g,d);
        if (!(radius > 1e-28))
            return 0;
        d = add((Vec){{0}},1/sqrt(radius),d);
        v = add(v,1./6,d);
        for (int i = 1; i < 6; i++)
            for (int j = 1; j < 6; j++)
                shape[i].x[j] = (25./24)*(shape[i].x[j] - d.x[i]*d.x[j]/3);
    }
    return 0;
}

/* Relative signs sorted within each group. Two ordered omissions are
   equivalent iff their groups, signs and equality pattern agree. */
static int representative(int s, int k, int l)
{
    for (int j = 1; j < k; j++)
        if (j/3 == k/3 && sign_at(s,j) == sign_at(s,k))
            return 0;
    for (int j = 1; j < l; j++)
        if (l != k && j != k && j/3 == l/3 && sign_at(s,j) == sign_at(s,l))
            return 0;
    return 1;
}

static int search6(Split u, int z_num, int z_den, int report)
{
    double c = pair_c(6,(double)u.p/u.q), z4 = (double)z_num/z_den;
    int p = u.p, q = u.q, count = 0, n = 3;
    Vec axes[MAX_AXES] = {{{1}}, {{q,p,p,-p,-p,-p}}, {{q,-p,-p,p,p,p}}};
    for (int i = 2; i >= 0; i--)
        for (int j = 3; j >= 0; j--) {
            int s = (((1 << i)-1) << 1) | (((1 << j)-1) << 3);
            /* If parity is odd the negative phase is a transposed pair. */
            for (int e = 1; e >= -parity(s); e -= 2)
                for (int k = 1; k < 6; k++)
                    for (int l = 1; l < 6; l++) {
                        if (!representative(s,k,l))
                            continue;
                        for (int r = 0; r < u.segments; r++)
                            for (int t = 0; t < u.segments; t++) {
                                Group a = group6(&u,z4,e,0,k,r);
                                Group b = group6(&u,z4,e,s,l,t);
                                int h = 0;
                                while (h < n && !passes6(&a,&b,c,axes[h]))
                                    h++;
                                if (h == n) {
                                    if (n == MAX_AXES || !find6(&a,&b,c,&axes[n]))
                                        return 0;
                                    n++;
                                }
                                count++;
                            }
                    }
        }
    if (count != 183*u.segments*u.segments)
        return 0;
    if (report) {
        printf("    {\"t\":\"%d/%d\",\"z4\":\"%d/%d\",\"shared\":[%d,%d],\"scale\":%d,"
               "\"orbits\":%d,",p,q,z_num,z_den,u.shared.h,u.shared.z,u.scale,count);
        for (int branch = 0; branch < 2; branch++) {
            printf("\"%s\":[",branch ? "negative" : "positive");
            for (int j = 0; j < u.segments-1; j++) {
                Knot b = branch ? u.minus[j] : u.plus[j];
                printf("%s[%d,%d]",j ? "," : "",b.h,b.z);
            }
            printf("],");
        }
        printf("\"axes\":[");
        for (int i = 0; i < n; i++) {
            printf("%s[",i ? "," : "");
            for (int j = 0; j < 6; j++)
                printf("%s%d",j ? "," : "",(int)axes[i].x[j]);
            printf("]");
        }
        printf("]}");
    }
    return 1;
}

static int split_search(void)
{
    /* Local grid about the optimized paths. Keep the last passing tilt.
       Probe both signs of a displacement and three minority weights. */
    Split one = {5,29,1000,2,{{780,1378}},{{380,843}},{95,1079}};
    Split two = {217,1250,1000000,3,{{815425,1383297},{275288,1161001}},
                 {{414446,824142},{-58232,1062269}},{227966,1139822}};
    const int weights[][2] = {{5,4}, {3,2}, {4,3}};
    printf("  \"split_six\": [\n");
    for (int path = 0; path < 2; path++) {
        Split base = path ? two : one, best = {0};
        int z = 0;
        for (int step = 0; step < 3; step++)
            for (int i = 0; i < 3; i++)
                for (int shift = -1; shift <= 1; shift++) {
                    Split u = base;
                    if (step == 0) {
                        u.p = 1;
                        u.q = 6;
                    } else if (step == 2) {
                        u.p = 3;
                        u.q = 14;
                    }
                    u.shared.h += shift * (u.scale/100);
                    if (search6(u,weights[i][0],weights[i][1],0)) {
                        best = u;
                        z = i;
                    }
                }
        if (!best.q || !search6(best,weights[z][0],weights[z][1],1))
            return 0;
        printf("%s\n",path ? "" : ",");
    }
    printf("  ],\n");
    return 1;
}

/* Direct odd maps. On a chamber sorted within each sign group, the
   sublevel set splits into eight polytopes. Search all their vertices. */
typedef struct { Vec row; double rhs; } Constraint;

static double vertex_norm2(int m, int n, const Constraint *ineq, int mask)
{
    double a[D][D+1];
    int r = 0;
    for (int i = 0; i < n; ++i)
        if (mask & (1 << i)) {
            for (int j = 0; j < m; ++j)
                a[r][j] = ineq[i].row.x[j];
            a[r++][m] = ineq[i].rhs;
        }
    for (int i = 0; i < m; ++i) {
        int k = i;
        for (int j = i+1; j < m; ++j)
            if (fabs(a[j][i]) > fabs(a[k][i]))
                k = j;
        if (fabs(a[k][i]) < 1e-11)
            return 0;
        for (int j = i; j <= m; ++j) {
            double v = a[i][j];
            a[i][j] = a[k][j];
            a[k][j] = v;
        }
        for (int j = i+1; j < m; ++j) {
            double t = a[j][i]/a[i][i];
            for (int l = i; l <= m; ++l)
                a[j][l] -= t * a[i][l];
        }
    }
    Vec x = {{0}};
    for (int i = m-1; i >= 0; --i) {
        for (int j = i+1; j < m; ++j)
            a[i][m] -= a[i][j]*x.x[j];
        x.x[i] = a[i][m]/a[i][i];
    }
    for (int i = 0; i < n; ++i)
        if (dot(x,ineq[i].row) > ineq[i].rhs + 1e-9)
            return 0;
    return dot(x,x);
}

static double odd_score(int m, double t, double a, double b)
{
    double r2 = 0, d2 = 1 + (m-1)*t*t;
    if (2*b > a || a*a + b*b > d2)
        return 0;
    for (int branch = 0; branch < 8; ++branch) {
        Constraint rows[D+4] = {0};
        int n = 2, small = branch & 1 ? m/2 : 0;
        rows[0].row.x[small] = -1;
        rows[1].row.x[small] = 1;
        rows[1].row.x[m/2-small] = -1;
        for (int i = 1; i < m; ++i)
            if (i != m/2) {
                rows[n].row.x[i-1] = 1;
                rows[n++].row.x[i] = -1;
            }
        for (int group = 0; group < 2; ++group) {
            int k = (group+1)*m/2-1, cap = branch & (2 << group);
            rows[n].row.x[k] = a;
            rows[n].row.x[small] = cap ? b : -b;
            rows[n++].rhs = 1;
            if (!cap) {
                for (int j = 0; j < m; ++j)
                    rows[n].row.x[j] = k == j ? 1 : j < m/2 ? t : -t;
                rows[n++].rhs = 1;
            }
        }
        for (int mask = 1; mask < (1 << n); ++mask)
            if (weight(mask) == m)
                r2 = fmax(r2,vertex_norm2(m,n,rows,mask));
    }
    return m / (2*d2*r2);
}

static void odd_search(void)
{
    printf("  \"odd_maps\": [\n");
    for (int m = 4; m <= 8; m += 2) {
        double optimum = 0;
        Shape winner = {0};
        /* At the full ray the cap must reach d²/(1-t). Balance the
           zero-coordinate and full-ray cases then sweep around that a. */
        for (int i = 200; i <= 550; ++i) {
            double t = i/2500., d2 = 1 + (m-1)*t*t;
            double a0 = d2 * sqrt((m-1.0)/(m*(1+t*t)));
            for (int j = -2; j <= 2; ++j) {
                double a = (ceil(1e4*a0)+j*10)/1e4;
                if (a*a >= d2)
                    continue;
                double b = floor(1e4*sqrt(d2-a*a))/1e4;
                double score = odd_score(m,t,a,b);
                if (score > optimum) {
                    optimum = score;
                    winner = (Shape){t,a,b};
                }
            }
        }
        printf("    {\"m\": %d, \"t\": %.4f, \"a\": %.4f, \"b\": %.4f, "
               "\"objective\": %.10f}%s\n",
               m, winner.t, winner.z, winner.h, optimum, m == 8 ? "" : ",");
    }
    printf("  ]\n");
}

int main(int argc, char **argv)
{
    if (argc == 4) {
        double p[3];
        for (int i = 0; i < 3; ++i) {
            char *end;
            errno = 0;
            p[i] = strtod(argv[i+1],&end);
            if (errno || end == argv[i+1] || *end || !isfinite(p[i]) ||
                p[i] <= (i == 2 ? -1 : 0) || p[i] >= (i == 1 ? 3 : 1))
                return EXIT_FAILURE;
        }
        printf("{\"estimated_C\": %.10f}\n", shifted((Shape){p[0],p[1],p[2]}));
        return EXIT_SUCCESS;
    }
    if (argc != 1) {
        fprintf(stderr, "Usage: %s [tau z h]\n",argv[0]);
        return EXIT_FAILURE;
    }
    Shape standard = refine(0), weighted = refine(1), fit = pattern_search();
    Shape bridge = {23184./98209,1.25,0.06};
    printf("{\n  \"standard_tau\": %.12f,\n",standard.t);
    printf("  \"weighted\": {\"tau\": %.12f, \"z\": %.12f},\n",weighted.t,weighted.z);
    printf("  \"shifted\": {\"tau\": %.8f, \"z\": %.8f, \"h\": %.8f, "
           "\"estimated_C\": %.10f},\n",fit.t,fit.z,fit.h,shifted(fit));
    printf("  \"bridge_edge_C\": %.12f,\n",bridge_score(bridge));
    triangles();
    higher();
    if (!split_search())
        return EXIT_FAILURE;
    odd_search();
    puts("}");
    return EXIT_SUCCESS;
}
