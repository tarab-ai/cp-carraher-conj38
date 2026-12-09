/* check_windows.c -- smallest certifying odd window for D_k = {1, k, k+5}.
 *
 * Written from the paper's definitions alone (Section 3 and Section 4.1):
 *   f_k(L) = largest size of a D_k-free subset of L consecutive integers;
 *   w = k + 6;  the window of length m*w "gives the bound" (certifies
 *   mu(D_k) <= floor(3w/7)/w via Lemma 9) iff f_k(m w) <= m * floor(3w/7).
 * For each k we print f_k(m w) - m floor(3w/7) for m = 1, 2, ..., and the
 * smallest odd m with excess <= 0.
 *
 * Method: exact dynamic programme over positions 0..L-1.  The state is the
 * membership of the last n = k+5 positions (bit 0 = most recent).  Position p
 * may be chosen iff p-1, p-k, p-k-5 are not chosen, i.e. bits 0, k-1, n-1 of
 * the state are 0.  Positions before the window are empty, so the maximum over
 * end states after L steps is f_k(L).  Valid states (no two chosen positions at
 * distance 1 or k inside n consecutive positions) are enumerated and sorted;
 * transitions use binary search.  Integer arithmetic only.
 *
 * Also checks f_k(2w) against Proposition 11 (and, for k = 3 mod 7,
 * f_k(2k+5)) for every k in range.
 *
 * Build: cc -O2 -o check_windows check_windows.c
 * Run:   ./check_windows KMIN KMAX MMAX
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint64_t *S; static size_t ns, cap;
static int N, K;

static void gen(int pos, uint64_t s) {          /* bits 0..pos-1 fixed */
    if (pos == N) {
        if (ns == cap) { cap = cap ? 2 * cap : 1 << 20; S = realloc(S, cap * sizeof *S); }
        S[ns++] = s; return;
    }
    gen(pos + 1, s);                              /* bit pos = 0 */
    /* bit pos = 1: neighbours at distance 1 and k (lower indices) must be 0 */
    if (pos >= 1 && (s >> (pos - 1) & 1)) return;
    if (pos >= K && (s >> (pos - K) & 1)) return;
    gen(pos + 1, s | (1ULL << pos));
}
static int cmp(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y;
}
static size_t idx(uint64_t s) {
    size_t lo = 0, hi = ns;
    while (lo < hi) { size_t m = (lo + hi) / 2; if (S[m] < s) lo = m + 1; else hi = m; }
    if (lo == ns || S[lo] != s) { fprintf(stderr, "state not found\n"); exit(1); }
    return lo;
}

int main(int argc, char **argv) {
    int kmin = atoi(argv[1]), kmax = atoi(argv[2]), mmax = atoi(argv[3]);
    for (K = kmin; K <= kmax; K++) {
        N = K + 5; ns = 0; gen(0, 0);
        qsort(S, ns, sizeof *S, cmp);
        uint64_t mask = (N == 64) ? ~0ULL : ((1ULL << N) - 1);
        uint32_t *t0 = malloc(ns * sizeof *t0), *t1 = malloc(ns * sizeof *t1);
        for (size_t i = 0; i < ns; i++) {
            uint64_t s = S[i];
            t0[i] = idx((s << 1) & mask);
            int ok = !(s & 1) && !(s >> (K - 1) & 1) && !(s >> (N - 1) & 1);
            t1[i] = ok ? (uint32_t)idx(((s << 1) | 1) & mask) : UINT32_MAX;
        }
        int w = K + 6, p = 3 * w / 7, L = mmax * w;
        if (2 * K + 5 > L) L = 2 * K + 5;
        int *v = malloc(ns * sizeof *v), *u = malloc(ns * sizeof *u);
        int *f = calloc(L + 1, sizeof *f);
        for (size_t i = 0; i < ns; i++) v[i] = -1;
        v[idx(0)] = 0;
        for (int l = 1; l <= L; l++) {
            for (size_t i = 0; i < ns; i++) u[i] = -1;
            int best = 0;
            for (size_t i = 0; i < ns; i++) if (v[i] >= 0) {
                if (v[i] > u[t0[i]]) u[t0[i]] = v[i];
                if (t1[i] != UINT32_MAX && v[i] + 1 > u[t1[i]]) u[t1[i]] = v[i] + 1;
            }
            for (size_t i = 0; i < ns; i++) if (u[i] > best) best = u[i];
            f[l] = best; int *tmp = v; v = u; u = tmp;
        }
        printf("k=%d k%%7=%d w=%d floor(3w/7)=%d states=%zu  f(2w)=%d (Prop11 target %d%s)",
               K, K % 7, w, p, ns, f[2 * w], 2 * p, K % 7 == 5 ? ", +1 expected" : "");
        if (K % 7 == 3) printf("  f(2k+5)=%d (target %d)", f[2 * K + 5], 3 * (2 * K + 5) / 7);
        printf("\n  excess f(mw)-m*floor(3w/7):");
        int first_odd = 0;
        for (int m = 1; m <= mmax; m++) {
            int e = f[m * w] - m * p;
            printf(" m=%d:%+d", m, e);
            if (m % 2 == 1 && e <= 0 && !first_odd) first_odd = m;
        }
        if (first_odd) printf("\n  smallest certifying odd window: %dw\n", first_odd);
        else printf("\n  smallest certifying odd window: > %dw\n", mmax % 2 ? mmax : mmax - 1);
        fflush(stdout);
        free(t0); free(t1); free(v); free(u); free(f);
    }
    return 0;
}
