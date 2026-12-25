/*
 * Constant-Time Noise Flooding Sampling Microbenchmark (C99, zero dependencies)
 * ============================================================================
 * Compares wall-clock throughput (ns/sample, M samples/sec) and statistical
 * sanity checks across 10^7 samples (deterministic fixed seed) for:
 *   1. Constant-time u1 + u2 + u3 (bit-masked 2^k uniform, 3 PRG draws + 2 adds,
 *      zero branches, zero floating point, zero memory lookups):
 *        - k = 9  (n = 512,  M = 766.5, matched to CDT radius)
 *        - k = 40 (n = 2^40, M ~ 1.65e12, FHE CKKS/BFV scale — O(1) cost!)
 *   2. Constant-time DRC_M inverse-CDF (branchless cbrt + 4 Newton steps, M = 767)
 *   3. Constant-time DRC_M exact half-CDT full-scan (M = 767, 768 uint64 entries)
 *   4. Discrete Gaussian via Box-Muller + round (sigma = 58.5, 13.11*sigma ~ 767,
 *      floating-point transcendental, non-constant-time)
 *   5. Constant-time Discrete Gaussian full-scan half-CDT (sigma = 58.5,
 *      [-767, 767] covering [-13.11*sigma, 13.11*sigma] for 2^-128 tail,
 *      768 uint64 entries, side-channel-resistant lattice standard)
 *
 * Build & run:
 *   cc -O3 -march=native -std=c99 -Wall -Wextra -Werror \
 *      scripts/bench_flooding_c.c -lm -o /tmp/bench_flooding_c && /tmp/bench_flooding_c
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

#define N_SAMPLES 10000000ULL
#define WARMUP_SAMPLES 1000000ULL
#define N_TRIALS 5
#define RADIUS_M 767
#define CDT_LEN (RADIUS_M + 1)
#define GAUSS_SIGMA 58.5

/* =========================================================================
 * Deterministic PRNG: SplitMix64 seeder + xoshiro256**
 * ========================================================================= */

typedef struct {
    uint64_t s[4];
} xoshiro256_state;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(xoshiro256_state *st, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        st->s[i] = splitmix64(&seed);
    }
}

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t xoshiro256ss(xoshiro256_state *st) {
    const uint64_t result = rotl64(st->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = st->s[1] << 17;
    st->s[2] ^= st->s[0];
    st->s[3] ^= st->s[1];
    st->s[1] ^= st->s[2];
    st->s[0] ^= st->s[3];
    st->s[2] ^= t;
    st->s[3] = rotl64(st->s[3], 45);
    return result;
}

static inline double u64_to_unit_open(uint64_t r) {
    /* Map 53 bits to (0, 1) strictly away from 0 and 1 */
    return ((double)(r >> 11) + 0.5) * (1.0 / 9007199254740992.0);
}

static double now_seconds(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* =========================================================================
 * Sampler 1: Constant-time u1 + u2 + u3 (bit-masked 2^k uniform)
 *   3 xoshiro256** draws + bitmask + 2 integer additions (zero branches,
 *   zero floating point, zero secret-dependent memory accesses).
 * ========================================================================= */

static inline int64_t sample_ih3_k9(xoshiro256_state *st) {
    const uint64_t mask = (1ULL << 9) - 1ULL;
    uint64_t u1 = xoshiro256ss(st) & mask;
    uint64_t u2 = xoshiro256ss(st) & mask;
    uint64_t u3 = xoshiro256ss(st) & mask;
    /* Support {0, ..., 1533}, shifted by -767 to {-767, ..., 766} */
    return (int64_t)(u1 + u2 + u3) - 767LL;
}

static inline int64_t sample_ih3_k40(xoshiro256_state *st) {
    const uint64_t mask = (1ULL << 40) - 1ULL;
    uint64_t u1 = xoshiro256ss(st) & mask;
    uint64_t u2 = xoshiro256ss(st) & mask;
    uint64_t u3 = xoshiro256ss(st) & mask;
    /* Support {0, ..., 3*(2^40 - 1)}, centered around 0 */
    return (int64_t)(u1 + u2 + u3) - (int64_t)((3ULL * mask) / 2ULL);
}

/* =========================================================================
 * Sampler 2: Constant-time DRC_M Inverse-CDF (branchless cbrt + 4 Newton)
 *   Solves theta + sin(theta) = y for y in [0, pi], then maps to [-M, M].
 *   Works for arbitrary M up to 2^50 with zero table storage.
 * ========================================================================= */

static inline int64_t sample_drc_invcdf(xoshiro256_state *st) {
    uint64_t r = xoshiro256ss(st);
    int64_t sign = (int64_t)(1ULL - 2ULL * (r & 1ULL));
    double u = ((double)(r >> 11) + 0.5) * (1.0 / 9007199254740992.0); /* in (0, 1) */
    double y = M_PI * u;                                              /* in (0, pi) */
    /* Exact cube-root asymptote near y = pi: theta = pi - cbrt(6*(pi - y)) */
    double theta = M_PI - cbrt(6.0 * (M_PI - y));
    /* 4 fixed branchless Newton iterations (quadratic convergence to < 1e-13) */
    for (int it = 0; it < 4; it++) {
        double f = theta + sin(theta) - y;
        double fp = 1.0 + cos(theta) + 1e-30;
        theta -= f / fp;
    }
    double x = (theta / M_PI) * (double)(RADIUS_M + 1);
    int64_t k = (int64_t)llround(x);
    /* Branchless clamp to [0, RADIUS_M] */
    int64_t over = -(int64_t)(k > RADIUS_M);
    k = (k & ~over) | ((int64_t)RADIUS_M & over);
    return sign * k;
}

/* =========================================================================
 * Sampler 3 & 5: Constant-Time Full-Scan Half-CDT Sampler
 *   Uses folded half-CDT over {0, ..., RADIUS_M} with 64-bit fixed-point
 *   probabilities plus 1 independent sign bit (0 accepted with prob 1/2
 *   folded into cdt[0] = P(X = 0) and cdt[j] = P(|X| <= j) for j >= 1).
 *   Strictly constant-time: always scans every entry with no secret branches.
 * ========================================================================= */

static uint64_t g_cdt_drc[CDT_LEN];
static uint64_t g_cdt_gauss[CDT_LEN];

static void build_cdt_tables(void) {
    double w_drc[CDT_LEN];
    double w_gauss[CDT_LEN];
    double sum_drc = 0.0;
    double sum_gauss = 0.0;

    for (int k = 0; k <= RADIUS_M; k++) {
        double c = cos((M_PI * (double)k) / (2.0 * (double)(RADIUS_M + 1)));
        double mult = (k == 0) ? 1.0 : 2.0;
        w_drc[k] = mult * (c * c);
        sum_drc += w_drc[k];

        double z = (double)k / GAUSS_SIGMA;
        w_gauss[k] = mult * exp(-0.5 * z * z);
        sum_gauss += w_gauss[k];
    }

    double acc_drc = 0.0;
    double acc_gauss = 0.0;
    const double scale = 18446744073709551616.0; /* 2^64 */
    for (int k = 0; k <= RADIUS_M; k++) {
        acc_drc += w_drc[k] / sum_drc;
        acc_gauss += w_gauss[k] / sum_gauss;
        g_cdt_drc[k] = (acc_drc >= 1.0) ? UINT64_MAX : (uint64_t)(acc_drc * scale);
        g_cdt_gauss[k] = (acc_gauss >= 1.0) ? UINT64_MAX : (uint64_t)(acc_gauss * scale);
    }
    g_cdt_drc[RADIUS_M] = UINT64_MAX;
    g_cdt_gauss[RADIUS_M] = UINT64_MAX;
}

static inline int64_t sample_cdt_ct(xoshiro256_state *st, const uint64_t *cdt) {
    uint64_t r = xoshiro256ss(st);
    uint64_t sign_bit = xoshiro256ss(st) & 1ULL;
    uint64_t idx = 0;
    for (int j = 0; j < RADIUS_M; j++) {
        idx += (uint64_t)(r > cdt[j]);
    }
    int64_t sign = (int64_t)(1ULL - 2ULL * sign_bit);
    return sign * (int64_t)idx;
}

/* =========================================================================
 * Sampler 4: Discrete Gaussian via Box-Muller + round (non-constant-time)
 * ========================================================================= */

typedef struct {
    int has_spare;
    double spare;
} bm_state;

static inline int64_t sample_gauss_boxmuller(xoshiro256_state *st, bm_state *bm) {
    if (bm->has_spare) {
        bm->has_spare = 0;
        return (int64_t)llround(bm->spare * GAUSS_SIGMA);
    }
    double u1 = u64_to_unit_open(xoshiro256ss(st));
    double u2 = u64_to_unit_open(xoshiro256ss(st));
    double rad = sqrt(-2.0 * log(u1));
    double ang = 2.0 * M_PI * u2;
    bm->spare = rad * sin(ang);
    bm->has_spare = 1;
    return (int64_t)llround(rad * cos(ang) * GAUSS_SIGMA);
}

/* =========================================================================
 * Verification & Benchmark Harness
 * ========================================================================= */

typedef struct {
    const char *name;
    double ns_per_sample;
    double msamples_per_sec;
    double mean;
    double stddev;
    double expected_stddev;
    int64_t max_abs;
    int64_t sink;
} bench_result;

static void check_drc_invcdf_accuracy(void) {
    double max_err = 0.0;
    for (int i = 1; i < 10000; i++) {
        double y = M_PI * ((double)i / 10000.0);
        double theta = M_PI - cbrt(6.0 * (M_PI - y));
        for (int it = 0; it < 4; it++) {
            double f = theta + sin(theta) - y;
            double fp = 1.0 + cos(theta) + 1e-30;
            theta -= f / fp;
        }
        double err = fabs((theta + sin(theta)) - y);
        if (err > max_err) max_err = err;
    }
    if (max_err > 1e-12) {
        fprintf(stderr, "DRC inverse-CDF inversion error too large: %.3e\n", max_err);
        exit(1);
    }
    printf("DRC inverse-CDF sanity check: max |theta + sin(theta) - y| = %.3e (< 1e-12) [PASS]\n",
           max_err);
}

static void print_and_check(const bench_result *r, double base_ns, double rel_tol) {
    double rel_err = fabs(r->stddev - r->expected_stddev) / r->expected_stddev;
    if (rel_err > rel_tol) {
        fprintf(stderr, "Moment check failed for %s: got sd=%.4f expected=%.4f (rel=%.4f)\n",
                r->name, r->stddev, r->expected_stddev, rel_err);
        exit(1);
    }
    printf("%-34s | %7.2f ns | %8.2f M/s | %6.2fx | mean=%+8.3f | sd=%11.2f (exp %11.2f) | max|x|=%lld\n",
           r->name,
           r->ns_per_sample,
           r->msamples_per_sec,
           r->ns_per_sample / base_ns,
           r->mean,
           r->stddev,
           r->expected_stddev,
           (long long)r->max_abs);
}

static double median_double(double *a, int n) {
    for (int i = 1; i < n; i++) {
        double key = a[i];
        int j = i - 1;
        while (j >= 0 && a[j] > key) {
            a[j + 1] = a[j];
            j--;
        }
        a[j + 1] = key;
    }
    return a[n / 2];
}

int main(void) {
    build_cdt_tables();
    printf("========================================================================================\n");
    printf("CONSTANT-TIME FHE NOISE FLOODING C99 MICROBENCHMARK (N = %llu samples, median of %d trials, M = %d, sigma = %.1f)\n",
           (unsigned long long)N_SAMPLES, N_TRIALS, RADIUS_M, GAUSS_SIGMA);
    printf("========================================================================================\n");
    check_drc_invcdf_accuracy();

    /* Expected standard deviations:
     *   - ih3_k9:  sqrt(3 * (512^2 - 1) / 12) = 255.9995
     *   - ih3_k40: sqrt(3 * (2^80 - 1) / 12)  = 2^39 = 549755813888.0
     *   - DRC_M:   (M+1) * sqrt(1/3 - 2/pi^2) = 768 * 0.3615134... = 277.6423
     *   - Gauss:   sigma = 58.5
     */
    const double exp_sd_ih3_k9 = sqrt(3.0 * (512.0 * 512.0 - 1.0) / 12.0);
    const double exp_sd_ih3_k40 = 549755813888.0; /* 2^39 */
    const double exp_sd_drc = (double)(RADIUS_M + 1) * sqrt(1.0 / 3.0 - 2.0 / (M_PI * M_PI));
    const double exp_sd_gauss = GAUSS_SIGMA;

    xoshiro256_state rng;
    volatile int64_t prevent_opt = 0;

    /* CPU frequency ramp-up warm-up before timing */
    rng_seed(&rng, 0xCAFEBABE12345678ULL);
    int64_t warm_sink = 0;
    for (uint64_t i = 0; i < 20000000ULL; i++) warm_sink += sample_ih3_k9(&rng);
    prevent_opt ^= warm_sink;

    bench_result results[6];
    double trials[N_TRIALS];

    /* 1. u1 + u2 + u3 (k = 9, M = 766.5) */
    {
        int64_t sink = 0;
        for (int tr = 0; tr < N_TRIALS; tr++) {
            rng_seed(&rng, 0x2026122500000001ULL + (uint64_t)tr);
            for (uint64_t i = 0; i < WARMUP_SAMPLES; i++) sink ^= sample_ih3_k9(&rng);
            double t0 = now_seconds();
            for (uint64_t i = 0; i < N_SAMPLES; i++) sink += sample_ih3_k9(&rng);
            trials[tr] = now_seconds() - t0;
        }
        double dt = median_double(trials, N_TRIALS);
        prevent_opt ^= sink;

        rng_seed(&rng, 0x2026122500000001ULL);
        double s1 = 0.0, s2 = 0.0;
        int64_t maxa = 0;
        const uint64_t nm = 1000000ULL;
        for (uint64_t i = 0; i < nm; i++) {
            int64_t x = sample_ih3_k9(&rng);
            double dx = (double)x;
            s1 += dx; s2 += dx * dx;
            int64_t ax = x < 0 ? -x : x;
            if (ax > maxa) maxa = ax;
        }
        double mean = s1 / (double)nm;
        double var = s2 / (double)nm - mean * mean;
        results[0] = (bench_result){
            "u1+u2+u3 CT (k=9, M=766.5)",
            dt * 1e9 / (double)N_SAMPLES,
            (double)N_SAMPLES / (dt * 1e6),
            mean, sqrt(var), exp_sd_ih3_k9, maxa, sink
        };
    }

    /* 2. u1 + u2 + u3 (k = 40, M ~ 1.65e12) */
    {
        int64_t sink = 0;
        for (int tr = 0; tr < N_TRIALS; tr++) {
            rng_seed(&rng, 0x2026122500000011ULL + (uint64_t)tr);
            for (uint64_t i = 0; i < WARMUP_SAMPLES; i++) sink ^= sample_ih3_k40(&rng);
            double t0 = now_seconds();
            for (uint64_t i = 0; i < N_SAMPLES; i++) sink += sample_ih3_k40(&rng);
            trials[tr] = now_seconds() - t0;
        }
        double dt = median_double(trials, N_TRIALS);
        prevent_opt ^= sink;

        rng_seed(&rng, 0x2026122500000011ULL);
        double s1 = 0.0, s2 = 0.0;
        int64_t maxa = 0;
        const uint64_t nm = 1000000ULL;
        for (uint64_t i = 0; i < nm; i++) {
            int64_t x = sample_ih3_k40(&rng);
            double dx = (double)x;
            s1 += dx; s2 += dx * dx;
            int64_t ax = x < 0 ? -x : x;
            if (ax > maxa) maxa = ax;
        }
        double mean = s1 / (double)nm;
        double var = s2 / (double)nm - mean * mean;
        results[1] = (bench_result){
            "u1+u2+u3 CT (k=40, M~1.65e12)",
            dt * 1e9 / (double)N_SAMPLES,
            (double)N_SAMPLES / (dt * 1e6),
            mean, sqrt(var), exp_sd_ih3_k40, maxa, sink
        };
    }

    /* 3. DRC_M Inverse-CDF (branchless cbrt + 4 Newton) */
    {
        int64_t sink = 0;
        for (int tr = 0; tr < N_TRIALS; tr++) {
            rng_seed(&rng, 0x2026122500000021ULL + (uint64_t)tr);
            for (uint64_t i = 0; i < WARMUP_SAMPLES; i++) sink ^= sample_drc_invcdf(&rng);
            double t0 = now_seconds();
            for (uint64_t i = 0; i < N_SAMPLES; i++) sink += sample_drc_invcdf(&rng);
            trials[tr] = now_seconds() - t0;
        }
        double dt = median_double(trials, N_TRIALS);
        prevent_opt ^= sink;

        rng_seed(&rng, 0x2026122500000021ULL);
        double s1 = 0.0, s2 = 0.0;
        int64_t maxa = 0;
        const uint64_t nm = 1000000ULL;
        for (uint64_t i = 0; i < nm; i++) {
            int64_t x = sample_drc_invcdf(&rng);
            double dx = (double)x;
            s1 += dx; s2 += dx * dx;
            int64_t ax = x < 0 ? -x : x;
            if (ax > maxa) maxa = ax;
        }
        double mean = s1 / (double)nm;
        double var = s2 / (double)nm - mean * mean;
        results[2] = (bench_result){
            "DRC_M CT Inv-CDF (Newton, M=767)",
            dt * 1e9 / (double)N_SAMPLES,
            (double)N_SAMPLES / (dt * 1e6),
            mean, sqrt(var), exp_sd_drc, maxa, sink
        };
    }

    /* 4. Discrete Gaussian Box-Muller + round (non-CT) */
    {
        int64_t sink = 0;
        for (int tr = 0; tr < N_TRIALS; tr++) {
            rng_seed(&rng, 0x2026122500000031ULL + (uint64_t)tr);
            bm_state bm = {0, 0.0};
            for (uint64_t i = 0; i < WARMUP_SAMPLES; i++) sink ^= sample_gauss_boxmuller(&rng, &bm);
            double t0 = now_seconds();
            for (uint64_t i = 0; i < N_SAMPLES; i++) sink += sample_gauss_boxmuller(&rng, &bm);
            trials[tr] = now_seconds() - t0;
        }
        double dt = median_double(trials, N_TRIALS);
        prevent_opt ^= sink;

        rng_seed(&rng, 0x2026122500000031ULL);
        bm_state bm = {0, 0.0};
        double s1 = 0.0, s2 = 0.0;
        int64_t maxa = 0;
        const uint64_t nm = 1000000ULL;
        for (uint64_t i = 0; i < nm; i++) {
            int64_t x = sample_gauss_boxmuller(&rng, &bm);
            double dx = (double)x;
            s1 += dx; s2 += dx * dx;
            int64_t ax = x < 0 ? -x : x;
            if (ax > maxa) maxa = ax;
        }
        double mean = s1 / (double)nm;
        double var = s2 / (double)nm - mean * mean;
        results[3] = (bench_result){
            "Gauss Box-Muller (non-CT, s=58.5)",
            dt * 1e9 / (double)N_SAMPLES,
            (double)N_SAMPLES / (dt * 1e6),
            mean, sqrt(var), exp_sd_gauss, maxa, sink
        };
    }

    /* 5. DRC_M CT Full-Scan Half-CDT (768 entries) */
    {
        int64_t sink = 0;
        for (int tr = 0; tr < N_TRIALS; tr++) {
            rng_seed(&rng, 0x2026122500000041ULL + (uint64_t)tr);
            for (uint64_t i = 0; i < WARMUP_SAMPLES; i++) sink ^= sample_cdt_ct(&rng, g_cdt_drc);
            double t0 = now_seconds();
            for (uint64_t i = 0; i < N_SAMPLES; i++) sink += sample_cdt_ct(&rng, g_cdt_drc);
            trials[tr] = now_seconds() - t0;
        }
        double dt = median_double(trials, N_TRIALS);
        prevent_opt ^= sink;

        rng_seed(&rng, 0x2026122500000041ULL);
        double s1 = 0.0, s2 = 0.0;
        int64_t maxa = 0;
        const uint64_t nm = 1000000ULL;
        for (uint64_t i = 0; i < nm; i++) {
            int64_t x = sample_cdt_ct(&rng, g_cdt_drc);
            double dx = (double)x;
            s1 += dx; s2 += dx * dx;
            int64_t ax = x < 0 ? -x : x;
            if (ax > maxa) maxa = ax;
        }
        double mean = s1 / (double)nm;
        double var = s2 / (double)nm - mean * mean;
        results[4] = (bench_result){
            "DRC_M CT Full-CDT (768 entries)",
            dt * 1e9 / (double)N_SAMPLES,
            (double)N_SAMPLES / (dt * 1e6),
            mean, sqrt(var), exp_sd_drc, maxa, sink
        };
    }

    /* 6. Discrete Gaussian CT Full-Scan Half-CDT ([-13.11*sigma, 13.11*sigma], 768 entries) */
    {
        int64_t sink = 0;
        for (int tr = 0; tr < N_TRIALS; tr++) {
            rng_seed(&rng, 0x2026122500000051ULL + (uint64_t)tr);
            for (uint64_t i = 0; i < WARMUP_SAMPLES; i++) sink ^= sample_cdt_ct(&rng, g_cdt_gauss);
            double t0 = now_seconds();
            for (uint64_t i = 0; i < N_SAMPLES; i++) sink += sample_cdt_ct(&rng, g_cdt_gauss);
            trials[tr] = now_seconds() - t0;
        }
        double dt = median_double(trials, N_TRIALS);
        prevent_opt ^= sink;

        rng_seed(&rng, 0x2026122500000051ULL);
        double s1 = 0.0, s2 = 0.0;
        int64_t maxa = 0;
        const uint64_t nm = 1000000ULL;
        for (uint64_t i = 0; i < nm; i++) {
            int64_t x = sample_cdt_ct(&rng, g_cdt_gauss);
            double dx = (double)x;
            s1 += dx; s2 += dx * dx;
            int64_t ax = x < 0 ? -x : x;
            if (ax > maxa) maxa = ax;
        }
        double mean = s1 / (double)nm;
        double var = s2 / (double)nm - mean * mean;
        results[5] = (bench_result){
            "Gauss CT Full-CDT (13.1s, 768 ent)",
            dt * 1e9 / (double)N_SAMPLES,
            (double)N_SAMPLES / (dt * 1e6),
            mean, sqrt(var), exp_sd_gauss, maxa, sink
        };
    }

    printf("\n%-34s | %10s | %12s | %7s | Moment Sanity Checks (10^6 samples)\n",
           "Sampler", "ns/sample", "Throughput", "vs IH3");
    printf("----------------------------------------------------------------------------------------------------------------\n");
    double base_ns = results[0].ns_per_sample;
    for (int i = 0; i < 6; i++) {
        print_and_check(&results[i], base_ns, 0.01);
    }

    /* Check strict compact support for IH3 (k=9) and both DRC samplers */
    if (results[0].max_abs > 767 || results[2].max_abs > 767 || results[4].max_abs > 767) {
        fprintf(stderr, "Support violation detected!\n");
        return 1;
    }

    printf("\nSpeedups of constant-time u1+u2+u3 (k=9, %.2f ns/sample):\n", base_ns);
    printf("  vs Gauss Box-Muller (non-CT):        %.2fx faster\n", results[3].ns_per_sample / base_ns);
    printf("  vs DRC_M CT Inv-CDF (4 Newton):      %.2fx faster\n", results[2].ns_per_sample / base_ns);
    printf("  vs DRC_M CT Full-CDT (768 entries):  %.2fx faster\n", results[4].ns_per_sample / base_ns);
    printf("  vs Gauss CT Full-CDT (13.11s, 768):  %.2fx faster\n", results[5].ns_per_sample / base_ns);
    printf("  Sink checksum (anti-DCE):            %lld\n", (long long)prevent_opt);
    printf("ALL MOMENT, ACCURACY, AND SUPPORT CHECKS PASSED!\n");
    return 0;
}
