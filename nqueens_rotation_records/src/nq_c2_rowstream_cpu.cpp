#include <iostream>
#include <vector>
#include <cstdint>
#include <cstring>
#include <chrono>
#include <iomanip>
#include <thread>
#include <atomic>
#include <algorithm>

using namespace std;

static const uint64_t OEIS[41] = {
    0,
    1, 0, 0, 2, 2, 4, 8, 4, 16, 12,
    48, 80, 136, 420, 1240, 3000, 8152, 18104, 44184, 144620,
    375664, 1250692, 3581240, 11675080, 34132592, 115718268, 320403024, 1250901440, 3600075088ULL, 14589438024ULL,
    43266334696ULL, 181254386312ULL, 533869114600ULL, 2419751731604ULL, 6905549827664ULL,
    33686204023352ULL, 97762487422768ULL, 496654774712700ULL, 1472761266426976ULL, 7715290606371500ULL
};

// ============================================================
// EVEN n = 2m: RowStream-FC CPU Solver
// ============================================================
struct EvenFCSolver {
    int n, m;
    uint32_t fullMask;
    uint32_t compat[24 * 24 * 24]; // compat[r1 * 576 + j1 * 24 + r2]
    uint32_t initAvail[24];
    vector<uint32_t> rankOfMask;

    EvenFCSolver(int n_) : n(n_), m(n_ / 2) {
        fullMask = (1u << m) - 1u;
        int dVal[24][24], aVal[24][24];
        for (int r = 0; r < m; r++) {
            initAvail[r] = fullMask & ~(1u << r);
            for (int j = 0; j < m; j++) {
                if (r == j) { dVal[r][j] = aVal[r][j] = -1; continue; }
                int c = ((r + j) % 2 == 0) ? j : (n - 1 - j);
                dVal[r][j] = abs(r - c);
                aVal[r][j] = abs((r + c) - (n - 1));
            }
        }
        memset(compat, 0, sizeof(compat));
        for (int r1 = 0; r1 < m; r1++) {
            for (int j1 = 0; j1 < m; j1++) {
                if (r1 == j1) continue;
                int d1 = dVal[r1][j1], a1 = aVal[r1][j1];
                for (int r2 = 0; r2 < m; r2++) {
                    if (r2 == r1) continue;
                    uint32_t mask = 0;
                    for (int j2 = 0; j2 < m; j2++) {
                        if (j2 == r2 || j2 == j1) continue;
                        if (dVal[r2][j2] != d1 && aVal[r2][j2] != a1) mask |= (1u << j2);
                    }
                    compat[r1 * 576 + j1 * 24 + r2] = mask;
                }
            }
        }
    }

    inline void dfsBuildFC(int rem, const int* rList, const uint32_t* av, uint32_t colMask,
                           uint32_t* rowCounts, uint64_t& leaves) const {
        if (rem == 0) {
            rowCounts[rankOfMask[colMask]]++;
            leaves++;
            return;
        }
        if (rem == 1) {
            uint32_t a0 = av[0];
            while (a0) {
                int j0 = __builtin_ctz(a0); a0 &= a0 - 1u;
                rowCounts[rankOfMask[colMask | (1u << j0)]]++;
                leaves++;
            }
            return;
        }
        if (rem == 2) {
            int r0 = rList[0], r1 = rList[1];
            uint32_t a0 = av[0], a1 = av[1];
            if (__builtin_popcount(a1) < __builtin_popcount(a0)) { swap(r0, r1); swap(a0, a1); }
            while (a0) {
                int j0 = __builtin_ctz(a0); a0 &= a0 - 1u;
                uint32_t b1 = a1 & compat[r0 * 576 + j0 * 24 + r1];
                uint32_t cm0 = colMask | (1u << j0);
                while (b1) {
                    int j1 = __builtin_ctz(b1); b1 &= b1 - 1u;
                    rowCounts[rankOfMask[cm0 | (1u << j1)]]++;
                    leaves++;
                }
            }
            return;
        }
        // MRV
        int best = 0, bestPc = __builtin_popcount(av[0]);
        for (int i = 1; i < rem; i++) {
            int c = __builtin_popcount(av[i]);
            if (c < bestPc) { bestPc = c; best = i; if (c <= 1) break; }
        }
        int r = rList[best];
        uint32_t a = av[best];
        int nextR[24]; uint32_t remAv[24]; int p = 0;
        for (int i = 0; i < rem; i++) if (i != best) { nextR[p] = rList[i]; remAv[p] = av[i]; p++; }
        int nrem = rem - 1;
        uint32_t nextAv[24];
        while (a) {
            int j = __builtin_ctz(a); a &= a - 1u;
            const uint32_t* cp = compat + r * 576 + j * 24;
            bool ok = true;
            for (int i = 0; i < nrem; i++) {
                uint32_t na = remAv[i] & cp[nextR[i]];
                if (!na) { ok = false; break; }
                nextAv[i] = na;
            }
            if (ok) dfsBuildFC(nrem, nextR, nextAv, colMask | (1u << j), rowCounts, leaves);
        }
    }

    inline uint64_t dfsQueryFC(int rem, const int* rList, const uint32_t* av, uint32_t compMask,
                               const uint32_t* rowCounts, uint64_t& leaves) const {
        if (rem == 0) {
            leaves++;
            return rowCounts[rankOfMask[compMask]];
        }
        if (rem == 1) {
            uint64_t sum = 0;
            uint32_t a0 = av[0];
            while (a0) {
                int j0 = __builtin_ctz(a0); a0 &= a0 - 1u;
                sum += rowCounts[rankOfMask[compMask ^ (1u << j0)]];
                leaves++;
            }
            return sum;
        }
        if (rem == 2) {
            int r0 = rList[0], r1 = rList[1];
            uint32_t a0 = av[0], a1 = av[1];
            if (__builtin_popcount(a1) < __builtin_popcount(a0)) { swap(r0, r1); swap(a0, a1); }
            uint64_t sum = 0;
            while (a0) {
                int j0 = __builtin_ctz(a0); a0 &= a0 - 1u;
                uint32_t b1 = a1 & compat[r0 * 576 + j0 * 24 + r1];
                uint32_t cm0 = compMask ^ (1u << j0);
                while (b1) {
                    int j1 = __builtin_ctz(b1); b1 &= b1 - 1u;
                    sum += rowCounts[rankOfMask[cm0 ^ (1u << j1)]];
                    leaves++;
                }
            }
            return sum;
        }
        if (rem == 3) {
            int idx[3] = {0, 1, 2};
            int pc[3] = {__builtin_popcount(av[0]), __builtin_popcount(av[1]), __builtin_popcount(av[2])};
            if (pc[1] < pc[0]) { swap(idx[0], idx[1]); swap(pc[0], pc[1]); }
            if (pc[2] < pc[1]) { swap(idx[1], idx[2]); swap(pc[1], pc[2]); }
            if (pc[1] < pc[0]) { swap(idx[0], idx[1]); }
            int r0 = rList[idx[0]], r1 = rList[idx[1]], r2 = rList[idx[2]];
            uint32_t a0 = av[idx[0]], a1 = av[idx[1]], a2 = av[idx[2]];
            uint64_t sum = 0;
            while (a0) {
                int j0 = __builtin_ctz(a0); a0 &= a0 - 1u;
                const uint32_t* p0 = compat + r0 * 576 + j0 * 24;
                uint32_t b1 = a1 & p0[r1]; if (!b1) continue;
                uint32_t b2 = a2 & p0[r2]; if (!b2) continue;
                uint32_t c0 = compMask ^ (1u << j0);
                while (b1) {
                    int j1 = __builtin_ctz(b1); b1 &= b1 - 1u;
                    uint32_t d2 = b2 & compat[r1 * 576 + j1 * 24 + r2];
                    if (d2) {
                        uint32_t c1 = c0 ^ (1u << j1);
                        while (d2) {
                            int j2 = __builtin_ctz(d2); d2 &= d2 - 1u;
                            sum += rowCounts[rankOfMask[c1 ^ (1u << j2)]];
                            leaves++;
                        }
                    }
                }
            }
            return sum;
        }
        // MRV
        int best = 0, bestPc = __builtin_popcount(av[0]);
        for (int i = 1; i < rem; i++) {
            int c = __builtin_popcount(av[i]);
            if (c < bestPc) { bestPc = c; best = i; if (c <= 1) break; }
        }
        int r = rList[best];
        uint32_t a = av[best];
        int nextR[24]; uint32_t remAv[24]; int p = 0;
        for (int i = 0; i < rem; i++) if (i != best) { nextR[p] = rList[i]; remAv[p] = av[i]; p++; }
        int nrem = rem - 1;
        uint32_t nextAv[24];
        uint64_t sum = 0;
        while (a) {
            int j = __builtin_ctz(a); a &= a - 1u;
            const uint32_t* cp = compat + r * 576 + j * 24;
            bool ok = true;
            for (int i = 0; i < nrem; i++) {
                uint32_t na = remAv[i] & cp[nextR[i]];
                if (!na) { ok = false; break; }
                nextAv[i] = na;
            }
            if (ok) sum += dfsQueryFC(nrem, nextR, nextAv, compMask ^ (1u << j), rowCounts, leaves);
        }
        return sum;
    }

    uint64_t solve(int numThreads, bool verbose = false) {
        rankOfMask.assign(1u << m, 0);
        uint64_t grandTotal = 0;
        uint64_t totB = 0, totQ = 0;

        for (int k = 1; k <= m / 2; k++) { // k=0 always impossible since max black/white <= m-1
            vector<uint32_t> masks;
            for (uint32_t mask = 0; mask <= fullMask; mask++) {
                if (__builtin_popcount(mask) == k) {
                    rankOfMask[mask] = (uint32_t)masks.size();
                    masks.push_back(mask);
                }
            }
            vector<uint32_t> workMasks;
            bool halfSym = (2 * k == m);
            for (uint32_t mask : masks) {
                if (halfSym && (mask & 1u)) continue; // bit 0 = 0 only, multiply by 2!
                workMasks.push_back(mask);
            }

            uint32_t numCols = (uint32_t)masks.size();
            atomic<size_t> nextIdx{0};
            vector<uint64_t> tAns(numThreads, 0), tB(numThreads, 0), tQ(numThreads, 0);

            auto worker = [&](int tid) {
                vector<uint32_t> rowCounts(numCols);
                int rList[24]; uint32_t av[24];
                uint64_t localAns = 0, lb = 0, lq = 0;
                while (true) {
                    size_t idx = nextIdx.fetch_add(1, memory_order_relaxed);
                    if (idx >= workMasks.size()) break;
                    uint32_t rMask = workMasks[idx];
                    memset(rowCounts.data(), 0, numCols * sizeof(uint32_t));

                    uint64_t bBefore = lb;
                    int nr = 0;
                    for (int r = 0; r < m; r++) if (rMask & (1u << r)) { rList[nr] = r; av[nr] = initAvail[r]; nr++; }
                    dfsBuildFC(nr, rList, av, 0, rowCounts.data(), lb);
                    if (lb == bBefore) continue;

                    uint32_t compR = fullMask ^ rMask;
                    nr = 0;
                    for (int r = 0; r < m; r++) if (compR & (1u << r)) { rList[nr] = r; av[nr] = initAvail[r]; nr++; }
                    localAns += dfsQueryFC(nr, rList, av, fullMask, rowCounts.data(), lq);
                }
                tAns[tid] = localAns; tB[tid] = lb; tQ[tid] = lq;
            };

            vector<thread> threads;
            for (int t = 0; t < numThreads; t++) threads.emplace_back(worker, t);
            for (auto& th : threads) th.join();

            uint64_t kAns = 0, kB = 0, kQ = 0;
            for (int t = 0; t < numThreads; t++) { kAns += tAns[t]; kB += tB[t]; kQ += tQ[t]; }
            kAns *= 2; // either k < m-k (swap B/W) or 2k == m (bit-0 symmetry)!
            grandTotal += kAns;
            totB += kB; totQ += kQ;
            if (verbose) {
                cout << "  k=" << setw(2) << k << " (m-k=" << setw(2) << (m-k) << ") rows=" << setw(6) << workMasks.size()
                     << " build=" << setw(12) << kB << " query=" << setw(12) << kQ << " ans=" << kAns << endl;
            }
        }
        if (verbose) cout << "  TOTAL leaves: build=" << totB << " query=" << totQ << endl;
        return grandTotal;
    }
};

// ============================================================
// ODD n = 2m + 1: RowStream-FC CPU Solver
// ============================================================
struct OddFCSolver {
    int n, m, m0, m1;
    uint32_t c0Full, c1Full;
    // compatB[r1 * 24 * 24 + v1 * 24 + r2] for BLACK (r+j even)
    // compatW[r1 * 24 * 24 + v1 * 24 + r2] for WHITE (r+j odd)
    // v = 2 * jIdx + s, where s=0 -> c=j, s=1 -> c=2m-j. Max v = 2*m0 - 1 <= 23.
    uint32_t compatB[24 * 24 * 24];
    uint32_t compatW[24 * 24 * 24];
    uint32_t initB[24], initW[24];
    vector<uint32_t> rankC0, rankC1;
    uint32_t numC1;

    OddFCSolver(int n_) : n(n_), m(n_ / 2), m0((m + 1) / 2), m1(m / 2) {
        c0Full = (1u << m0) - 1u;
        c1Full = (1u << m1) - 1u;
        buildCompat(false, compatB, initB);
        buildCompat(true, compatW, initW);
    }

    void buildCompat(bool isWhite, uint32_t* compat, uint32_t* initAv) {
        memset(compat, 0, 24 * 24 * 24 * sizeof(uint32_t));
        int dVal[24][24], aVal[24][24], jVal[24][24];
        for (int r = 0; r < m; r++) {
            int tp = (r & 1) ^ (isWhite ? 1 : 0);
            int cnt = (tp == 0) ? m0 : m1;
            uint32_t av = 0;
            for (int jIdx = 0; jIdx < cnt; jIdx++) {
                int j = (jIdx << 1) | tp;
                if (j == r) continue;
                int d0 = abs(r - j), a0 = 2 * m - (r + j);
                int v0 = 2 * jIdx, v1 = 2 * jIdx + 1;
                dVal[r][v0] = d0; aVal[r][v0] = a0; jVal[r][v0] = j;
                dVal[r][v1] = a0; aVal[r][v1] = d0; jVal[r][v1] = j;
                av |= (1u << v0) | (1u << v1);
            }
            initAv[r] = av;
        }
        for (int r1 = 0; r1 < m; r1++) {
            uint32_t av1 = initAv[r1];
            while (av1) {
                int v1 = __builtin_ctz(av1); av1 &= av1 - 1u;
                int d1 = dVal[r1][v1], a1 = aVal[r1][v1], j1 = jVal[r1][v1];
                for (int r2 = 0; r2 < m; r2++) {
                    if (r2 == r1) continue;
                    uint32_t mask = 0;
                    uint32_t av2 = initAv[r2];
                    while (av2) {
                        int v2 = __builtin_ctz(av2); av2 &= av2 - 1u;
                        if (jVal[r2][v2] != j1 && dVal[r2][v2] != d1 && aVal[r2][v2] != a1) {
                            mask |= (1u << v2);
                        }
                    }
                    compat[r1 * 576 + v1 * 24 + r2] = mask;
                }
            }
        }
    }

    // colMask packs C0 in bits [0..m0-1] and C1 in bits [m0..m-1]
    inline uint32_t colBit(int r, int v, bool isWhite) const {
        int tp = (r & 1) ^ (isWhite ? 1 : 0);
        return 1u << ((v >> 1) + (tp ? m0 : 0));
    }

    inline void dfsBuildFC(int rem, const int* rList, const uint32_t* av, uint32_t colMask,
                           const uint32_t* compat, bool isWhite, uint32_t* rowCounts, uint64_t& leaves) const {
        if (rem == 0) {
            uint32_t c0 = colMask & c0Full;
            uint32_t c1 = colMask >> m0;
            rowCounts[rankC0[c0] * numC1 + rankC1[c1]]++;
            leaves++;
            return;
        }
        if (rem == 1) {
            int r0 = rList[0];
            uint32_t a0 = av[0];
            int shift = (((r0 & 1) ^ (isWhite ? 1 : 0)) ? m0 : 0);
            while (a0) {
                int v0 = __builtin_ctz(a0); a0 &= a0 - 1u;
                uint32_t cm = colMask | (1u << ((v0 >> 1) + shift));
                rowCounts[rankC0[cm & c0Full] * numC1 + rankC1[cm >> m0]]++;
                leaves++;
            }
            return;
        }
        if (rem == 2) {
            int r0 = rList[0], r1 = rList[1];
            uint32_t a0 = av[0], a1 = av[1];
            if (__builtin_popcount(a1) < __builtin_popcount(a0)) { swap(r0, r1); swap(a0, a1); }
            int sh0 = (((r0 & 1) ^ (isWhite ? 1 : 0)) ? m0 : 0);
            int sh1 = (((r1 & 1) ^ (isWhite ? 1 : 0)) ? m0 : 0);
            while (a0) {
                int v0 = __builtin_ctz(a0); a0 &= a0 - 1u;
                uint32_t b1 = a1 & compat[r0 * 576 + v0 * 24 + r1];
                uint32_t cm0 = colMask | (1u << ((v0 >> 1) + sh0));
                while (b1) {
                    int v1 = __builtin_ctz(b1); b1 &= b1 - 1u;
                    uint32_t cm = cm0 | (1u << ((v1 >> 1) + sh1));
                    rowCounts[rankC0[cm & c0Full] * numC1 + rankC1[cm >> m0]]++;
                    leaves++;
                }
            }
            return;
        }
        int best = 0, bestPc = __builtin_popcount(av[0]);
        for (int i = 1; i < rem; i++) {
            int c = __builtin_popcount(av[i]);
            if (c < bestPc) { bestPc = c; best = i; if (c <= 1) break; }
        }
        int r = rList[best];
        uint32_t a = av[best];
        int sh = (((r & 1) ^ (isWhite ? 1 : 0)) ? m0 : 0);
        int nextR[24]; uint32_t remAv[24]; int p = 0;
        for (int i = 0; i < rem; i++) if (i != best) { nextR[p] = rList[i]; remAv[p] = av[i]; p++; }
        int nrem = rem - 1;
        uint32_t nextAv[24];
        while (a) {
            int v = __builtin_ctz(a); a &= a - 1u;
            const uint32_t* cp = compat + r * 576 + v * 24;
            bool ok = true;
            for (int i = 0; i < nrem; i++) {
                uint32_t na = remAv[i] & cp[nextR[i]];
                if (!na) { ok = false; break; }
                nextAv[i] = na;
            }
            if (ok) dfsBuildFC(nrem, nextR, nextAv, colMask | (1u << ((v >> 1) + sh)), compat, isWhite, rowCounts, leaves);
        }
    }

    inline uint64_t dfsQueryFC(int rem, const int* rList, const uint32_t* av, uint32_t compMask,
                               const uint32_t* compat, bool isWhite, const uint32_t* rowCounts, uint64_t& leaves) const {
        if (rem == 0) {
            leaves++;
            return rowCounts[rankC0[compMask & c0Full] * numC1 + rankC1[compMask >> m0]];
        }
        if (rem == 1) {
            int r0 = rList[0];
            uint32_t a0 = av[0];
            int sh0 = (((r0 & 1) ^ (isWhite ? 1 : 0)) ? m0 : 0);
            uint64_t sum = 0;
            while (a0) {
                int v0 = __builtin_ctz(a0); a0 &= a0 - 1u;
                uint32_t cm = compMask ^ (1u << ((v0 >> 1) + sh0));
                sum += rowCounts[rankC0[cm & c0Full] * numC1 + rankC1[cm >> m0]];
                leaves++;
            }
            return sum;
        }
        if (rem == 2) {
            int r0 = rList[0], r1 = rList[1];
            uint32_t a0 = av[0], a1 = av[1];
            if (__builtin_popcount(a1) < __builtin_popcount(a0)) { swap(r0, r1); swap(a0, a1); }
            int sh0 = (((r0 & 1) ^ (isWhite ? 1 : 0)) ? m0 : 0);
            int sh1 = (((r1 & 1) ^ (isWhite ? 1 : 0)) ? m0 : 0);
            uint64_t sum = 0;
            while (a0) {
                int v0 = __builtin_ctz(a0); a0 &= a0 - 1u;
                uint32_t b1 = a1 & compat[r0 * 576 + v0 * 24 + r1];
                uint32_t cm0 = compMask ^ (1u << ((v0 >> 1) + sh0));
                while (b1) {
                    int v1 = __builtin_ctz(b1); b1 &= b1 - 1u;
                    uint32_t cm = cm0 ^ (1u << ((v1 >> 1) + sh1));
                    sum += rowCounts[rankC0[cm & c0Full] * numC1 + rankC1[cm >> m0]];
                    leaves++;
                }
            }
            return sum;
        }
        int best = 0, bestPc = __builtin_popcount(av[0]);
        for (int i = 1; i < rem; i++) {
            int c = __builtin_popcount(av[i]);
            if (c < bestPc) { bestPc = c; best = i; if (c <= 1) break; }
        }
        int r = rList[best];
        uint32_t a = av[best];
        int sh = (((r & 1) ^ (isWhite ? 1 : 0)) ? m0 : 0);
        int nextR[24]; uint32_t remAv[24]; int p = 0;
        for (int i = 0; i < rem; i++) if (i != best) { nextR[p] = rList[i]; remAv[p] = av[i]; p++; }
        int nrem = rem - 1;
        uint32_t nextAv[24];
        uint64_t sum = 0;
        while (a) {
            int v = __builtin_ctz(a); a &= a - 1u;
            const uint32_t* cp = compat + r * 576 + v * 24;
            bool ok = true;
            for (int i = 0; i < nrem; i++) {
                uint32_t na = remAv[i] & cp[nextR[i]];
                if (!na) { ok = false; break; }
                nextAv[i] = na;
            }
            if (ok) sum += dfsQueryFC(nrem, nextR, nextAv, compMask ^ (1u << ((v >> 1) + sh)), compat, isWhite, rowCounts, leaves);
        }
        return sum;
    }

    uint64_t solve(int numThreads, bool verbose = false) {
        rankC0.assign(1u << m0, 0);
        rankC1.assign(1u << m1, 0);
        uint32_t fullPack = (1u << m) - 1u;
        uint64_t grandTotal = 0, totB = 0, totQ = 0;

        for (int k1 = 0; k1 <= m1; k1++) {
            int k0 = k1 + (m0 - m1);
            if (k0 < 0 || k0 > m0) continue;
            int kB = k0 + k1;
            int kW = m - kB;
            if (kB > m - 1) continue; // max m-1 even diagonals

            vector<uint32_t> masks0, masks1;
            for (uint32_t mask = 0; mask <= c0Full; mask++)
                if (__builtin_popcount(mask) == k0) { rankC0[mask] = (uint32_t)masks0.size(); masks0.push_back(mask); }
            for (uint32_t mask = 0; mask <= c1Full; mask++)
                if (__builtin_popcount(mask) == k1) { rankC1[mask] = (uint32_t)masks1.size(); masks1.push_back(mask); }
            numC1 = (uint32_t)masks1.size();
            uint32_t numCols = (uint32_t)(masks0.size() * masks1.size());

            vector<pair<uint32_t, uint32_t>> workRows;
            workRows.reserve(numCols);
            for (uint32_t r0 : masks0)
                for (uint32_t r1 : masks1)
                    workRows.push_back({r0, r1});

            uint64_t mult = 1;
            if (kB > 0) mult *= 2;
            if (kW > 0) mult *= 2;

            atomic<size_t> nextIdx{0};
            vector<uint64_t> tAns(numThreads, 0), tB(numThreads, 0), tQ(numThreads, 0);

            auto worker = [&](int tid) {
                vector<uint32_t> rowCounts(numCols);
                int rList[24]; uint32_t av[24];
                uint64_t localAns = 0, lb = 0, lq = 0;
                while (true) {
                    size_t idx = nextIdx.fetch_add(1, memory_order_relaxed);
                    if (idx >= workRows.size()) break;
                    uint32_t r0 = workRows[idx].first, r1 = workRows[idx].second;
                    memset(rowCounts.data(), 0, numCols * sizeof(uint32_t));

                    // Build BLACK
                    uint64_t bBefore = lb;
                    int nr = 0;
                    for (int i = 0; i < m0; i++) if (r0 & (1u << i)) { rList[nr] = 2 * i; av[nr] = initB[2 * i]; nr++; }
                    for (int i = 0; i < m1; i++) if (r1 & (1u << i)) { rList[nr] = 2 * i + 1; av[nr] = initB[2 * i + 1]; nr++; }
                    if (nr > 0) av[0] &= 0x55555555u; // fix first black queen to side 0 (even v)
                    dfsBuildFC(nr, rList, av, 0, compatB, false, rowCounts.data(), lb);
                    if (lb == bBefore) continue;

                    // Query WHITE
                    uint32_t r0W = c0Full ^ r0, r1W = c1Full ^ r1;
                    nr = 0;
                    for (int i = 0; i < m0; i++) if (r0W & (1u << i)) { rList[nr] = 2 * i; av[nr] = initW[2 * i]; nr++; }
                    for (int i = 0; i < m1; i++) if (r1W & (1u << i)) { rList[nr] = 2 * i + 1; av[nr] = initW[2 * i + 1]; nr++; }
                    if (nr > 0) av[0] &= 0x55555555u; // fix first white queen to side 0 (even v)
                    localAns += dfsQueryFC(nr, rList, av, fullPack, compatW, true, rowCounts.data(), lq);
                }
                tAns[tid] = localAns; tB[tid] = lb; tQ[tid] = lq;
            };

            vector<thread> threads;
            for (int t = 0; t < numThreads; t++) threads.emplace_back(worker, t);
            for (auto& th : threads) th.join();

            uint64_t kAns = 0, kBuild = 0, kQuery = 0;
            for (int t = 0; t < numThreads; t++) { kAns += tAns[t]; kBuild += tB[t]; kQuery += tQ[t]; }
            kAns *= mult;
            grandTotal += kAns;
            totB += kBuild; totQ += kQuery;
            if (verbose) {
                cout << "  kB=" << setw(2) << kB << " kW=" << setw(2) << kW << " rows=" << setw(6) << workRows.size()
                     << " build=" << setw(12) << kBuild << " query=" << setw(12) << kQuery << " ans=" << kAns << endl;
            }
        }
        if (verbose) cout << "  TOTAL leaves: build=" << totB << " query=" << totQ << endl;
        return grandTotal;
    }
};

int main(int argc, char** argv) {
    int nMin = (argc > 1) ? atoi(argv[1]) : 20;
    int nMax = (argc > 2) ? atoi(argv[2]) : 30;
    int threads = (argc > 3) ? atoi(argv[3]) : 6;
    bool verbose = (argc > 4) ? (atoi(argv[4]) != 0) : false;

    for (int n = nMin; n <= nMax; n++) {
        auto t0 = chrono::steady_clock::now();
        uint64_t ans = (n % 2 == 0) ? EvenFCSolver(n).solve(threads, verbose)
                                    : OddFCSolver(n).solve(threads, verbose);
        auto t1 = chrono::steady_clock::now();
        double ms = chrono::duration<double, milli>(t1 - t0).count();
        cout << "n=" << setw(2) << n << " ans=" << setw(18) << ans;
        if (n <= 40) {
            cout << " [" << (ans == OEIS[n] ? "PASS" : "FAIL") << "]";
            if (ans != OEIS[n]) { cout << " expected=" << OEIS[n] << endl; return 1; }
        }
        cout << "  time=" << fixed << setprecision(3) << (ms / 1000.0) << " s" << endl;
    }
    return 0;
}
