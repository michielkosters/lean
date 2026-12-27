#include <iostream>
#include <vector>
#include <cstdint>
#include <chrono>
#include <algorithm>
#include <iomanip>
#include <thread>
#include <atomic>
#include <cstring>
#include <cmath>

using namespace std;

// High-speed partitioned ColorSplit solver v2 for A260189(4m+1)
// Optimizations:
// 1. 2^b-way zero-recomputation top-bit maskE partitioning (fits hot table in L2 cache)
// 2. uint8_t flat table + tiny open-addressing overflow hash table (4x smaller than uint32_t)
// 3. uint16_t rankOfMask (valid up to m=18, since C(18,8)=43758 < 65535)
// 4. Hardware bit-reverse (__builtin_bitreverse32) in getAvailO (zero revTable lookups)
// 5. Dynamic row-level work-stealing in buildEvenTables (optimal P-core + E-core balance)
// 6. Unrolled e == M-2 / e == M-1, k == kMax early exit, and empty-row skipping in dfsOdd

struct OverflowMap {
    struct Entry {
        uint64_t key; // (rkE << 20) | col
        uint32_t val;
    };
    vector<Entry> table;
    uint32_t mask = 0;
    bool empty = true;

    void build(const vector<pair<uint64_t, uint32_t>>& items) {
        if (items.empty()) {
            table.clear();
            mask = 0;
            empty = true;
            return;
        }
        empty = false;
        size_t sz = 16;
        while (sz < items.size() * 4) sz <<= 1;
        table.assign(sz, {UINT64_MAX, 0});
        mask = (uint32_t)(sz - 1);
        for (const auto& kv : items) {
            uint32_t h = (uint32_t)((kv.first * 0x9e3779b97f4a7c15ULL) >> 32) & mask;
            while (table[h].key != UINT64_MAX) {
                h = (h + 1) & mask;
            }
            table[h] = {kv.first, kv.second};
        }
    }

    inline uint32_t get(uint64_t key) const {
        uint32_t h = (uint32_t)((key * 0x9e3779b97f4a7c15ULL) >> 32) & mask;
        while (true) {
            if (table[h].key == key) return table[h].val;
            h = (h + 1) & mask;
        }
    }
};

struct FastSolverV2 {
    int M;
    int B; // number of partitioned top bits of E (e = 0..B-1)
    int rMin, rMax;
    int kMin, kMax;
    uint32_t fullMask;
    uint32_t partMask;

    vector<int> C; // C[r] = binom(M, 2r)
    vector<uint16_t> rankOfMask; // rank of full M-bit mask among popcount 2r

    // For upper (M - B) bits of maskE:
    // rankSubE[subMask] = rank among masks of length (M - B) with the same popcount
    vector<int> subC; // subC[c] = binom(M - B, c)
    vector<uint16_t> rankSubE;

    uint64_t oddDiagMask[24][24];

    struct EState {
        uint8_t r;
        uint32_t maskE;
        uint64_t dmaskE;
    };

    // Bucketed by low B bits of maskE (i.e. compFixedE)
    vector<vector<EState>> eBuckets;

    // Per-partition reusable tables
    vector<vector<uint8_t>> evenTables;
    vector<vector<uint8_t>> rowNonEmpty;
    vector<OverflowMap> overflowMaps;
    vector<int> partRows; // number of rows for each r in current partition
    int curCompPop = 0;

    FastSolverV2(int m, int b) : M(m), B(b) {
        fullMask = (1u << M) - 1;
        partMask = (1u << B) - 1;
        int maxK = (4 * M + 1) / 5;
        if ((M - maxK) % 2 != 0) maxK--;
        rMin = max(0, (M - maxK) / 2);
        rMax = (4 * M - 1) / 10;
        if (4 * rMax > 2 * M - 1) rMax = (2 * M - 1) / 4;

        kMin = M - 2 * rMax;
        kMax = M - 2 * rMin;

        rankOfMask.assign(1u << M, 0);
        C.assign(rMax + 1, 0);
        for (uint32_t mask = 0; mask < (1u << M); mask++) {
            int pc = __builtin_popcount(mask);
            if ((pc & 1) == 0) {
                int r = pc >> 1;
                if (r >= rMin && r <= rMax) {
                    rankOfMask[mask] = (uint16_t)(C[r]++);
                }
            }
        }

        int remM = M - B;
        subC.assign(remM + 1, 0);
        rankSubE.assign(1u << remM, 0);
        for (uint32_t mask = 0; mask < (1u << remM); mask++) {
            int pc = __builtin_popcount(mask);
            rankSubE[mask] = (uint16_t)(subC[pc]++);
        }

        for (int e = 0; e < M; e++) {
            int valE = 2 * (e + 1);
            for (int o = 0; o < M; o++) {
                int valO = 2 * o + 1;
                int s = (valE + valO) / 2;
                int d = abs(valE - valO) / 2;
                oddDiagMask[e][o] = (1ULL << s) | (1ULL << d);
            }
        }

        eBuckets.resize(1u << B);
        evenTables.resize(rMax + 1);
        rowNonEmpty.resize(rMax + 1);
        overflowMaps.resize(rMax + 1);
        partRows.assign(rMax + 1, 0);
    }

    void collectE(int minA, int r, uint32_t maskE, uint64_t dmask) {
        if (r >= rMin && r <= rMax) {
            eBuckets[maskE & partMask].push_back({(uint8_t)r, maskE, dmask});
        }
        if (r == rMax) return;
        uint32_t availA = (~maskE) & fullMask & (~((1u << minA) - 1));
        int cntA = __builtin_popcount(availA);
        while (cntA >= 2) {
            int a = __builtin_ctz(availA);
            availA &= availA - 1;
            cntA--;
            uint32_t conf = (uint32_t)(dmask >> (a + 2)) | (uint32_t)(dmask << a);
            uint32_t availB = availA & ~conf;
            uint32_t baseMask = maskE | (1u << a);
            while (availB) {
                int b = __builtin_ctz(availB);
                availB &= availB - 1;
                uint64_t nextD = dmask | (1ULL << (a + b + 2)) | (1ULL << (b - a));
                collectE(a + 1, r + 1, baseMask | (1u << b), nextD);
            }
        }
    }

    void dfsEvenO(int minA, int pairsLeft, uint32_t maskO, uint64_t dmask,
                  uint8_t* __restrict__ rowPtr,
                  vector<uint32_t>& rowOverflows) const {
        uint32_t availA = (~maskO) & fullMask & (~((1u << minA) - 1));
        int need = pairsLeft << 1;
        int cntA = __builtin_popcount(availA);
        if (cntA < need) return;

        if (pairsLeft == 1) {
            const uint16_t* __restrict__ rk = rankOfMask.data();
            while (cntA >= 2) {
                int a = __builtin_ctz(availA);
                availA &= availA - 1;
                cntA--;
                uint32_t conf = (uint32_t)(dmask >> (a + 1)) | (uint32_t)(dmask << a);
                uint32_t availB = availA & ~conf;
                uint32_t baseMask = maskO | (1u << a);
                while (availB) {
                    int b = __builtin_ctz(availB);
                    availB &= availB - 1;
                    uint32_t col = rk[baseMask | (1u << b)];
                    uint8_t v = rowPtr[col];
                    if (__builtin_expect(v < 254, 1)) {
                        rowPtr[col] = v + 1;
                    } else {
                        if (v == 254) {
                            rowPtr[col] = 255;
                            rowOverflows.push_back(col); // marks 255th hit
                        } else {
                            rowOverflows.push_back(col); // marks >255th hit
                        }
                    }
                }
            }
            return;
        }

        while (cntA >= need) {
            int a = __builtin_ctz(availA);
            availA &= availA - 1;
            cntA--;
            uint32_t conf = (uint32_t)(dmask >> (a + 1)) | (uint32_t)(dmask << a);
            uint32_t availB = availA & ~conf;
            uint32_t baseMask = maskO | (1u << a);
            while (availB) {
                int b = __builtin_ctz(availB);
                availB &= availB - 1;
                uint64_t nextD = dmask | (1ULL << (a + b + 1)) | (1ULL << (b - a));
                dfsEvenO(a + 1, pairsLeft - 1, baseMask | (1u << b), nextD, rowPtr, rowOverflows);
            }
        }
    }

    struct RowGroup {
        uint8_t r;
        uint16_t rkE;
        uint32_t startIdx;
        uint32_t endIdx;
    };

    void buildPartitionEven(uint32_t compFixedE, int numThreads, uint64_t& totalOverflows) {
        curCompPop = __builtin_popcount(compFixedE);
        int remM = M - B;

        for (int r = rMin; r <= rMax; r++) {
            int needSub = 2 * r - curCompPop;
            if (needSub < 0 || needSub > remM) {
                partRows[r] = 0;
                evenTables[r].clear();
                rowNonEmpty[r].clear();
                overflowMaps[r].build({});
            } else {
                partRows[r] = subC[needSub];
                size_t sz = (size_t)partRows[r] * (size_t)C[r];
                evenTables[r].assign(sz, 0);
                rowNonEmpty[r].assign(partRows[r], 0);
            }
        }

        auto& states = eBuckets[compFixedE];
        if (states.empty()) {
            for (int r = rMin; r <= rMax; r++) overflowMaps[r].build({});
            return;
        }

        // Sort states by (r, subRkE) so each row is a contiguous range
        sort(states.begin(), states.end(), [&](const EState& a, const EState& b) {
            if (a.r != b.r) return a.r < b.r;
            return a.maskE < b.maskE;
        });

        vector<RowGroup> groups;
        groups.reserve(states.size() / 4 + 16);
        for (uint32_t i = 0; i < states.size(); ) {
            uint8_t r = states[i].r;
            uint32_t mE = states[i].maskE;
            uint32_t j = i + 1;
            while (j < states.size() && states[j].r == r && states[j].maskE == mE) j++;
            uint16_t rkE = rankSubE[mE >> B];
            groups.push_back({r, rkE, i, j});
            rowNonEmpty[r][rkE] = 1;
            i = j;
        }

        atomic<size_t> nextGroup{0};
        vector<vector<vector<pair<uint64_t, uint32_t>>>> threadOv(numThreads, vector<vector<pair<uint64_t, uint32_t>>>(rMax + 1));
        vector<thread> threads;

        for (int t = 0; t < numThreads; t++) {
            threads.emplace_back([&, t]() {
                vector<uint32_t> rowOv;
                while (true) {
                    size_t gIdx = nextGroup.fetch_add(1, memory_order_relaxed);
                    if (gIdx >= groups.size()) break;
                    const auto& g = groups[gIdx];
                    uint8_t* rowPtr = evenTables[g.r].data() + (size_t)g.rkE * (size_t)C[g.r];
                    rowOv.clear();
                    if (g.r == 0) {
                        uint32_t cnt = g.endIdx - g.startIdx;
                        if (cnt < 255) {
                            rowPtr[0] = (uint8_t)cnt;
                        } else {
                            rowPtr[0] = 255;
                            threadOv[t][0].push_back({((uint64_t)g.rkE << 20) | 0ULL, cnt});
                        }
                    } else {
                        for (uint32_t i = g.startIdx; i < g.endIdx; i++) {
                            dfsEvenO(0, g.r, 0, states[i].dmaskE, rowPtr, rowOv);
                        }
                        if (!rowOv.empty()) {
                            sort(rowOv.begin(), rowOv.end());
                            for (size_t k = 0; k < rowOv.size(); ) {
                                uint32_t col = rowOv[k];
                                size_t k2 = k + 1;
                                while (k2 < rowOv.size() && rowOv[k2] == col) k2++;
                                uint32_t val = 254 + (uint32_t)(k2 - k);
                                threadOv[t][g.r].push_back({((uint64_t)g.rkE << 20) | col, val});
                                k = k2;
                            }
                        }
                    }
                }
            });
        }
        for (auto& th : threads) th.join();

        for (int r = rMin; r <= rMax; r++) {
            vector<pair<uint64_t, uint32_t>> merged;
            for (int t = 0; t < numThreads; t++) {
                merged.insert(merged.end(), threadOv[t][r].begin(), threadOv[t][r].end());
            }
            totalOverflows += merged.size();
            overflowMaps[r].build(merged);
        }
    }

    inline uint32_t getAvailO(int e, uint32_t maskO, uint64_t dmask) const {
        uint32_t sumConf = (uint32_t)(dmask >> (e + 1));
        uint32_t lowD = (uint32_t)dmask;
        uint32_t diffConf = (__builtin_bitreverse32(lowD) >> (31 - e)) | (lowD << (e + 1));
        return (~(maskO | sumConf | diffConf)) & fullMask;
    }

    inline uint32_t lookupVal(int r, uint16_t rkE, uint32_t col, const uint8_t* __restrict__ rowPtr) const {
        uint8_t v = rowPtr[col];
        if (__builtin_expect(v != 255, 1)) return v;
        return overflowMaps[r].get(((uint64_t)rkE << 20) | col);
    }

    void dfsOdd(int e, int k, uint32_t maskE, uint32_t maskO, uint64_t dmask,
                uint64_t& localTotal) const {
        if (k == kMax) {
            // Must skip all remaining e..M-1!
            int r = rMin;
            if (partRows[r] == 0) return;
            uint32_t compSubE = (fullMask ^ maskE) >> B;
            uint16_t rkE = rankSubE[compSubE];
            if (!rowNonEmpty[r][rkE]) return;
            const uint8_t* rowPtr = evenTables[r].data() + (size_t)rkE * (size_t)C[r];
            uint32_t col = rankOfMask[fullMask ^ maskO];
            localTotal += lookupVal(r, rkE, col, rowPtr);
            return;
        }

        if (e == M - 1) {
            if (((M - k) & 1) == 0) {
                if (k >= kMin) {
                    int r = (M - k) >> 1;
                    if (partRows[r]) {
                        uint16_t rkE = rankSubE[(fullMask ^ maskE) >> B];
                        if (rowNonEmpty[r][rkE]) {
                            const uint8_t* rowPtr = evenTables[r].data() + (size_t)rkE * (size_t)C[r];
                            localTotal += lookupVal(r, rkE, rankOfMask[fullMask ^ maskO], rowPtr);
                        }
                    }
                }
            } else {
                if (k + 1 >= kMin) {
                    int r = (M - (k + 1)) >> 1;
                    if (partRows[r]) {
                        uint16_t rkE = rankSubE[(fullMask ^ (maskE | (1u << (M - 1)))) >> B];
                        if (rowNonEmpty[r][rkE]) {
                            uint32_t avail = getAvailO(M - 1, maskO, dmask);
                            if (avail) {
                                const uint8_t* __restrict__ rowPtr = evenTables[r].data() + (size_t)rkE * (size_t)C[r];
                                const uint16_t* __restrict__ rkO = rankOfMask.data();
                                uint32_t baseCompO = fullMask ^ maskO;
                                if (__builtin_expect(overflowMaps[r].empty, 1)) {
                                    while (avail) {
                                        int o = __builtin_ctz(avail);
                                        avail &= avail - 1;
                                        localTotal += rowPtr[rkO[baseCompO ^ (1u << o)]];
                                    }
                                } else {
                                    while (avail) {
                                        int o = __builtin_ctz(avail);
                                        avail &= avail - 1;
                                        localTotal += lookupVal(r, rkE, rkO[baseCompO ^ (1u << o)], rowPtr);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            return;
        }

        int rem = M - e;
        if (k + rem - 1 >= kMin) {
            dfsOdd(e + 1, k, maskE, maskO, dmask, localTotal);
        }
        // k < kMax is guaranteed by early exit above
        uint32_t avail = getAvailO(e, maskO, dmask);
        uint32_t nextMaskE = maskE | (1u << e);
        while (avail) {
            int o = __builtin_ctz(avail);
            avail &= avail - 1;
            dfsOdd(e + 1, k + 1, nextMaskE, maskO | (1u << o), dmask | oddDiagMask[e][o], localTotal);
        }
    }

    struct OddTask {
        int e, k;
        uint32_t maskE, maskO;
        uint64_t dmask;
    };

    void genOddTasks(int e, int targetE, uint32_t fixedE, int k,
                     uint32_t maskE, uint32_t maskO, uint64_t dmask,
                     vector<OddTask>& tasks) const {
        if (e == targetE) {
            tasks.push_back({e, k, maskE, maskO, dmask});
            return;
        }
        int rem = M - e;
        if (e < B) {
            if ((fixedE >> e) & 1u) {
                if (k + 1 <= kMax) {
                    uint32_t avail = getAvailO(e, maskO, dmask);
                    uint32_t nextMaskE = maskE | (1u << e);
                    while (avail) {
                        int o = __builtin_ctz(avail);
                        avail &= avail - 1;
                        genOddTasks(e + 1, targetE, fixedE, k + 1, nextMaskE, maskO | (1u << o), dmask | oddDiagMask[e][o], tasks);
                    }
                }
            } else {
                if (k + rem - 1 >= kMin) {
                    genOddTasks(e + 1, targetE, fixedE, k, maskE, maskO, dmask, tasks);
                }
            }
        } else {
            if (k + rem - 1 >= kMin) {
                genOddTasks(e + 1, targetE, fixedE, k, maskE, maskO, dmask, tasks);
            }
            if (k + 1 <= kMax) {
                uint32_t avail = getAvailO(e, maskO, dmask);
                uint32_t nextMaskE = maskE | (1u << e);
                while (avail) {
                    int o = __builtin_ctz(avail);
                    avail &= avail - 1;
                    genOddTasks(e + 1, targetE, fixedE, k + 1, nextMaskE, maskO | (1u << o), dmask | oddDiagMask[e][o], tasks);
                }
            }
        }
    }

    uint64_t runPartitionOdd(uint32_t fixedE, int numThreads) {
        // Choose targetE >= B so we have plenty of tasks for dynamic load balancing
        int popFixed = __builtin_popcount(fixedE);
        int targetE = B;
        if (popFixed <= 1) targetE = min(B + 2, M - 1);
        else if (popFixed == 2) targetE = min(B + 1, M - 1);

        vector<OddTask> tasks;
        genOddTasks(0, targetE, fixedE, 0, 0, 0, 0, tasks);
        if (tasks.empty()) return 0;

        atomic<size_t> nextTask{0};
        atomic<uint64_t> partTotal{0};
        vector<thread> threads;

        for (int t = 0; t < numThreads; t++) {
            threads.emplace_back([&]() {
                uint64_t localTotal = 0;
                while (true) {
                    size_t idx = nextTask.fetch_add(1, memory_order_relaxed);
                    if (idx >= tasks.size()) break;
                    const auto& tk = tasks[idx];
                    dfsOdd(tk.e, tk.k, tk.maskE, tk.maskO, tk.dmask, localTotal);
                }
                partTotal.fetch_add(localTotal, memory_order_relaxed);
            });
        }
        for (auto& th : threads) th.join();
        return partTotal.load();
    }

    uint64_t solve(int numThreads, double& sEven, double& sOdd, uint64_t& totalOverflows, size_t& peakTableBytes, bool verbose = false) {
        auto tStart = chrono::high_resolution_clock::now();
        collectE(0, 0, 0, 0);
        auto tCol = chrono::high_resolution_clock::now();
        sEven = chrono::duration<double>(tCol - tStart).count();
        sOdd = 0.0;
        totalOverflows = 0;
        peakTableBytes = 0;

        uint64_t grandTotal = 0;
        uint32_t numParts = 1u << B;
        for (uint32_t fixedE = 0; fixedE < numParts; fixedE++) {
            uint32_t compFixedE = partMask ^ fixedE;
            // Quick feasibility check: does this partition have any valid r?
            int compPop = __builtin_popcount(compFixedE);
            int remM = M - B;
            bool feasible = false;
            for (int r = rMin; r <= rMax; r++) {
                int needSub = 2 * r - compPop;
                if (needSub >= 0 && needSub <= remM) { feasible = true; break; }
            }
            if (!feasible || eBuckets[compFixedE].empty()) continue;

            auto t0 = chrono::high_resolution_clock::now();
            buildPartitionEven(compFixedE, numThreads, totalOverflows);
            auto t1 = chrono::high_resolution_clock::now();

            size_t curBytes = 0;
            for (int r = rMin; r <= rMax; r++) curBytes += evenTables[r].size();
            if (curBytes > peakTableBytes) peakTableBytes = curBytes;

            uint64_t pt = runPartitionOdd(fixedE, numThreads);
            auto t2 = chrono::high_resolution_clock::now();

            sEven += chrono::duration<double>(t1 - t0).count();
            sOdd += chrono::duration<double>(t2 - t1).count();
            grandTotal += pt;

            if (verbose && ((fixedE + 1) % max(1u, numParts / 16) == 0 || fixedE + 1 == numParts)) {
                double elapsed = sEven + sOdd;
                cout << "  [part " << (fixedE + 1) << "/" << numParts << "] elapsed="
                     << fixed << setprecision(1) << elapsed << "s (even=" << sEven
                     << "s odd=" << sOdd << "s) partial=" << grandTotal << flush << endl;
            }
        }
        return grandTotal;
    }
};

int main(int argc, char** argv) {
    int numThreads = thread::hardware_concurrency();
    int minM = 13, maxM = 16;
    int forcedB = -1;
    bool verbose = false;
    if (argc > 1) minM = atoi(argv[1]);
    if (argc > 2) maxM = atoi(argv[2]);
    if (argc > 3) forcedB = atoi(argv[3]);
    if (argc > 4) verbose = (atoi(argv[4]) != 0);

    cout << "ColorSplit v2 on " << numThreads << " threads, m=" << minM << ".." << maxM << endl;

    vector<pair<int, uint64_t>> known = {
        {11, 876579ULL},
        {12, 8551800ULL},
        {13, 79595269ULL},
        {14, 764804085ULL},
        {15, 8905825760ULL},
        {16, 112166089619ULL},
        {17, 1423772212734ULL},
        {18, 0ULL}
    };

    for (auto& kv : known) {
        int m = kv.first;
        if (m < minM || m > maxM) continue;
        int b = forcedB >= 0 ? forcedB : max(4, m - 10);
        auto t0 = chrono::high_resolution_clock::now();
        FastSolverV2 solver(m, b);
        double sEven = 0, sOdd = 0;
        uint64_t ov = 0;
        size_t peakBytes = 0;
        uint64_t ans = solver.solve(numThreads, sEven, sOdd, ov, peakBytes, verbose);
        auto t1 = chrono::high_resolution_clock::now();
        double sTot = chrono::duration<double>(t1 - t0).count();

        cout << "n=" << setw(2) << (4*m+1) << " (m=" << setw(2) << m << ", B=" << b
             << "): ans=" << ans;
        if (kv.second) {
            cout << (ans == kv.second ? " [OK]" : " [FAIL exp=" + to_string(kv.second) + "]");
        }
        cout << " | peakTbl=" << fixed << setprecision(2) << (peakBytes / (1024.0 * 1024.0)) << "MB"
             << " | ov=" << ov
             << " | even=" << setprecision(3) << sEven << "s"
             << " | odd=" << sOdd << "s"
             << " | total=" << sTot << "s" << endl;
    }
    return 0;
}
