// High-speed exact solver for Centrosymmetric N+1 Queens: C_1(N) (N odd)
// Chatham, Doyle, Jeffers, Kosters, Skaggs, Ward (BICA 65, 2012, Table 1)
//
// Optimizations:
//   1. Middle-out centrosymmetric bitboard search (depth m = N/2)
//   2. Exact 2x vertical reflection symmetry breaking:
//      - At d=1: restrict c1 < m (weight 2), or c1 == m with d=2 restricted to c2 < m (weight 2)
//   3. Branchless precomputed lookup tables for twin column/diagonal bitmasks
//   4. Unrolled penultimate depth (d == m-1) popcount
//   5. Dynamic work-stealing across all CPU cores
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread /tmp/nplusk_centro_k1.cpp -o /tmp/nplusk_centro_k1

#include <iostream>
#include <vector>
#include <cstdint>
#include <thread>
#include <atomic>
#include <chrono>
#include <iomanip>

using u64 = uint64_t;

struct CentroNPlus1Fast {
    int N, m;
    u64 all_mask;
    u64 col_pair[32];
    u64 twin_main[16][32];
    u64 twin_anti[16][32];

    void init(int n) {
        N = n;
        m = n / 2;
        all_mask = (1ULL << n) - 1;
        for (int c = 0; c < N; ++c) {
            int c2 = N - 1 - c;
            col_pair[c] = (1ULL << c) | (1ULL << c2);
        }
        for (int d = 1; d <= m; ++d) {
            for (int c = 0; c < N; ++c) {
                int c2 = N - 1 - c;
                u64 tm = 0, ta = 0;
                if (c != m - d) {
                    int cm = c2 - 2 * d - 1;
                    if (cm >= 0) tm = 1ULL << cm;
                }
                if (c != m + d) {
                    int ca = c2 + 2 * d + 1;
                    if (ca < N) ta = 1ULL << ca;
                }
                twin_main[d][c] = tm;
                twin_anti[d][c] = ta;
            }
        }
    }

    u64 dfs(int d, u64 col, u64 main_d, u64 anti_d) const {
        u64 avail = (~(col | main_d | anti_d)) & all_mask;
        const u64* tm = twin_main[d];
        const u64* ta = twin_anti[d];
        if (d == m - 1) {
            u64 cnt = 0;
            while (avail) {
                u64 bit = avail & -avail;
                avail ^= bit;
                int c = __builtin_ctzll(bit);
                u64 ncol  = col | col_pair[c];
                u64 nmain = ((main_d | bit) >> 1) | tm[c];
                u64 nanti = (((anti_d | bit) << 1) & all_mask) | ta[c];
                cnt += (u64)__builtin_popcountll((~(ncol | nmain | nanti)) & all_mask);
            }
            return cnt;
        }
        u64 cnt = 0;
        while (avail) {
            u64 bit = avail & -avail;
            avail ^= bit;
            int c = __builtin_ctzll(bit);
            u64 ncol  = col | col_pair[c];
            u64 nmain = ((main_d | bit) >> 1) | tm[c];
            u64 nanti = (((anti_d | bit) << 1) & all_mask) | ta[c];
            cnt += dfs(d + 1, ncol, nmain, nanti);
        }
        return cnt;
    }

    u64 count_all() const {
        if ((N & 1) == 0 || N < 7) return 0;

        struct Task { int d; u64 col, main_d, anti_d; };
        std::vector<Task> tasks;

        // Vertical reflection symmetry:
        // (m, c0) is fixed; (m-1, c1) swaps with (m-1, N-1-c1).
        // Case 1: c1 < m (weight 2) -> expand d=2 into tasks for fine-grained load balancing!
        // Case 2: c1 == m -> at d=2, restrict c2 < m (weight 2), expand d=3 into tasks!
        for (int c0 = 0; c0 < m; ++c0) {
            u64 col0 = col_pair[c0];
            u64 main0 = col0 >> 1;
            u64 anti0 = (col0 << 1) & all_mask;
            u64 avail1 = (~(col0 | main0 | anti0)) & all_mask;

            // Restrict c1 <= m
            u64 avail1_sym = avail1 & ((1ULL << (m + 1)) - 1);
            while (avail1_sym) {
                u64 bit1 = avail1_sym & -avail1_sym;
                avail1_sym ^= bit1;
                int c1 = __builtin_ctzll(bit1);

                u64 col1  = col0 | col_pair[c1];
                u64 main1 = ((main0 | bit1) >> 1) | twin_main[1][c1];
                u64 anti1 = (((anti0 | bit1) << 1) & all_mask) | twin_anti[1][c1];

                u64 avail2 = (~(col1 | main1 | anti1)) & all_mask;
                if (c1 == m) {
                    // col m is already used, so c2 != m; restrict c2 < m for 2x symmetry
                    avail2 &= ((1ULL << m) - 1);
                }

                if (m == 2) {
                    // d=2 is the last row
                    // handled below via count? N >= 7 means m >= 3!
                }
                while (avail2) {
                    u64 bit2 = avail2 & -avail2;
                    avail2 ^= bit2;
                    int c2 = __builtin_ctzll(bit2);

                    u64 col2  = col1 | col_pair[c2];
                    u64 main2 = ((main1 | bit2) >> 1) | twin_main[2][c2];
                    u64 anti2 = (((anti1 | bit2) << 1) & all_mask) | twin_anti[2][c2];

                    if (m == 3) {
                        // d=3 is the last row
                        tasks.push_back({3, col2, main2, anti2});
                    } else {
                        tasks.push_back({3, col2, main2, anti2});
                    }
                }
            }
        }

        std::atomic<size_t> idx{0};
        std::atomic<u64> total{0};
        unsigned nthreads = std::thread::hardware_concurrency();
        if (nthreads == 0) nthreads = 8;
        std::vector<std::thread> workers;
        for (unsigned t = 0; t < nthreads; ++t) {
            workers.emplace_back([&]() {
                u64 local = 0;
                while (true) {
                    size_t i = idx.fetch_add(1, std::memory_order_relaxed);
                    if (i >= tasks.size()) break;
                    const auto& tk = tasks[i];
                    if (tk.d == m) {
                        local += (u64)__builtin_popcountll((~(tk.col | tk.main_d | tk.anti_d)) & all_mask);
                    } else {
                        local += dfs(tk.d, tk.col, tk.main_d, tk.anti_d);
                    }
                }
                total.fetch_add(local, std::memory_order_relaxed);
            });
        }
        for (auto& w : workers) w.join();
        return 2ULL * total.load();
    }
};

int main(int argc, char** argv) {
    int maxN = (argc > 1) ? std::stoi(argv[1]) : 29;

    // Known values from Chatham-Kosters 2012 Table 1 (N=7..25) + previously verified N=27
    const std::pair<int, u64> known[] = {
        {7, 4}, {9, 20}, {11, 72}, {13, 200}, {15, 2608}, {17, 17040},
        {19, 100536}, {21, 952392}, {23, 9969216}, {25, 101557176},
        {27, 1019126776ULL}
    };

    std::cout << "=== Centrosymmetric N+1 Queens: C_1(N) ===\n";
    for (int N = 7; N <= maxN; N += 2) {
        CentroNPlus1Fast solver;
        solver.init(N);
        auto t0 = std::chrono::high_resolution_clock::now();
        u64 ans = solver.count_all();
        auto t1 = std::chrono::high_resolution_clock::now();
        double s = std::chrono::duration<double>(t1 - t0).count();

        std::string status = "NEW RECORD";
        for (auto [kn, kv] : known) {
            if (kn == N) {
                if (ans == kv) status = (N == 27) ? "VERIFIED (2x match)" : "VERIFIED";
                else {
                    std::cerr << "MISMATCH at N=" << N << ": got " << ans << " expected " << kv << "\n";
                    return 1;
                }
            }
        }
        std::cout << "  C_1(" << std::setw(2) << N << ") = " << std::setw(15) << ans
                  << "  (" << std::fixed << std::setprecision(3) << s << " s)  [" << status << "]\n"
                  << std::flush;
    }
    return 0;
}
