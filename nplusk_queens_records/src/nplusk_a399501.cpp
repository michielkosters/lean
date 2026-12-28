// Fast exact solver for OEIS A399501 (all valid 2-pawn placements for N+2 queens)
// and OEIS A399625 (D4-inequivalent valid 2-pawn placements for N+2 queens).
//
// Uses:
//   1. D4 orbit reduction
//   2. Exact mathematical pruning (interior-only, non-adjacent same row/col, no interior corners)
//   3. Dual-MRV (Row-segment + Col-segment) exact cover solver with bitmasks:
//      - Checks both remaining row-segments and col-segments at every node
//      - Immediate unit propagation & 0-domain pruning
//   4. Fast randomized-order Dual-MRV witness attempt (small node budget) before
//      exhaustive Dual-MRV proof — 100% exact (zero false positives, zero false negatives).
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread /tmp/nplusk_a399501.cpp -o /tmp/nplusk_a399501

#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <thread>
#include <atomic>
#include <chrono>
#include <iomanip>

using u64 = uint64_t;

struct PawnPair {
    int r1, c1, r2, c2;
    int orbit_size;
};

static bool is_canonical_pair(int N, int r1, int c1, int r2, int c2, int& orbit_size) {
    auto encode = [N](int a, int b) -> int {
        if (a > b) std::swap(a, b);
        return a * (N * N) + b;
    };
    int orig = encode(r1 * N + c1, r2 * N + c2);
    int imgs[8];
    int n_imgs = 0;
    for (int t = 0; t < 8; ++t) {
        auto tr = [N, t](int r, int c) -> int {
            int nr = r, nc = c;
            if (t & 1) std::swap(nr, nc);
            if (t & 2) nr = N - 1 - nr;
            if (t & 4) nc = N - 1 - nc;
            return nr * N + nc;
        };
        int code = encode(tr(r1, c1), tr(r2, c2));
        if (code < orig) return false;
        imgs[n_imgs++] = code;
    }
    std::sort(imgs, imgs + 8);
    orbit_size = (int)(std::unique(imgs, imgs + 8) - imgs);
    return true;
}

// Dual-MRV Exact Cover Solver for fixed 2-pawn placements (N <= 30)
struct FixedTwoPawnSolver {
    int N;
    int num_rseg; // N + 2
    int num_cseg; // N + 2

    struct Cell {
        uint8_t rs;
        uint8_t cs;
        u64 mbit;
        u64 abit;
    };

    int rseg_len[34];
    Cell rseg_cells[34][32];

    int cseg_len[34];
    Cell cseg_cells[34][32];

    bool init(int n, int r1, int c1, int r2, int c2) {
        N = n;
        // Interior check
        if (r1 <= 0 || r1 >= N - 1 || c1 <= 0 || c1 >= N - 1) return false;
        if (r2 <= 0 || r2 >= N - 1 || c2 <= 0 || c2 >= N - 1) return false;
        // Interior corners (1,1), (1,N-2), (N-2,1), (N-2,N-2) are mathematically impossible:
        // e.g. pawn at (1,1) forces queens at (0,1) and (1,0), which attack diagonally with no square between them.
        auto is_corner = [n](int r, int c) {
            return (r == 1 || r == n - 2) && (c == 1 || c == n - 2);
        };
        if (is_corner(r1, c1) || is_corner(r2, c2)) return false;
        // Adjacent in same row or col
        if (r1 == r2 && std::abs(c1 - c2) <= 1) return false;
        if (c1 == c2 && std::abs(r1 - r2) <= 1) return false;

        int rseg_id[32][32];
        int cseg_id[32][32];
        int mseg_id[32][32];
        int aseg_id[32][32];

        auto is_pawn = [&](int r, int c) {
            return (r == r1 && c == c1) || (r == r2 && c == c2);
        };

        num_rseg = 0;
        for (int r = 0; r < N; ++r) {
            int seg = -1;
            for (int c = 0; c < N; ++c) {
                if (is_pawn(r, c)) {
                    seg = -1;
                } else {
                    if (seg == -1) {
                        seg = num_rseg++;
                        rseg_len[seg] = 0;
                    }
                    rseg_id[r][c] = seg;
                }
            }
        }
        if (num_rseg != N + 2) return false;

        num_cseg = 0;
        for (int c = 0; c < N; ++c) {
            int seg = -1;
            for (int r = 0; r < N; ++r) {
                if (is_pawn(r, c)) {
                    seg = -1;
                } else {
                    if (seg == -1) {
                        seg = num_cseg++;
                        cseg_len[seg] = 0;
                    }
                    cseg_id[r][c] = seg;
                }
            }
        }
        if (num_cseg != N + 2) return false;

        int num_mseg = 0;
        for (int d = -(N - 1); d <= N - 1; ++d) {
            int seg = -1;
            int r_start = std::max(0, d);
            int r_end = std::min(N - 1, N - 1 + d);
            for (int r = r_start; r <= r_end; ++r) {
                int c = r - d;
                if (is_pawn(r, c)) {
                    seg = -1;
                } else {
                    if (seg == -1) seg = num_mseg++;
                    mseg_id[r][c] = seg;
                }
            }
        }

        int num_aseg = 0;
        for (int s = 0; s <= 2 * N - 2; ++s) {
            int seg = -1;
            int r_start = std::max(0, s - (N - 1));
            int r_end = std::min(N - 1, s);
            for (int r = r_start; r <= r_end; ++r) {
                int c = s - r;
                if (is_pawn(r, c)) {
                    seg = -1;
                } else {
                    if (seg == -1) seg = num_aseg++;
                    aseg_id[r][c] = seg;
                }
            }
        }

        for (int r = 0; r < N; ++r) {
            for (int c = 0; c < N; ++c) {
                if (is_pawn(r, c)) continue;
                int rs = rseg_id[r][c];
                int cs = cseg_id[r][c];
                Cell cell{(uint8_t)rs, (uint8_t)cs, 1ULL << mseg_id[r][c], 1ULL << aseg_id[r][c]};
                rseg_cells[rs][rseg_len[rs]++] = cell;
                cseg_cells[cs][cseg_len[cs]++] = cell;
            }
        }
        return true;
    }

    // Dual-MRV DFS. If budget >= 0, stops after budget nodes (returns false if inconclusive).
    // If budget < 0, runs exhaustively (100% exact).
    bool dfs(u64 rem_r, u64 rem_c, u64 used_m, u64 used_a, int& budget, u64& rng) const {
        if (rem_r == 0) return true;
        if (budget == 0) return false;
        if (budget > 0) --budget;

        int best_type = 0; // 0 = row, 1 = col
        int best_id = -1;
        int best_cnt = 100;
        uint32_t best_mask = 0;

        // Scan remaining row-segments
        u64 tr = rem_r;
        while (tr) {
            int rs = __builtin_ctzll(tr);
            tr &= tr - 1;
            int len = rseg_len[rs];
            const Cell* cells = rseg_cells[rs];
            int cnt = 0;
            uint32_t vmask = 0;
            for (int i = 0; i < len; ++i) {
                if ((rem_c & (1ULL << cells[i].cs)) &&
                    !((cells[i].mbit & used_m) | (cells[i].abit & used_a))) {
                    vmask |= (1U << i);
                    ++cnt;
                }
            }
            if (cnt == 0) return false;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_type = 0;
                best_id = rs;
                best_mask = vmask;
            }
        }

        // Scan remaining col-segments (even if best_cnt == 1, we check for 0-domain prune!)
        u64 tc = rem_c;
        while (tc) {
            int cs = __builtin_ctzll(tc);
            tc &= tc - 1;
            int len = cseg_len[cs];
            const Cell* cells = cseg_cells[cs];
            int cnt = 0;
            uint32_t vmask = 0;
            for (int i = 0; i < len; ++i) {
                if ((rem_r & (1ULL << cells[i].rs)) &&
                    !((cells[i].mbit & used_m) | (cells[i].abit & used_a))) {
                    vmask |= (1U << i);
                    ++cnt;
                }
            }
            if (cnt == 0) return false;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_type = 1;
                best_id = cs;
                best_mask = vmask;
            }
        }

        const Cell* cells = (best_type == 0) ? rseg_cells[best_id] : cseg_cells[best_id];

        // If randomized witness mode (budget >= 0) and best_cnt > 1, shuffle choice order slightly
        if (budget >= 0 && best_cnt > 1) {
            int idx_list[32];
            int n = 0;
            uint32_t m = best_mask;
            while (m) {
                idx_list[n++] = __builtin_ctz(m);
                m &= m - 1;
            }
            // xorshift64*
            for (int i = n - 1; i > 0; --i) {
                rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
                int j = (int)((rng * 2685821657736338717ULL) % (u64)(i + 1));
                std::swap(idx_list[i], idx_list[j]);
            }
            for (int k = 0; k < n; ++k) {
                const Cell& c = cells[idx_list[k]];
                if (dfs(rem_r ^ (1ULL << c.rs),
                        rem_c ^ (1ULL << c.cs),
                        used_m | c.mbit,
                        used_a | c.abit,
                        budget, rng)) {
                    return true;
                }
                if (budget == 0) return false;
            }
            return false;
        }

        uint32_t m = best_mask;
        while (m) {
            int i = __builtin_ctz(m);
            m &= m - 1;
            const Cell& c = cells[i];
            if (dfs(rem_r ^ (1ULL << c.rs),
                    rem_c ^ (1ULL << c.cs),
                    used_m | c.mbit,
                    used_a | c.abit,
                    budget, rng)) {
                return true;
            }
        }
        return false;
    }

    bool has_solution(u64 seed) const {
        u64 all_r = (1ULL << num_rseg) - 1;
        u64 all_c = (1ULL << num_cseg) - 1;
        // Phase 1: up to 8 fast randomized-order Dual-MRV probes (budget 250 nodes each)
        u64 rng = seed ? seed : 0x9e3779b97f4a7c15ULL;
        for (int attempt = 0; attempt < 8; ++attempt) {
            int budget = 250;
            if (dfs(all_r, all_c, 0, 0, budget, rng)) return true;
            // If budget > 0, it exhausted the ENTIRE search tree and proved UNSAT!
            if (budget > 0) return false;
        }
        // Phase 2: 100% exact exhaustive Dual-MRV proof
        int unlimited = -1;
        return dfs(all_r, all_c, 0, 0, unlimited, rng);
    }
};

struct Result {
    u64 a399501;
    u64 a399625;
    double ms;
    size_t orbits_tested;
    size_t unsat_orbits;
};

static Result compute_N(int N) {
    auto t0 = std::chrono::high_resolution_clock::now();
    std::vector<PawnPair> pairs;
    int inner = N - 2;
    int total_inner = inner * inner;
    pairs.reserve(total_inner * total_inner / 16 + 100);

    auto is_corner = [N](int r, int c) {
        return (r == 1 || r == N - 2) && (c == 1 || c == N - 2);
    };

    for (int i = 0; i < total_inner; ++i) {
        int r1 = 1 + i / inner;
        int c1 = 1 + i % inner;
        if (is_corner(r1, c1)) continue;
        for (int j = i + 1; j < total_inner; ++j) {
            int r2 = 1 + j / inner;
            int c2 = 1 + j % inner;
            if (is_corner(r2, c2)) continue;
            if (r1 == r2 && std::abs(c1 - c2) <= 1) continue;
            if (c1 == c2 && std::abs(r1 - r2) <= 1) continue;
            int orb = 0;
            if (is_canonical_pair(N, r1, c1, r2, c2, orb)) {
                pairs.push_back({r1, c1, r2, c2, orb});
            }
        }
    }

    std::atomic<size_t> idx{0};
    std::atomic<u64> tot_all{0};
    std::atomic<u64> tot_ineq{0};
    std::atomic<size_t> tot_unsat{0};

    unsigned nthreads = std::thread::hardware_concurrency();
    if (nthreads == 0) nthreads = 8;
    std::vector<std::thread> workers;
    workers.reserve(nthreads);

    for (unsigned t = 0; t < nthreads; ++t) {
        workers.emplace_back([&]() {
            FixedTwoPawnSolver solver;
            u64 loc_all = 0, loc_ineq = 0;
            size_t loc_unsat = 0;
            while (true) {
                size_t k = idx.fetch_add(1, std::memory_order_relaxed);
                if (k >= pairs.size()) break;
                const auto& p = pairs[k];
                if (solver.init(N, p.r1, p.c1, p.r2, p.c2) &&
                    solver.has_solution((u64)(k + 1) * 0x517cc1b727220a95ULL)) {
                    loc_all += (u64)p.orbit_size;
                    loc_ineq += 1;
                } else {
                    loc_unsat += 1;
                }
            }
            tot_all.fetch_add(loc_all, std::memory_order_relaxed);
            tot_ineq.fetch_add(loc_ineq, std::memory_order_relaxed);
            tot_unsat.fetch_add(loc_unsat, std::memory_order_relaxed);
        });
    }
    for (auto& w : workers) w.join();

    auto t1 = std::chrono::high_resolution_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    return {tot_all.load(), tot_ineq.load(), ms, pairs.size(), tot_unsat.load()};
}

int main(int argc, char** argv) {
    int maxN = (argc > 1) ? std::stoi(argv[1]) : 25;

    const u64 known_501[20] = {
        0, 0, 0, 0, 0, 0, 0,
        2, 38, 158, 598, 1884, 3834, 6230, 9026, 12770, 17460, 23310, 30494, 39198
    };
    const u64 known_625[20] = {
        0, 0, 0, 0, 0, 0, 0,
        1, 6, 22, 78, 257, 503, 824, 1170, 1665, 2244, 3010, 3896, 5028
    };

    std::cout << "N  |   A399501 (all)  | A399625 (D4) | Orbits | Unsat | Time (ms) | Status\n";
    std::cout << "---+------------------+--------------+--------+-------+-----------+-------\n";

    bool all_ok = true;
    for (int N = 7; N <= maxN; ++N) {
        auto res = compute_N(N);
        std::string status = "NEW RECORD";
        if (N <= 19) {
            if (res.a399501 == known_501[N] && res.a399625 == known_625[N]) {
                status = "VERIFIED";
            } else {
                status = "MISMATCH!";
                all_ok = false;
            }
        }
        std::cout << std::setw(2) << N << " | "
                  << std::setw(16) << res.a399501 << " | "
                  << std::setw(12) << res.a399625 << " | "
                  << std::setw(6) << res.orbits_tested << " | "
                  << std::setw(5) << res.unsat_orbits << " | "
                  << std::setw(9) << std::fixed << std::setprecision(2) << res.ms << " | "
                  << status << "\n" << std::flush;
        if (!all_ok) return 1;
    }
    return 0;
}
