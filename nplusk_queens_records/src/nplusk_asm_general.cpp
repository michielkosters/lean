// Fast 10-core Bitboard ASM solver for General N+k Queens (OEIS A129553 / A129554 for k=3)
// Uses horizontal mirror symmetry on row 0 (2x speedup) + fast p==0 path + unrolled r==N-2.
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread /tmp/nplusk_a129553.cpp -o /tmp/nplusk_a129553

#include <iostream>
#include <vector>
#include <cstdint>
#include <thread>
#include <atomic>
#include <chrono>
#include <iomanip>

using u64 = uint64_t;

struct GeneralASM {
    int N;
    u64 all_mask;

    // Ultra-fast N-queens tail once p == 0
    u64 solve_no_pawns(int r, u64 col, u64 main_d, u64 anti_d) const {
        u64 avail = (~(col | main_d | anti_d)) & all_mask;
        if (r == N - 2) {
            u64 cnt = 0;
            while (avail) {
                u64 bit = avail & -avail;
                avail ^= bit;
                u64 ncol = col | bit;
                u64 nmain = ((main_d | bit) << 1) & all_mask;
                u64 nanti = (anti_d | bit) >> 1;
                if ((~(ncol | nmain | nanti)) & all_mask) ++cnt;
            }
            return cnt;
        }
        u64 cnt = 0;
        while (avail) {
            u64 bit = avail & -avail;
            avail ^= bit;
            cnt += solve_no_pawns(r + 1, col | bit, ((main_d | bit) << 1) & all_mask, (anti_d | bit) >> 1);
        }
        return cnt;
    }

    u64 solve(int r, int min_c, int p, u64 col, u64 main_d, u64 anti_d) const {
        if (p == 0 && min_c == 0) {
            if (r == N - 1) return ((~(col | main_d | anti_d)) & all_mask) ? 1ULL : 0ULL;
            return solve_no_pawns(r, col, main_d, anti_d);
        }
        if (r == N - 1) {
            return 0; // p > 0 cannot finish in last row
        }

        u64 count = 0;
        u64 free_q = (~(col | main_d | anti_d)) & all_mask & (~0ULL << min_c);
        u64 pawn_eligible_base = col & (all_mask >> 1);

        while (free_q) {
            u64 qbit = free_q & -free_q;
            free_q ^= qbit;
            int colQ = __builtin_ctzll(qbit);

            u64 ncol = col | qbit;
            u64 nmain = main_d | qbit;
            u64 nanti = anti_d | qbit;

            if (p == 0) {
                if (r + 1 == N - 1) {
                    if ((~(ncol | ((nmain << 1) & all_mask) | (nanti >> 1))) & all_mask) ++count;
                } else {
                    count += solve_no_pawns(r + 1, ncol, (nmain << 1) & all_mask, nanti >> 1);
                }
            } else if (r < N - 2) {
                count += solve(r + 1, 0, p, ncol, (nmain << 1) & all_mask, nanti >> 1);
            }

            if (p > 0) {
                u64 pmask = pawn_eligible_base & (~0ULL << (colQ + 1));
                while (pmask) {
                    u64 pbit = pmask & -pmask;
                    pmask ^= pbit;
                    int colP = __builtin_ctzll(pbit);
                    count += solve(r, colP + 1, p - 1,
                                   ncol & ~pbit, nmain & ~pbit, nanti & ~pbit);
                }
            }
        }
        return count;
    }

    struct Task {
        int r, p;
        u64 weight;
        u64 col, main_d, anti_d;
    };

    void expand_row(const Task& tk, int min_c, int p, u64 col, u64 main_d, u64 anti_d, std::vector<Task>& out) const {
        u64 free_q = (~(col | main_d | anti_d)) & all_mask & (~0ULL << min_c);
        u64 pawn_base = col & (all_mask >> 1);
        while (free_q) {
            u64 qbit = free_q & -free_q;
            free_q ^= qbit;
            int colQ = __builtin_ctzll(qbit);
            u64 ncol = col | qbit, nmain = main_d | qbit, nanti = anti_d | qbit;
            if (p == 0 || tk.r < N - 2) {
                out.push_back({tk.r + 1, p, tk.weight, ncol, (nmain << 1) & all_mask, nanti >> 1});
            }
            if (p > 0) {
                u64 pmask = pawn_base & (~0ULL << (colQ + 1));
                while (pmask) {
                    u64 pbit = pmask & -pmask;
                    pmask ^= pbit;
                    int colP = __builtin_ctzll(pbit);
                    expand_row(tk, colP + 1, p - 1, ncol & ~pbit, nmain & ~pbit, nanti & ~pbit, out);
                }
            }
        }
    }

    u64 count_all(int k) const {
        std::vector<Task> tasks;
        int half = N / 2;
        for (int c = 0; c < half; ++c) {
            u64 qbit = 1ULL << c;
            tasks.push_back({1, k, 2ULL, qbit, (qbit << 1) & all_mask, qbit >> 1});
        }
        if (N & 1) {
            u64 qbit = 1ULL << half;
            tasks.push_back({1, k, 1ULL, qbit, (qbit << 1) & all_mask, qbit >> 1});
        }
        // Expand row 1 and row 2 for fine-grained multi-core work stealing
        for (int round = 0; round < 2; ++round) {
            std::vector<Task> next_tasks;
            for (const auto& tk : tasks) {
                expand_row(tk, 0, tk.p, tk.col, tk.main_d, tk.anti_d, next_tasks);
            }
            tasks.swap(next_tasks);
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
                    local += tk.weight * solve(tk.r, 0, tk.p, tk.col, tk.main_d, tk.anti_d);
                }
                total.fetch_add(local, std::memory_order_relaxed);
            });
        }
        for (auto& w : workers) w.join();
        return total.load();
    }
};

int main(int argc, char** argv) {
    int maxN = (argc > 1) ? std::stoi(argv[1]) : 16;
    int k = (argc > 2) ? std::stoi(argv[2]) : 3;
    std::cout << "=== General N+" << k << " Queens (A129553 for k=3) ===\n";
    for (int N = 8; N <= maxN; ++N) {
        GeneralASM solver{N, (1ULL << N) - 1};
        auto t0 = std::chrono::high_resolution_clock::now();
        u64 ans = solver.count_all(k);
        auto t1 = std::chrono::high_resolution_clock::now();
        double s = std::chrono::duration<double>(t1 - t0).count();
        std::cout << "  N=" << std::setw(2) << N << ", k=" << k << " : "
                  << std::setw(15) << ans << "  (" << std::fixed << std::setprecision(3) << s << " s)\n"
                  << std::flush;
    }
    return 0;
}
