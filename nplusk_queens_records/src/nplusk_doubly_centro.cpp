// Ultra-fast exact Bitboard Line-Orbit Solver for Doubly Centrosymmetric (90-deg) N+k Queens: DC_k(N)
// Chatham, Doyle, Jeffers, Kosters, Skaggs, Ward (BICA 65, 2012, Table 3)
//
// Mathematical Architecture:
//   - Valid iff (N mod 4 in {0,1} and k mod 4 == 0) OR (N mod 4 == 3 and k mod 4 == 1).
//   - Fix t = k/4 pawn 4-orbits (canonicalized under D4/C4 reflection for ~2x speedup),
//     plus center pawn (m,m) if N mod 4 == 3 (or center queen (m,m) if N mod 4 == 1).
//   - Partition remaining board into row/col/main-diag/anti-diag segments, and quotient by C4:
//       * Exactly M = 2*(s + t) <= 24 line-segment 4-orbits (fits in uint32_t)
//       * At most D <= 56 diagonal-segment orbits (fits in uint64_t)
//   - Each valid Queen 4-orbit covers exactly 2 distinct line-segment orbits and 2 diagonal-segment orbits.
//   - Count exact matchings of the M line-segment orbits with disjoint diagonal-segment orbits!
//     (Depth = s + t <= 12, inner loop is 2 bitwise ANDs + 2 bitwise ORs!)
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread /tmp/nplusk_doubly_centro.cpp -o /tmp/nplusk_doubly_centro

#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <thread>
#include <atomic>
#include <chrono>
#include <iomanip>

using u32 = uint32_t;
using u64 = uint64_t;

struct Cand {
    u32 other_bit;
    u64 diag_mask;
};

struct FixedDCPawnsSolver {
    int N;
    int M; // number of line-segment orbits = 2*(s + t)
    int adj_len[32];
    Cand adj[32][64]; // each line-segment orbit has at most N <= 50 candidates

    // Static ordering? Even better: pick first uncovered line-segment orbit with smallest adj_len
    // (or dynamic MRV over remaining M <= 24 orbits? Let's test: static sorted by adj_len is
    //  ultra-fast, AND at depth <= 6 dynamic MRV can prune dead ends early!).
    // Let's sort line-segment orbits by adj_len ascending during init, then use simple
    // first-uncovered bit `__builtin_ctz(~used_lines)` — ZERO loop overhead in inner DFS!
    // Wait: let's also check if any line has 0 candidates -> return 0 immediately!

    bool init(int n, const std::vector<std::pair<int,int>>& pawn_reps, bool center_q, bool center_p) {
        N = n;
        int m = N / 2;

        bool is_pawn[52][52] = {};
        if (center_p) is_pawn[m][m] = true;
        for (auto [r, c] : pawn_reps) {
            int rs[4] = {r, c, N - 1 - r, N - 1 - c};
            int cs[4] = {c, N - 1 - r, N - 1 - c, r};
            for (int k = 0; k < 4; ++k) {
                is_pawn[rs[k]][cs[k]] = true;
            }
        }

        // Quick validity check: no pawn on boundary, no two adjacent pawns in same row/col
        for (int r = 0; r < N; ++r) {
            for (int c = 0; c < N; ++c) {
                if (!is_pawn[r][c]) continue;
                if (r == 0 || r == N - 1 || c == 0 || c == N - 1) return false;
                if (is_pawn[r][c + 1] || is_pawn[r + 1][c]) return false;
            }
        }

        // Assign row-segment IDs and col-segment IDs
        int rseg[52][52], cseg[52][52], mseg[52][52], aseg[52][52];
        int nrseg = 0, ncseg = 0, nmseg = 0, naseg = 0;

        for (int r = 0; r < N; ++r) {
            int s = -1;
            for (int c = 0; c < N; ++c) {
                if (is_pawn[r][c]) { s = -1; rseg[r][c] = -1; }
                else { if (s == -1) s = nrseg++; rseg[r][c] = s; }
            }
        }
        for (int c = 0; c < N; ++c) {
            int s = -1;
            for (int r = 0; r < N; ++r) {
                if (is_pawn[r][c]) { s = -1; cseg[r][c] = -1; }
                else { if (s == -1) s = ncseg++; cseg[r][c] = s; }
            }
        }
        for (int d = -(N - 1); d <= N - 1; ++d) {
            int s = -1;
            int r0 = std::max(0, d), r1 = std::min(N - 1, N - 1 + d);
            for (int r = r0; r <= r1; ++r) {
                int c = r - d;
                if (is_pawn[r][c]) { s = -1; mseg[r][c] = -1; }
                else { if (s == -1) s = nmseg++; mseg[r][c] = s; }
            }
        }
        for (int sum = 0; sum <= 2 * N - 2; ++sum) {
            int s = -1;
            int r0 = std::max(0, sum - (N - 1)), r1 = std::min(N - 1, sum);
            for (int r = r0; r <= r1; ++r) {
                int c = sum - r;
                if (is_pawn[r][c]) { s = -1; aseg[r][c] = -1; }
                else { if (s == -1) s = naseg++; aseg[r][c] = s; }
            }
        }

        // Center queen (if N % 4 == 1) already covers its row, col, main-diag, anti-diag segments
        int cq_r = center_q ? rseg[m][m] : -1;
        int cq_c = center_q ? cseg[m][m] : -1;
        int cq_m = center_q ? mseg[m][m] : -1;
        int cq_a = center_q ? aseg[m][m] : -1;

        // Quotient row+col segments by C4 -> line-segment orbits
        // Total row+col segments = nrseg + ncseg; id in [0, nrseg) for row, [nrseg, nrseg+ncseg) for col
        int line_orb[256];
        std::fill(line_orb, line_orb + nrseg + ncseg, -1);
        int num_line_orb = 0;

        for (int r = 0; r < N; ++r) {
            for (int c = 0; c < N; ++c) {
                if (is_pawn[r][c]) continue;
                int rs0 = rseg[r][c];
                if (rs0 == cq_r) continue;
                if (line_orb[rs0] != -1) continue;
                // Find the 4-orbit of row-segment rs0 under R:
                // (r,c) -> (c, N-1-r) [col-seg] -> (N-1-r, N-1-c) [row-seg] -> (N-1-c, r) [col-seg]
                int id0 = rs0;
                int id1 = nrseg + cseg[c][N - 1 - r];
                int id2 = rseg[N - 1 - r][N - 1 - c];
                int id3 = nrseg + cseg[N - 1 - c][r];
                line_orb[id0] = num_line_orb;
                line_orb[id1] = num_line_orb;
                line_orb[id2] = num_line_orb;
                line_orb[id3] = num_line_orb;
                ++num_line_orb;
            }
        }
        M = num_line_orb;
        if (M > 30 || (M & 1)) return false;

        // Quotient main+anti diag segments by C4 -> diag-segment orbits
        int diag_orb[512];
        std::fill(diag_orb, diag_orb + nmseg + naseg, -1);
        int num_diag_orb = 0;

        for (int r = 0; r < N; ++r) {
            for (int c = 0; c < N; ++c) {
                if (is_pawn[r][c]) continue;
                int ms0 = mseg[r][c];
                if (ms0 == cq_m) continue;
                if (diag_orb[ms0] != -1) continue;
                // Under R: main-diag -> anti-diag -> main-diag -> anti-diag
                int id0 = ms0;
                int id1 = nmseg + aseg[c][N - 1 - r];
                int id2 = mseg[N - 1 - r][N - 1 - c];
                int id3 = nmseg + aseg[N - 1 - c][r];
                diag_orb[id0] = num_diag_orb;
                diag_orb[id1] = num_diag_orb;
                diag_orb[id2] = num_diag_orb;
                diag_orb[id3] = num_diag_orb;
                ++num_diag_orb;
            }
        }
        assert(num_diag_orb <= 64);

        // Collect all valid Queen 4-orbits from fundamental domain:
        // 0 <= r < (N+1)/2, 0 <= c < N/2
        struct RawCand { int l1, l2; u64 dmask; };
        std::vector<RawCand> cands;
        cands.reserve(N * N / 4);

        int r_lim = (N + 1) / 2;
        int c_lim = N / 2;
        for (int r = 0; r < r_lim; ++r) {
            for (int c = 0; c < c_lim; ++c) {
                if (is_pawn[r][c]) continue;
                int rs0 = rseg[r][c], cs0 = cseg[r][c], ms0 = mseg[r][c], as0 = aseg[r][c];
                // Cannot attack center queen
                if (rs0 == cq_r || cs0 == cq_c || ms0 == cq_m || as0 == cq_a) continue;

                // Check self-attacks among the 4 rotated copies of (r, c)
                int r1 = c, c1 = N - 1 - r;
                int r2 = N - 1 - r, c2 = N - 1 - c;
                int r3 = N - 1 - c, c3 = r;

                // Same row-segment with any of the 3 other copies?
                if (rseg[r1][c1] == rs0 || rseg[r2][c2] == rs0 || rseg[r3][c3] == rs0) continue;
                // Same col-segment?
                if (cseg[r1][c1] == cs0 || cseg[r2][c2] == cs0 || cseg[r3][c3] == cs0) continue;
                // Same main-diag-segment?
                if (mseg[r1][c1] == ms0 || mseg[r2][c2] == ms0 || mseg[r3][c3] == ms0) continue;
                // Same anti-diag-segment?
                if (aseg[r1][c1] == as0 || aseg[r2][c2] == as0 || aseg[r3][c3] == as0) continue;

                int l1 = line_orb[rs0];
                int l2 = line_orb[nrseg + cs0];
                if (l1 == l2) continue; // should already be caught above, extra safety

                int d1 = diag_orb[ms0];
                int d2 = diag_orb[nmseg + as0];
                u64 dmask = (1ULL << d1) | (1ULL << d2);
                cands.push_back({l1, l2, dmask});
            }
        }

        // Count degrees of each line-segment orbit and sort orbits by degree ascending
        int deg[32] = {};
        for (const auto& cd : cands) {
            deg[cd.l1]++;
            deg[cd.l2]++;
        }
        for (int i = 0; i < M; ++i) {
            if (deg[i] == 0) return false;
        }

        int perm[32], inv_perm[32];
        for (int i = 0; i < M; ++i) perm[i] = i;
        std::sort(perm, perm + M, [&](int a, int b) { return deg[a] < deg[b]; });
        for (int i = 0; i < M; ++i) inv_perm[perm[i]] = i;

        for (int i = 0; i < M; ++i) adj_len[i] = 0;
        for (const auto& cd : cands) {
            int a = inv_perm[cd.l1];
            int b = inv_perm[cd.l2];
            if (a > b) std::swap(a, b);
            // Store ONLY on the smaller index `a`!
            // Because we always pick the SMALLEST uncovered index `a`, any candidate
            // connecting `a` to `b > a` is guaranteed to be found in adj[a]!
            adj[a][adj_len[a]++] = {1U << b, cd.dmask};
        }
        return true;
    }

    u64 dfs(u32 rem_lines, u64 used_diags) const {
        if (rem_lines == 0) return 1ULL;
        int a = __builtin_ctz(rem_lines);
        u32 next_base = rem_lines ^ (1U << a);
        int len = adj_len[a];
        const Cand* list = adj[a];

        // Unroll last step (when only 2 bits left in rem_lines)
        if ((next_base & (next_base - 1)) == 0) {
            u64 cnt = 0;
            for (int i = 0; i < len; ++i) {
                if ((next_base & list[i].other_bit) && !(used_diags & list[i].diag_mask)) {
                    ++cnt;
                }
            }
            return cnt;
        }

        u64 cnt = 0;
        for (int i = 0; i < len; ++i) {
            u32 ob = list[i].other_bit;
            if ((next_base & ob) && !(used_diags & list[i].diag_mask)) {
                cnt += dfs(next_base ^ ob, used_diags | list[i].diag_mask);
            }
        }
        return cnt;
    }

    u64 count() const {
        if (M == 0) return 1ULL;
        u32 all_lines = (1U << M) - 1;
        return dfs(all_lines, 0ULL);
    }
};

// Map any square (r, c) != center to its unique C4 representative in fundamental domain
static std::pair<int,int> c4_rep(int N, int r, int c) {
    int r_lim = (N + 1) / 2;
    int c_lim = N / 2;
    for (int k = 0; k < 4; ++k) {
        if (r < r_lim && c < c_lim) return {r, c};
        int nr = c, nc = N - 1 - r;
        r = nr; c = nc;
    }
    return {r, c};
}

// Compute DC_k(N) for t = k/4 in {0, 1, 2}
static u64 compute_DC(int N, int k) {
    int rmod = N % 4, kmod = k % 4;
    bool center_q = false, center_p = false;
    if ((rmod == 0 || rmod == 1) && kmod == 0) {
        center_q = (rmod == 1);
    } else if (rmod == 3 && kmod == 1) {
        center_p = true;
    } else {
        return 0;
    }

    int t = k / 4;
    if (t == 0) {
        FixedDCPawnsSolver solver;
        if (!solver.init(N, {}, center_q, center_p)) return 0;
        return solver.count();
    }

    // Enumerate interior fundamental-domain squares for pawn orbits
    // Must not be on boundary (r==0, r==N-1, c==0, c==N-1) or interior corners (1,1) etc.
    int r_lim = (N + 1) / 2;
    int c_lim = N / 2;
    std::vector<std::pair<int,int>> valid_pawns;
    for (int r = 1; r < r_lim; ++r) {
        for (int c = 1; c < c_lim; ++c) {
            if (r == 1 && c == 1) continue; // interior corner (1,1)
            valid_pawns.push_back({r, c});
        }
    }

    // Build reflection-canonical pawn-orbit tasks (under transpose (r,c)->(c,r) mod C4)
    struct PawnTask {
        std::vector<std::pair<int,int>> reps;
        u64 weight;
    };
    std::vector<PawnTask> tasks;

    auto encode_pt = [N](std::pair<int,int> p) { return p.first * N + p.second; };

    if (t == 1) {
        for (auto p : valid_pawns) {
            auto tp = c4_rep(N, p.second, p.first);
            int e1 = encode_pt(p), e2 = encode_pt(tp);
            if (e1 > e2) continue;
            tasks.push_back({{p}, (e1 == e2) ? 1ULL : 2ULL});
        }
    } else if (t == 2) {
        size_t V = valid_pawns.size();
        tasks.reserve(V * V / 4 + 100);
        for (size_t i = 0; i < V; ++i) {
            auto p1 = valid_pawns[i];
            auto tp1 = c4_rep(N, p1.second, p1.first);
            int e1 = encode_pt(p1), te1 = encode_pt(tp1);
            for (size_t j = i + 1; j < V; ++j) {
                auto p2 = valid_pawns[j];
                auto tp2 = c4_rep(N, p2.second, p2.first);
                int e2 = encode_pt(p2), te2 = encode_pt(tp2);
                int a = std::min(e1, e2), b = std::max(e1, e2);
                int ta = std::min(te1, te2), tb = std::max(te1, te2);
                if (a > ta || (a == ta && b > tb)) continue;
                u64 w = (a == ta && b == tb) ? 1ULL : 2ULL;
                tasks.push_back({{p1, p2}, w});
            }
        }
    } else {
        std::cerr << "Only t = k/4 in {0, 1, 2} supported!\n";
        return 0;
    }

    std::atomic<size_t> idx{0};
    std::atomic<u64> total{0};
    unsigned nthreads = std::thread::hardware_concurrency();
    if (nthreads == 0) nthreads = 8;
    std::vector<std::thread> workers;
    for (unsigned th = 0; th < nthreads; ++th) {
        workers.emplace_back([&]() {
            FixedDCPawnsSolver solver;
            u64 local = 0;
            while (true) {
                size_t i = idx.fetch_add(1, std::memory_order_relaxed);
                if (i >= tasks.size()) break;
                if (solver.init(N, tasks[i].reps, center_q, center_p)) {
                    local += tasks[i].weight * solver.count();
                }
            }
            total.fetch_add(local, std::memory_order_relaxed);
        });
    }
    for (auto& w : workers) w.join();
    return total.load();
}

int main(int argc, char** argv) {
    if (argc == 3) {
        int N = std::stoi(argv[1]);
        int k = std::stoi(argv[2]);
        auto t0 = std::chrono::high_resolution_clock::now();
        u64 ans = compute_DC(N, k);
        auto t1 = std::chrono::high_resolution_clock::now();
        double s = std::chrono::duration<double>(t1 - t0).count();
        std::cout << "DC_" << k << "(" << N << ") = " << ans
                  << "  (" << std::fixed << std::setprecision(3) << s << " s)\n" << std::flush;
        return 0;
    }

    // 100% Verification against Chatham-Kosters 2012 Table 3 (ALL entries for k = 0, 4, 5, 8, 9!)
    struct Entry { int N, k; u64 expected; };
    const Entry table3[] = {
        {4,0,2},{4,4,0},{4,8,0},
        {12,0,8},{12,4,4},{12,8,0},
        {13,0,8},{13,4,0},{13,8,0},
        {15,5,32},{15,9,2},
        {16,0,64},{16,4,130},{16,8,58},
        {17,0,128},{17,4,232},{17,8,154},
        {19,5,120},{19,9,258},
        {20,0,480},{20,4,1968},{20,8,2058},
        {21,0,704},{21,4,3148},{21,8,5100},
        {23,5,1328},{23,9,7328},
        {24,0,3328},{24,4,27592},{24,8,69360},
        {25,0,3264},{25,4,41352},{25,8,141478},
        {27,5,33088},{27,9,278712},
        {28,0,32896},{28,4,520848},{28,8,2561266},
        {29,0,43776},{29,4,779184},{29,8,4503792},
        {31,5,624256},{31,9,8133400},
        {32,0,406784},{32,4,9608608},{32,8,78866332},
        {33,0,667904},{33,4,16982560},{33,8,157608036},
        {35,5,8428160},{35,9,194503760},
        {36,0,5845504},{36,4,199182912},
        {37,0,8650752},{37,4,321908928},
        {39,5,119696640},
        {40,0,77184000}
    };

    std::cout << "=== Verifying Doubly Centrosymmetric Solver against ALL 57 Entries of Table 3 ===\n";
    auto t0 = std::chrono::high_resolution_clock::now();
    for (const auto& e : table3) {
        auto ts = std::chrono::high_resolution_clock::now();
        u64 ans = compute_DC(e.N, e.k);
        auto te = std::chrono::high_resolution_clock::now();
        double s = std::chrono::duration<double>(te - ts).count();
        if (ans != e.expected) {
            std::cerr << "MISMATCH at DC_" << e.k << "(" << e.N << "): got " << ans
                      << " expected " << e.expected << "\n";
            return 1;
        }
        if (e.N >= 32) {
            std::cout << "  VERIFIED DC_" << e.k << "(" << e.N << ") = " << ans
                      << "  (" << std::fixed << std::setprecision(3) << s << " s)\n" << std::flush;
        }
    }
    auto t1 = std::chrono::high_resolution_clock::now();
    double s = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "ALL 57 Table 3 entries 100% VERIFIED in "
              << std::fixed << std::setprecision(3) << s << " s!\n";
    return 0;
}
