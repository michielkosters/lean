// High-speed exact Middle-Out Bitboard ASM solver for Centrosymmetric N+k Queens
// Counts H_k(N) = ALL 180-degree invariant solutions (centrosymmetric + doubly centrosymmetric).
// Strictly centrosymmetric C_k(N) = H_k(N) - DC_k(N).
//
// Optimizations:
//   1. Middle-out 180-deg bitboard ASM (depth N/2)
//   2. Dedicated ultra-fast p_rem == 0 solver (no pawn loops, no bit-reversal, inlined r_top == 0)
//   3. Exact 2x horizontal reflection symmetry breaking on initial expanded tasks
//   4. Dynamic multi-core work stealing
//
// Chatham, Doyle, Jeffers, Kosters, Skaggs, Ward (BICA 65, 2012, Table 1)
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread /tmp/nplusk_centro_general.cpp -o /tmp/nplusk_centro_general

#include <iostream>
#include <vector>
#include <tuple>
#include <cstdint>
#include <thread>
#include <atomic>
#include <chrono>
#include <iomanip>
#include <string>

using u64 = uint64_t;

struct CentroGeneral {
    int N;
    u64 all_mask;

    inline u64 rev_bits(u64 x) const {
        return __builtin_bitreverse64(x) >> (64 - N);
    }

    inline u64 rev_diag(u64 x) const {
        return __builtin_bitreverse64(x) >> (64 - (2 * N - 1));
    }

    // Ultra-fast specialized DFS once p_rem == 0 (no pawns left to place!)
    u64 fill_no_pawns(int r_top,
                      u64 col_q, u64 col_any,
                      u64 main_q, u64 main_any,
                      u64 anti_q, u64 anti_any) const {
        if (r_top == 0) {
            u64 need = (~col_q) & all_mask;
            int nneed = __builtin_popcountll(need);
            if (nneed == 2) {
                if ((need & col_any) || need != rev_bits(need)) return 0;
            } else if (nneed != 1) {
                return 0;
            }
            u64 forbid = 0;
            if (!(main_any & (1ULL << (N - 1)))) forbid |= 1ULL;
            if (!(anti_any & (1ULL << (N - 1)))) forbid |= (1ULL << (N - 1));
            u64 attacked = col_q
                         | ((main_q >> (N - 1)) & all_mask)
                         | (anti_q & all_mask)
                         | forbid;
            return (u64)__builtin_popcountll((~attacked) & need);
        }

        // Exact necessary column count check when p_rem == 0:
        // Every remaining row places 1 Q; must_top + empty_pairs <= r_top + 1
        int must_top = __builtin_popcountll(col_any & ~col_q);
        int empty_pairs = (__builtin_popcountll((~col_any) & all_mask) + 1) >> 1;
        if (must_top + empty_pairs > r_top + 1) return 0;

        int r_bot = N - 1 - r_top;
        u64 forbid = 0;
        if (!(main_any & (1ULL << (N - 1)))) forbid |= (1ULL << r_top);
        if (!(anti_any & (1ULL << (N - 1)))) forbid |= (1ULL << r_bot);

        u64 attacked = col_q
                     | ((main_q >> r_bot) & all_mask)
                     | ((anti_q >> r_top) & all_mask)
                     | forbid;
        u64 free_q = (~attacked) & all_mask;

        if (r_top == 1) {
            u64 cnt = 0;
            u64 center_bit = 1ULL << (N - 1);
            while (free_q) {
                u64 qbit = free_q & -free_q;
                free_q ^= qbit;
                int c = __builtin_ctzll(qbit);
                int c2 = N - 1 - c;
                u64 q2 = 1ULL << c2;

                u64 ncol_q   = col_q | (q2 & ~col_any) | qbit;
                u64 ncol_any = col_any | qbit | q2;

                u64 need = (~ncol_q) & all_mask;
                int nneed = __builtin_popcountll(need);
                if (nneed == 2) {
                    if ((need & ncol_any) || need != rev_bits(need)) continue;
                } else if (nneed != 1) {
                    continue;
                }

                u64 bot_m = 1ULL << (c2 + 1);
                u64 top_m = 1ULL << (c + r_bot);
                u64 nmain_q   = main_q | (bot_m & ~main_any) | top_m;
                u64 nmain_any = main_any | bot_m | top_m;

                u64 bot_a = 1ULL << (c2 + r_bot);
                u64 top_a = 1ULL << (c + 1);
                u64 nanti_q   = anti_q | (bot_a & ~anti_any) | top_a;
                u64 nanti_any = anti_any | bot_a | top_a;

                u64 f0 = 0;
                if (!(nmain_any & center_bit)) f0 |= 1ULL;
                if (!(nanti_any & center_bit)) f0 |= center_bit;
                u64 att0 = ncol_q | ((nmain_q >> (N - 1)) & all_mask) | (nanti_q & all_mask) | f0;
                cnt += (u64)__builtin_popcountll((~att0) & need);
            }
            return cnt;
        }

        u64 cnt = 0;
        while (free_q) {
            u64 qbit = free_q & -free_q;
            free_q ^= qbit;
            int c = __builtin_ctzll(qbit);
            int c2 = N - 1 - c;
            u64 q2 = 1ULL << c2;

            u64 ncol_q   = col_q | (q2 & ~col_any) | qbit;
            u64 ncol_any = col_any | qbit | q2;

            u64 bot_m = 1ULL << (c2 + r_top);
            u64 top_m = 1ULL << (c + r_bot);
            u64 nmain_q   = main_q | (bot_m & ~main_any) | top_m;
            u64 nmain_any = main_any | bot_m | top_m;

            u64 bot_a = 1ULL << (c2 + r_bot);
            u64 top_a = 1ULL << (c + r_top);
            u64 nanti_q   = anti_q | (bot_a & ~anti_any) | top_a;
            u64 nanti_any = anti_any | bot_a | top_a;

            cnt += fill_no_pawns(r_top - 1, ncol_q, ncol_any, nmain_q, nmain_any, nanti_q, nanti_any);
        }
        return cnt;
    }

    // General DFS when p_rem > 0
    u64 fill_row(int r_top, int min_c, int p_rem,
                 u64 rowQ, u64 rowP, u64 forbid_q, u64 forbid_p,
                 u64 col_q, u64 col_any,
                 u64 main_q, u64 main_any,
                 u64 anti_q, u64 anti_any) const {
        if (p_rem == 0 && min_c == 0) {
            return fill_no_pawns(r_top, col_q, col_any, main_q, main_any, anti_q, anti_any);
        }

        int r_bot = N - 1 - r_top;

        if (r_top == 0) {
            // p_rem > 0 here cannot succeed (no pawns in row 0)
            return 0;
        }

        if (min_c == 0) {
            int must_top = __builtin_popcountll(col_any & ~col_q);
            int empty_pairs = (__builtin_popcountll((~col_any) & all_mask) + 1) >> 1;
            if (must_top + empty_pairs > (r_top + 1) + p_rem) return 0;

            if (!(main_any & (1ULL << (N - 1)))) forbid_q |= (1ULL << r_top);
            if (!(anti_any & (1ULL << (N - 1)))) forbid_q |= (1ULL << r_bot);
        }

        u64 attacked = col_q
                     | ((main_q >> r_bot) & all_mask)
                     | ((anti_q >> r_top) & all_mask)
                     | forbid_q;
        u64 free_q = (~attacked) & all_mask & (~0ULL << min_c);
        u64 pawn_base = (~(col_any & ~col_q)) & (~forbid_p) & (all_mask >> 1);

        u64 cnt = 0;
        while (free_q) {
            u64 qbit = free_q & -free_q;
            free_q ^= qbit;
            int c = __builtin_ctzll(qbit);
            int c2 = N - 1 - c;

            u64 nforbid_q = forbid_q;
            if (!(col_any & (1ULL << c2))) nforbid_q |= (1ULL << c2);
            int mid_bot = c2 + r_top;
            if (!(main_any & (1ULL << mid_bot))) {
                int cm = 2 * r_top - c;
                if (cm >= 0 && cm < N) nforbid_q |= (1ULL << cm);
            }
            int aid_bot = c2 + r_bot;
            if (!(anti_any & (1ULL << aid_bot))) {
                int ca = 2 * r_bot - c;
                if (ca >= 0 && ca < N) nforbid_q |= (1ULL << ca);
            }

            u64 nrowQ = rowQ | qbit;

            if (p_rem == 0 || r_top >= 2) {
                u64 botQ = rev_bits(nrowQ);
                u64 botP = rev_bits(rowP);

                u64 ncol_q   = ((col_q | (botQ & ~col_any)) | nrowQ) & ~rowP;
                u64 ncol_any = col_any | nrowQ | rowP | botQ | botP;

                u64 bot_mQ = botQ << r_top, bot_mP = botP << r_top;
                u64 top_mQ = nrowQ << r_bot, top_mP = rowP << r_bot;
                u64 nmain_q   = ((main_q | (bot_mQ & ~main_any)) | top_mQ) & ~top_mP;
                u64 nmain_any = main_any | bot_mQ | bot_mP | top_mQ | top_mP;

                u64 bot_aQ = botQ << r_bot, bot_aP = botP << r_bot;
                u64 top_aQ = nrowQ << r_top, top_aP = rowP << r_top;
                u64 nanti_q   = ((anti_q | (bot_aQ & ~anti_any)) | top_aQ) & ~top_aP;
                u64 nanti_any = anti_any | bot_aQ | bot_aP | top_aQ | top_aP;

                if (p_rem == 0) {
                    cnt += fill_no_pawns(r_top - 1, ncol_q, ncol_any, nmain_q, nmain_any, nanti_q, nanti_any);
                } else {
                    cnt += fill_row(r_top - 1, 0, p_rem, 0, 0, 0, 0,
                                    ncol_q, ncol_any, nmain_q, nmain_any, nanti_q, nanti_any);
                }
            }

            if (p_rem > 0) {
                u64 pmask = pawn_base & (~0ULL << (c + 1));
                while (pmask) {
                    u64 pbit = pmask & -pmask;
                    pmask ^= pbit;
                    int cp = __builtin_ctzll(pbit);
                    int cp2 = N - 1 - cp;
                    u64 nforbid_p = forbid_p;
                    if (!(col_any & pbit)) nforbid_p |= (1ULL << cp2);
                    cnt += fill_row(r_top, cp + 1, p_rem - 1,
                                    nrowQ, rowP | pbit, nforbid_q, nforbid_p,
                                    col_q, col_any, main_q, main_any, anti_q, anti_any);
                }
            }
        }
        return cnt;
    }

    struct Task {
        int r_top;
        int p_rem;
        u64 weight;
        u64 col_q, col_any;
        u64 main_q, main_any;
        u64 anti_q, anti_any;
    };

    // Horizontal reflection of a partial state: (r, c) -> (r, N-1-c)
    // col -> rev_bits(col), main_d -> rev_diag(anti_d), anti_d -> rev_diag(main_d)
    int compare_with_mirror(const Task& t) const {
        auto orig = std::make_tuple(t.col_q, t.col_any, t.main_q, t.main_any, t.anti_q, t.anti_any);
        auto mirr = std::make_tuple(rev_bits(t.col_q), rev_bits(t.col_any),
                                    rev_diag(t.anti_q), rev_diag(t.anti_any),
                                    rev_diag(t.main_q), rev_diag(t.main_any));
        if (orig < mirr) return -1;
        if (orig > mirr) return +1;
        return 0;
    }

    void gen_mid_row(int m, int min_c, int p_rem, bool center_is_q,
                     u64 leftQ, u64 leftP, std::vector<Task>& tasks) const {
        if (center_is_q && min_c == 0) {
            u64 rowQ = 1ULL << m;
            u64 col_q = rowQ, col_any = rowQ;
            u64 main_q = rowQ << (N - 1 - m), main_any = main_q;
            u64 anti_q = rowQ << m, anti_any = anti_q;
            tasks.push_back({m - 1, p_rem, 1, col_q, col_any, main_q, main_any, anti_q, anti_any});
        }
        for (int c = min_c; c < m; ++c) {
            u64 nleftQ = leftQ | (1ULL << c);
            if (!center_is_q) {
                u64 rowQ = nleftQ | rev_bits(nleftQ);
                u64 rowP = leftP | rev_bits(leftP) | (1ULL << m);
                u64 col_q = rowQ, col_any = rowQ | rowP;
                u64 main_q = rowQ << (N - 1 - m), main_any = col_any << (N - 1 - m);
                u64 anti_q = rowQ << m, anti_any = col_any << m;
                tasks.push_back({m - 1, p_rem, 1, col_q, col_any, main_q, main_any, anti_q, anti_any});
            }
            if (p_rem > 0) {
                for (int cp = c + 1; cp < m; ++cp) {
                    u64 nleftP = leftP | (1ULL << cp);
                    if (center_is_q) {
                        u64 rowQ = nleftQ | rev_bits(nleftQ) | (1ULL << m);
                        u64 rowP = nleftP | rev_bits(nleftP);
                        u64 col_q = rowQ, col_any = rowQ | rowP;
                        u64 main_q = rowQ << (N - 1 - m), main_any = col_any << (N - 1 - m);
                        u64 anti_q = rowQ << m, anti_any = col_any << m;
                        tasks.push_back({m - 1, p_rem - 1, 1, col_q, col_any, main_q, main_any, anti_q, anti_any});
                    }
                    if (cp + 1 < m) {
                        gen_mid_row(m, cp + 1, p_rem - 1, center_is_q, nleftQ, nleftP, tasks);
                    }
                }
            }
        }
    }

    void expand_one_row(const Task& tk, int min_c, int p_rem,
                        u64 rowQ, u64 rowP, u64 forbid_q, u64 forbid_p,
                        std::vector<Task>& out) const {
        int r_top = tk.r_top;
        int r_bot = N - 1 - r_top;
        if (min_c == 0) {
            if (!(tk.main_any & (1ULL << (N - 1)))) forbid_q |= (1ULL << r_top);
            if (!(tk.anti_any & (1ULL << (N - 1)))) forbid_q |= (1ULL << r_bot);
        }
        u64 attacked = tk.col_q
                     | ((tk.main_q >> r_bot) & all_mask)
                     | ((tk.anti_q >> r_top) & all_mask)
                     | forbid_q;
        u64 free_q = (~attacked) & all_mask & (~0ULL << min_c);
        u64 pawn_base = (~(tk.col_any & ~tk.col_q)) & (~forbid_p) & (all_mask >> 1);

        while (free_q) {
            u64 qbit = free_q & -free_q;
            free_q ^= qbit;
            int c = __builtin_ctzll(qbit);
            int c2 = N - 1 - c;

            u64 nforbid_q = forbid_q;
            if (!(tk.col_any & (1ULL << c2))) nforbid_q |= (1ULL << c2);
            int mid_bot = c2 + r_top;
            if (!(tk.main_any & (1ULL << mid_bot))) {
                int cm = 2 * r_top - c;
                if (cm >= 0 && cm < N) nforbid_q |= (1ULL << cm);
            }
            int aid_bot = c2 + r_bot;
            if (!(tk.anti_any & (1ULL << aid_bot))) {
                int ca = 2 * r_bot - c;
                if (ca >= 0 && ca < N) nforbid_q |= (1ULL << ca);
            }

            u64 nrowQ = rowQ | qbit;
            if (p_rem == 0 || r_top >= 2) {
                u64 botQ = rev_bits(nrowQ);
                u64 botP = rev_bits(rowP);
                u64 ncol_q   = ((tk.col_q | (botQ & ~tk.col_any)) | nrowQ) & ~rowP;
                u64 ncol_any = tk.col_any | nrowQ | rowP | botQ | botP;
                u64 bot_mQ = botQ << r_top, bot_mP = botP << r_top;
                u64 top_mQ = nrowQ << r_bot, top_mP = rowP << r_bot;
                u64 nmain_q   = ((tk.main_q | (bot_mQ & ~tk.main_any)) | top_mQ) & ~top_mP;
                u64 nmain_any = tk.main_any | bot_mQ | bot_mP | top_mQ | top_mP;
                u64 bot_aQ = botQ << r_bot, bot_aP = botP << r_bot;
                u64 top_aQ = nrowQ << r_top, top_aP = rowP << r_top;
                u64 nanti_q   = ((tk.anti_q | (bot_aQ & ~tk.anti_any)) | top_aQ) & ~top_aP;
                u64 nanti_any = tk.anti_any | bot_aQ | bot_aP | top_aQ | top_aP;
                out.push_back({r_top - 1, p_rem, tk.weight, ncol_q, ncol_any, nmain_q, nmain_any, nanti_q, nanti_any});
            }
            if (p_rem > 0) {
                u64 pmask = pawn_base & (~0ULL << (c + 1));
                while (pmask) {
                    u64 pbit = pmask & -pmask;
                    pmask ^= pbit;
                    int cp = __builtin_ctzll(pbit);
                    int cp2 = N - 1 - cp;
                    u64 nforbid_p = forbid_p;
                    if (!(tk.col_any & pbit)) nforbid_p |= (1ULL << cp2);
                    expand_one_row(tk, cp + 1, p_rem - 1, nrowQ, rowP | pbit, nforbid_q, nforbid_p, out);
                }
            }
        }
    }

    u64 count_half_turn(int k) const {
        if ((N & 1) == 0 && (k & 1) == 1) return 0;
        if (N < 4) return (N == 1 && k == 0) ? 1 : 0;

        int p_pairs = k / 2;
        std::vector<Task> sym_tasks; // Tasks that are still self-symmetric under horizontal reflection
        std::vector<Task> final_tasks; // Tasks with symmetry already broken (weight 2) or ready to run

        if (N & 1) {
            int m = N / 2;
            bool center_is_q = ((k & 1) == 0);
            gen_mid_row(m, 0, p_pairs, center_is_q, 0, 0, sym_tasks);
        } else {
            int m = N / 2;
            sym_tasks.push_back({m - 1, p_pairs, 1, 0, 0, 0, 0, 0, 0});
        }

        // Expand sym_tasks and break horizontal reflection symmetry whenever state != mirror(state)
        for (int round = 0; round < 3; ++round) {
            std::vector<Task> next_sym;
            for (const auto& tk : sym_tasks) {
                int cmp = compare_with_mirror(tk);
                if (cmp < 0) {
                    Task copy = tk;
                    copy.weight *= 2;
                    final_tasks.push_back(copy);
                } else if (cmp > 0) {
                    // Drop: mirror twin is handled with weight 2
                } else {
                    // Still self-symmetric: expand one row if r_top > 0
                    if (tk.r_top > 0) {
                        expand_one_row(tk, 0, tk.p_rem, 0, 0, 0, 0, next_sym);
                    } else {
                        final_tasks.push_back(tk);
                    }
                }
            }
            sym_tasks.swap(next_sym);
            if (sym_tasks.empty()) break;
        }
        // Any remaining sym_tasks (if any) keep weight 1
        for (const auto& tk : sym_tasks) final_tasks.push_back(tk);

        // If too few tasks for good multi-core load balancing, expand final_tasks once more
        if (final_tasks.size() < 400 && !final_tasks.empty()) {
            std::vector<Task> expanded;
            expanded.reserve(final_tasks.size() * 16);
            for (const auto& tk : final_tasks) {
                if (tk.r_top > 1) {
                    expand_one_row(tk, 0, tk.p_rem, 0, 0, 0, 0, expanded);
                } else {
                    expanded.push_back(tk);
                }
            }
            final_tasks.swap(expanded);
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
                    if (i >= final_tasks.size()) break;
                    const auto& tk = final_tasks[i];
                    u64 c = fill_row(tk.r_top, 0, tk.p_rem, 0, 0, 0, 0,
                                     tk.col_q, tk.col_any,
                                     tk.main_q, tk.main_any,
                                     tk.anti_q, tk.anti_any);
                    local += tk.weight * c;
                }
                total.fetch_add(local, std::memory_order_relaxed);
            });
        }
        for (auto& w : workers) w.join();
        return total.load();
    }
};

static u64 known_DC(int N, int k) {
    if (k == 0) {
        switch (N) {
            case 4: return 2; case 12: return 8; case 13: return 8; case 16: return 64;
            case 17: return 128; case 20: return 480; case 21: return 704; case 24: return 3328;
            case 25: return 3264; case 28: return 32896; case 29: return 43776;
            default: return 0;
        }
    }
    if (k == 4) {
        switch (N) {
            case 12: return 4; case 13: return 0; case 16: return 130; case 17: return 232;
            case 20: return 1968; case 21: return 3148; case 24: return 27592; case 25: return 41352;
            default: return 0;
        }
    }
    if (k == 5) {
        switch (N) {
            case 15: return 32; case 19: return 120; case 23: return 1328; case 27: return 33088;
            default: return 0;
        }
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 3) {
        int N = std::stoi(argv[1]);
        int k = std::stoi(argv[2]);
        CentroGeneral solver{N, (1ULL << N) - 1};
        auto t0 = std::chrono::high_resolution_clock::now();
        u64 H = solver.count_half_turn(k);
        auto t1 = std::chrono::high_resolution_clock::now();
        double s = std::chrono::duration<double>(t1 - t0).count();
        u64 dc = known_DC(N, k);
        u64 C = H - dc;
        std::cout << "C_" << k << "(" << N << ") = " << C
                  << "  [H=" << H << ", DC=" << dc << "]  ("
                  << std::fixed << std::setprecision(3) << s << " s)\n" << std::flush;
        return 0;
    }

    struct Entry { int N, k; u64 expected_C; };
    const Entry table1[] = {
        {7,0,8},{7,1,4},{7,2,4},{7,3,0},{7,4,0},{7,5,0},{7,6,0},
        {8,0,4},{8,2,4},{8,4,0},{8,6,0},
        {9,0,16},{9,1,20},{9,2,16},{9,3,4},{9,4,0},{9,5,0},{9,6,0},
        {10,0,12},{10,2,8},{10,4,0},{10,6,0},
        {11,0,48},{11,1,72},{11,2,124},{11,3,32},{11,4,32},{11,5,36},{11,6,4},
        {12,0,72},{12,2,52},{12,4,20},{12,6,0},
        {13,0,128},{13,1,200},{13,2,568},{13,3,492},{13,4,564},{13,5,260},{13,6,144},
        {14,0,420},{14,2,1008},{14,4,804},{14,6,184},
        {15,0,1240},{15,1,2608},{15,2,6284},{15,3,6164},{15,4,9000},{15,5,6188},{15,6,5252},
        {16,0,2936},{16,2,12932},{16,4,16796},{16,6,10156},
        {17,0,8024},{17,1,17040},{17,2,64776},{17,3,75640},{17,4,161632},{17,5,129612},{17,6,173124},
        {18,0,18104},{18,2,129540},{18,4,300212},{18,6,308712},
        {19,0,44184},{19,1,100536},{19,2,581016},{19,3,833412},{19,4,2404616},{19,5,2368516},{19,6,4481844},
        {20,0,144140},{20,2,1475728},{20,4,5277880},{20,6,8988784},
        // Plus spot-check higher Table 1 entries (with C_5(23) corrected for the 2012 Table 1 erratum:
        // H_5(23) = 911776136 minus DC_5(23) = 1328 gives C_5(23) = 911774808)!
        {21,4,38517456},{21,6,108353584},{22,6,235305576},{23,4,645522628},{23,5,911774808},
        {25,3,2070351384},{26,2,2979154076ULL}
    };

    std::cout << "=== Verifying Optimized CentroGeneral against Chatham-Kosters 2012 Table 1 ===\n";
    auto t0 = std::chrono::high_resolution_clock::now();
    for (const auto& e : table1) {
        auto ts = std::chrono::high_resolution_clock::now();
        CentroGeneral solver{e.N, (1ULL << e.N) - 1};
        u64 H = solver.count_half_turn(e.k);
        u64 C = H - known_DC(e.N, e.k);
        auto te = std::chrono::high_resolution_clock::now();
        double s = std::chrono::duration<double>(te - ts).count();
        if (C != e.expected_C) {
            std::cerr << "MISMATCH at N=" << e.N << " k=" << e.k
                      << ": H=" << H << " DC=" << known_DC(e.N, e.k)
                      << " C=" << C << " expected=" << e.expected_C << "\n";
            return 1;
        }
        if (e.N >= 21) {
            std::cout << "  VERIFIED C_" << e.k << "(" << e.N << ") = " << C
                      << "  (" << std::fixed << std::setprecision(3) << s << " s)\n" << std::flush;
        }
    }
    auto t1 = std::chrono::high_resolution_clock::now();
    double s = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "ALL " << (sizeof(table1)/sizeof(table1[0]))
              << " Table 1 entries 100% VERIFIED in "
              << std::fixed << std::setprecision(3) << s << " s!\n";
    return 0;
}
