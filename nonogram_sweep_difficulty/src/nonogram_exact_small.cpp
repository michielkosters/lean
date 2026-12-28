#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <map>
#include <iomanip>

using namespace std;

struct LineTable {
    int L;
    int num_clues;
    vector<int> pattern_to_clue; // size 2^L
    // For clue c, known_0 (m0), known_1 (m1) -> pair of (new_m0, new_m1)
    // Only valid when (m0 & m1) == 0
    // Index: (c << (2*L)) | (m0 << L) | m1
    vector<uint32_t> settle_packed; // low L bits = new_m0, next L bits = new_m1

    void init(int len) {
        L = len;
        int N = 1 << L;
        map<vector<int>, int> clue_map;
        pattern_to_clue.resize(N);
        vector<vector<int>> clue_patterns;

        for (int p = 0; p < N; ++p) {
            vector<int> runs;
            int cur = 0;
            for (int i = 0; i < L; ++i) {
                if ((p >> i) & 1) cur++;
                else if (cur > 0) { runs.push_back(cur); cur = 0; }
            }
            if (cur > 0) runs.push_back(cur);
            auto it = clue_map.find(runs);
            int cid;
            if (it == clue_map.end()) {
                cid = clue_map.size();
                clue_map[runs] = cid;
                clue_patterns.push_back({});
            } else {
                cid = it->second;
            }
            pattern_to_clue[p] = cid;
            clue_patterns[cid].push_back(p);
        }
        num_clues = clue_map.size();
        int full = N - 1;
        settle_packed.assign((size_t)num_clues << (2 * L), 0);

        for (int c = 0; c < num_clues; ++c) {
            for (int m0 = 0; m0 < N; ++m0) {
                for (int m1 = 0; m1 < N; ++m1) {
                    if (m0 & m1) continue;
                    int all_ones = full;
                    int all_zeros = full;
                    bool any = false;
                    for (int p : clue_patterns[c]) {
                        if ((p & m1) == m1 && ((~p) & m0) == m0) {
                            any = true;
                            all_ones &= p;
                            all_zeros &= (~p) & full;
                        }
                    }
                    uint32_t val = any ? ((uint32_t)all_zeros | ((uint32_t)all_ones << L)) : 0;
                    settle_packed[((size_t)c << (2 * L)) | (m0 << L) | m1] = val;
                }
            }
        }
    }
};

void print_grid(int m, int n, uint32_t grid) {
    for (int r = 0; r < m; ++r) {
        for (int c = 0; c < n; ++c) {
            int bit = (grid >> (r * n + c)) & 1;
            cout << (bit ? '#' : '.');
        }
        cout << "\n";
    }
}

void run_exact(int n) {
    LineTable lt;
    lt.init(n);
    int full = (1 << n) - 1;
    int twoL = 2 * n;
    uint32_t total = 1u << (n * n);

    int max_alt = -1, max_sim = -1;
    uint32_t best_alt_grid = 0, best_sim_grid = 0;
    uint64_t simple_cnt = 0;

    int r_clue[6], c_clue[6];
    int r0[6], r1[6], c0[6], c1[6];

    for (uint32_t g = 0; g < total; ++g) {
        // Extract row clues and col clues
        for (int r = 0; r < n; ++r) {
            int row = (g >> (r * n)) & full;
            r_clue[r] = lt.pattern_to_clue[row];
        }
        for (int c = 0; c < n; ++c) {
            int col = 0;
            for (int r = 0; r < n; ++r) {
                col |= (((g >> (r * n + c)) & 1) << r);
            }
            c_clue[c] = lt.pattern_to_clue[col];
        }

        // Alternating sweeps (starting with H-sweep)
        for (int i = 0; i < n; ++i) r0[i] = r1[i] = c0[i] = c1[i] = 0;
        int settled = 0;
        int sweeps = 0;
        bool is_simple = false;
        int no_change_streak = 0;

        while (true) {
            // H-sweep
            sweeps++;
            int newly = 0;
            for (int r = 0; r < n; ++r) {
                uint32_t res = lt.settle_packed[((size_t)r_clue[r] << twoL) | (r0[r] << n) | r1[r]];
                int nm0 = res & full;
                int nm1 = (res >> n) & full;
                int d0 = nm0 & ~r0[r];
                int d1 = nm1 & ~r1[r];
                if (d0 | d1) {
                    r0[r] = nm0;
                    r1[r] = nm1;
                    int d = d0 | d1;
                    newly += __builtin_popcount(d);
                    for (int c = 0; c < n; ++c) {
                        if ((d0 >> c) & 1) c0[c] |= (1 << r);
                        if ((d1 >> c) & 1) c1[c] |= (1 << r);
                    }
                }
            }
            settled += newly;
            if (settled == n * n) { is_simple = true; break; }
            if (newly == 0) {
                no_change_streak++;
                if (no_change_streak >= 2) break;
            } else {
                no_change_streak = 0;
            }

            // V-sweep
            sweeps++;
            newly = 0;
            for (int c = 0; c < n; ++c) {
                uint32_t res = lt.settle_packed[((size_t)c_clue[c] << twoL) | (c0[c] << n) | c1[c]];
                int nm0 = res & full;
                int nm1 = (res >> n) & full;
                int d0 = nm0 & ~c0[c];
                int d1 = nm1 & ~c1[c];
                if (d0 | d1) {
                    c0[c] = nm0;
                    c1[c] = nm1;
                    int d = d0 | d1;
                    newly += __builtin_popcount(d);
                    for (int r = 0; r < n; ++r) {
                        if ((d0 >> r) & 1) r0[r] |= (1 << c);
                        if ((d1 >> r) & 1) r1[r] |= (1 << c);
                    }
                }
            }
            settled += newly;
            if (settled == n * n) { is_simple = true; break; }
            if (newly == 0) {
                no_change_streak++;
                if (no_change_streak >= 2) break;
            } else {
                no_change_streak = 0;
            }
        }

        if (is_simple) {
            simple_cnt++;
            if (sweeps > max_alt) {
                max_alt = sweeps;
                best_alt_grid = g;
            }
            // Also compute simultaneous sweeps
            for (int i = 0; i < n; ++i) r0[i] = r1[i] = c0[i] = c1[i] = 0;
            int s_settled = 0;
            int rounds = 0;
            int nr0[6], nr1[6], nc0[6], nc1[6];
            while (s_settled < n * n) {
                rounds++;
                for (int i = 0; i < n; ++i) { nr0[i] = r0[i]; nr1[i] = r1[i]; nc0[i] = c0[i]; nc1[i] = c1[i]; }
                for (int r = 0; r < n; ++r) {
                    uint32_t res = lt.settle_packed[((size_t)r_clue[r] << twoL) | (r0[r] << n) | r1[r]];
                    int nm0 = res & full;
                    int nm1 = (res >> n) & full;
                    nr0[r] |= nm0;
                    nr1[r] |= nm1;
                }
                for (int c = 0; c < n; ++c) {
                    uint32_t res = lt.settle_packed[((size_t)c_clue[c] << twoL) | (c0[c] << n) | c1[c]];
                    int nm0 = res & full;
                    int nm1 = (res >> n) & full;
                    for (int r = 0; r < n; ++r) {
                        if ((nm0 >> r) & 1) nr0[r] |= (1 << c);
                        if ((nm1 >> r) & 1) nr1[r] |= (1 << c);
                    }
                }
                int ns = 0;
                for (int r = 0; r < n; ++r) {
                    r0[r] = nr0[r]; r1[r] = nr1[r];
                    ns += __builtin_popcount(r0[r] | r1[r]);
                    for (int c = 0; c < n; ++c) {
                        if ((r0[r] >> c) & 1) c0[c] |= (1 << r);
                        if ((r1[r] >> c) & 1) c1[c] |= (1 << r);
                    }
                }
                s_settled = ns;
            }
            if (rounds > max_sim) {
                max_sim = rounds;
                best_sim_grid = g;
            }
        }
    }

    cout << "=== " << n << "x" << n << " EXACT ===\n";
    cout << "Simple grids: " << simple_cnt << " / " << total << " (" << fixed << setprecision(2) << 100.0 * simple_cnt / total << "%)\n";
    cout << "Max alternating sweeps (H-first): " << max_alt << " (ratio d/n^2 = " << setprecision(4) << (double)max_alt / (n*n) << ")\n";
    print_grid(n, n, best_alt_grid);
    cout << "Max simultaneous sweeps: " << max_sim << " (ratio d/n^2 = " << setprecision(4) << (double)max_sim / (n*n) << ")\n";
    print_grid(n, n, best_sim_grid);
    cout << endl;
}

int main() {
    run_exact(3);
    run_exact(4);
    run_exact(5);
    return 0;
}
