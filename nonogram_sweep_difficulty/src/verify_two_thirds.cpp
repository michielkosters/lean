#include <iostream>
#include <vector>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <algorithm>

using namespace std;

// Exact DP line settle for length L <= 256
int settle_line(int L, const vector<int>& blocks, int* known) {
    int k = (int)blocks.size();
    static int prefW[260];
    prefW[0] = 0;
    for (int i = 0; i < L; ++i) prefW[i + 1] = prefW[i] + (known[i] == 1);

    if (k == 0) {
        int newly = 0;
        for (int i = 0; i < L; ++i) {
            if (known[i] == 0) { known[i] = 1; newly++; }
        }
        return newly;
    }

    static uint8_t pref[260][132];
    static uint8_t suff[260][132];
    for (int i = 0; i <= L; ++i) {
        memset(pref[i], 0, k + 1);
        memset(suff[i], 0, k + 1);
    }

    pref[0][0] = 1;
    for (int i = 1; i <= L; ++i) {
        for (int j = 0; j <= k; ++j) {
            uint8_t ok = 0;
            if (known[i - 1] != 2 && pref[i - 1][j]) ok = 1;
            if (!ok && j > 0) {
                int len = blocks[j - 1];
                if (i >= len && (prefW[i] - prefW[i - len] == 0)) {
                    if (i == len) {
                        if (j == 1) ok = 1;
                    } else {
                        if (known[i - len - 1] != 2 && pref[i - len - 1][j - 1]) ok = 1;
                    }
                }
            }
            pref[i][j] = ok;
        }
    }

    suff[L][k] = 1;
    for (int i = L - 1; i >= 0; --i) {
        for (int j = k; j >= 0; --j) {
            uint8_t ok = 0;
            if (known[i] != 2 && suff[i + 1][j]) ok = 1;
            if (!ok && j < k) {
                int len = blocks[j];
                if (i + len <= L && (prefW[i + len] - prefW[i] == 0)) {
                    if (i + len == L) {
                        if (j == k - 1) ok = 1;
                    } else {
                        if (known[i + len] != 2 && suff[i + len + 1][j + 1]) ok = 1;
                    }
                }
            }
            suff[i][j] = ok;
        }
    }

    static int canW[260], diffB[262];
    memset(canW, 0, sizeof(int) * L);
    memset(diffB, 0, sizeof(int) * (L + 1));

    for (int p = 0; p < L; ++p) {
        if (known[p] != 2) {
            for (int j = 0; j <= k; ++j) {
                if (pref[p][j] && suff[p + 1][j]) { canW[p] = 1; break; }
            }
        }
    }

    for (int j = 0; j < k; ++j) {
        int len = blocks[j];
        for (int s = 0; s + len <= L; ++s) {
            if (prefW[s + len] - prefW[s] != 0) continue;
            bool left_ok = (s == 0) ? (j == 0) : (known[s - 1] != 2 && pref[s - 1][j]);
            if (!left_ok) continue;
            bool right_ok = (s + len == L) ? (j == k - 1) : (known[s + len] != 2 && suff[s + len + 1][j + 1]);
            if (!right_ok) continue;
            diffB[s]++;
            diffB[s + len]--;
        }
    }

    int curB = 0, newly = 0;
    for (int p = 0; p < L; ++p) {
        curB += diffB[p];
        if (known[p] == 0) {
            if (curB > 0 && !canW[p]) { known[p] = 2; newly++; }
            else if (curB == 0 && canW[p]) { known[p] = 1; newly++; }
        }
    }
    return newly;
}

vector<int> extract_clue(const vector<int>& line) {
    vector<int> b;
    int cur = 0;
    for (int x : line) {
        if (x) cur++;
        else if (cur > 0) { b.push_back(cur); cur = 0; }
    }
    if (cur > 0) b.push_back(cur);
    return b;
}

pair<bool, int> eval_alt(int m, int n, const vector<vector<int>>& g) {
    vector<vector<int>> rc(m), cc(n);
    for (int r = 0; r < m; ++r) rc[r] = extract_clue(g[r]);
    for (int c = 0; c < n; ++c) {
        vector<int> col(m);
        for (int r = 0; r < m; ++r) col[r] = g[r][c];
        cc[c] = extract_clue(col);
    }
    vector<int> known(m * n, 0);
    // Track which rows/cols are dirty so 150x150 runs in milliseconds!
    vector<uint8_t> dirty_r(m, 1), dirty_c(n, 1);
    int buf[260];
    int settled = 0, sweeps = 0, no_change = 0;
    while (true) {
        // H-sweep
        sweeps++;
        int newly = 0;
        for (int r = 0; r < m; ++r) {
            if (!dirty_r[r]) continue;
            dirty_r[r] = 0;
            for (int c = 0; c < n; ++c) buf[c] = known[r * n + c];
            int d = settle_line(n, rc[r], buf);
            if (d > 0) {
                newly += d;
                for (int c = 0; c < n; ++c) {
                    if (known[r * n + c] == 0 && buf[c] != 0) {
                        known[r * n + c] = buf[c];
                        dirty_c[c] = 1;
                    }
                }
            }
        }
        settled += newly;
        if (settled == m * n) return {true, sweeps};
        if (newly == 0) { if (++no_change >= 2) return {false, sweeps - no_change}; }
        else no_change = 0;

        // V-sweep
        sweeps++;
        newly = 0;
        for (int c = 0; c < n; ++c) {
            if (!dirty_c[c]) continue;
            dirty_c[c] = 0;
            for (int r = 0; r < m; ++r) buf[r] = known[r * n + c];
            int d = settle_line(m, cc[c], buf);
            if (d > 0) {
                newly += d;
                for (int r = 0; r < m; ++r) {
                    if (known[r * n + c] == 0 && buf[r] != 0) {
                        known[r * n + c] = buf[r];
                        dirty_r[r] = 1;
                    }
                }
            }
        }
        settled += newly;
        if (settled == m * n) return {true, sweeps};
        if (newly == 0) { if (++no_change >= 2) return {false, sweeps - no_change}; }
        else no_change = 0;
    }
}

pair<bool, int> eval_sim(int m, int n, const vector<vector<int>>& g) {
    vector<vector<int>> rc(m), cc(n);
    for (int r = 0; r < m; ++r) rc[r] = extract_clue(g[r]);
    for (int c = 0; c < n; ++c) {
        vector<int> col(m);
        for (int r = 0; r < m; ++r) col[r] = g[r][c];
        cc[c] = extract_clue(col);
    }
    vector<int> known(m * n, 0), nk(m * n, 0);
    vector<uint8_t> dirty_r(m, 1), dirty_c(n, 1), ndirty_r(m, 0), ndirty_c(n, 0);
    int buf[260];
    int settled = 0, rounds = 0;
    while (true) {
        rounds++;
        nk = known;
        fill(ndirty_r.begin(), ndirty_r.end(), 0);
        fill(ndirty_c.begin(), ndirty_c.end(), 0);
        for (int r = 0; r < m; ++r) {
            if (!dirty_r[r]) continue;
            for (int c = 0; c < n; ++c) buf[c] = known[r * n + c];
            int d = settle_line(n, rc[r], buf);
            if (d > 0) {
                for (int c = 0; c < n; ++c) {
                    if (known[r * n + c] == 0 && buf[c] != 0) {
                        nk[r * n + c] = buf[c];
                        ndirty_c[c] = 1;
                    }
                }
            }
        }
        for (int c = 0; c < n; ++c) {
            if (!dirty_c[c]) continue;
            for (int r = 0; r < m; ++r) buf[r] = known[r * n + c];
            int d = settle_line(m, cc[c], buf);
            if (d > 0) {
                for (int r = 0; r < m; ++r) {
                    if (known[r * n + c] == 0 && buf[r] != 0) {
                        nk[r * n + c] = buf[r];
                        ndirty_r[r] = 1;
                    }
                }
            }
        }
        int newly = 0;
        for (int i = 0; i < m * n; ++i) {
            if (known[i] == 0 && nk[i] != 0) newly++;
        }
        known.swap(nk);
        dirty_r.swap(ndirty_r);
        dirty_c.swap(ndirty_c);
        settled += newly;
        if (settled == m * n) return {true, rounds};
        if (newly == 0) return {false, rounds - 1};
    }
}

vector<vector<int>> build_two_thirds(int r, int k) {
    int m = 3 * r - 1;
    vector<int> r0_rl = {1, 1, 0,  1, 1, 0, 0, 1, 1, 0, 0, 1, 1};
    vector<int> r1_rl = {0, 1, 1,  0, 0, 1, 1, 0, 0, 1, 1, 0, 0};
    for (int j = 0; j < k; ++j) {
        r0_rl.push_back(0); r0_rl.push_back(1);
        r1_rl.push_back(1); r1_rl.push_back(0);
    }
    r0_rl.insert(r0_rl.end(), {0, 1, 1, 0});
    r1_rl.insert(r1_rl.end(), {1, 0, 1, 0});
    int n = (int)r0_rl.size(); // 2*k + 17

    vector<vector<int>> g(m, vector<int>(n, 0));
    for (int row = 0; row < m; ++row) {
        g[row][1] = 1;
        g[row][n - 2] = 1;
    }
    for (int i = 0; i < r; ++i) {
        int top = 3 * i, bot = 3 * i + 1;
        if (i % 2 == 0) {
            g[top] = r0_rl;
            g[bot] = r1_rl;
            if (i < r - 1) g[3 * i + 2][0] = 1;
        } else {
            g[top] = vector<int>(r0_rl.rbegin(), r0_rl.rend());
            g[bot] = vector<int>(r1_rl.rbegin(), r1_rl.rend());
            if (i < r - 1) g[3 * i + 2][n - 1] = 1;
        }
    }
    g[0][n - 1] = 1;
    return g;
}

int main() {
    cout << "r    k    m    n     m*n     d_alt   alt/(mn)   d_sim   sim/(mn)   formula=(4k+14)r+4\n";
    vector<pair<int,int>> tests = {
        {3, 2}, {7, 2}, {10, 7}, {17, 17}, {34, 42}, {50, 67}, {67, 92}
    };
    for (auto [r, k] : tests) {
        auto g = build_two_thirds(r, k);
        int m = (int)g.size(), n = (int)g[0].size();
        auto [ok1, d_alt] = eval_alt(m, n, g);
        auto [ok2, d_sim] = eval_sim(m, n, g);
        int formula = (4 * k + 14) * r + 4;
        cout << setw(3) << r << "  " << setw(3) << k << "  "
             << setw(3) << m << "  " << setw(3) << n << "  "
             << setw(6) << (m * n) << "  "
             << setw(6) << d_alt << (ok1 ? " " : "!") << "  "
             << fixed << setprecision(4) << (double)d_alt / (m * n) << "    "
             << setw(6) << d_sim << (ok2 ? " " : "!") << "  "
             << fixed << setprecision(4) << (double)d_sim / (m * n) << "    "
             << setw(6) << formula << (d_alt == formula ? " (EXACT)" : " (DIFF)") << "\n";
    }
    return 0;
}
