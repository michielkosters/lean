#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <random>
#include <cmath>
#include <iomanip>
#include <cstring>
#include <thread>
#include <mutex>

using namespace std;

int settle_line(int L, const vector<int>& blocks, int* known) {
    int k = (int)blocks.size();
    int prefW[130];
    prefW[0] = 0;
    for (int i = 0; i < L; ++i) prefW[i + 1] = prefW[i] + (known[i] == 1);
    if (k == 0) {
        int newly = 0;
        for (int i = 0; i < L; ++i) if (known[i] == 0) { known[i] = 1; newly++; }
        return newly;
    }
    uint8_t pref[68][36], suff[68][36];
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
                    if (i == len) { if (j == 1) ok = 1; }
                    else if (known[i - len - 1] != 2 && pref[i - len - 1][j - 1]) ok = 1;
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
                    if (i + len == L) { if (j == k - 1) ok = 1; }
                    else if (known[i + len] != 2 && suff[i + len + 1][j + 1]) ok = 1;
                }
            }
            suff[i][j] = ok;
        }
    }
    int canW[68], diffB[70];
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
            diffB[s]++; diffB[s + len]--;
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
    vector<int> b; int cur = 0;
    for (int x : line) {
        if (x) cur++;
        else if (cur > 0) { b.push_back(cur); cur = 0; }
    }
    if (cur > 0) b.push_back(cur);
    return b;
}

struct EvalResult { bool simple; int settled; int sweeps; };

EvalResult evaluate_alt_fast(int m, int n, const vector<int>& grid) {
    vector<vector<int>> rclues(m), cclues(n);
    vector<int> line(max(m, n));
    for (int r = 0; r < m; ++r) {
        line.resize(n);
        for (int c = 0; c < n; ++c) line[c] = grid[r * n + c];
        rclues[r] = extract_clue(line);
    }
    for (int c = 0; c < n; ++c) {
        line.resize(m);
        for (int r = 0; r < m; ++r) line[r] = grid[r * n + c];
        cclues[c] = extract_clue(line);
    }
    int known[256];
    memset(known, 0, sizeof(int) * m * n);
    uint8_t dirty_r[32], dirty_c[32];
    memset(dirty_r, 1, m);
    memset(dirty_c, 1, n);
    int buf[32];
    int total_settled = 0, sweeps = 0, no_change = 0;

    while (true) {
        sweeps++;
        int newly = 0;
        for (int r = 0; r < m; ++r) {
            if (!dirty_r[r]) continue;
            dirty_r[r] = 0;
            for (int c = 0; c < n; ++c) buf[c] = known[r * n + c];
            int d = settle_line(n, rclues[r], buf);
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
        total_settled += newly;
        if (total_settled == m * n) return {true, total_settled, sweeps};
        if (newly == 0) { if (++no_change >= 2) return {false, total_settled, sweeps - no_change}; }
        else no_change = 0;

        sweeps++;
        newly = 0;
        for (int c = 0; c < n; ++c) {
            if (!dirty_c[c]) continue;
            dirty_c[c] = 0;
            for (int r = 0; r < m; ++r) buf[r] = known[r * n + c];
            int d = settle_line(m, cclues[c], buf);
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
        total_settled += newly;
        if (total_settled == m * n) return {true, total_settled, sweeps};
        if (newly == 0) { if (++no_change >= 2) return {false, total_settled, sweeps - no_change}; }
        else no_change = 0;
    }
}

void run_sa(int m, int n, int restarts, int steps_per_restart, int num_threads = 8) {
    int N = m * n;
    int global_best_sweeps = -1;
    vector<int> global_best_grid(N, 0);
    mutex mtx;

    auto worker = [&](int tid) {
        mt19937 rng(314159 + m * 1009 + n * 37 + tid * 7919);
        int local_best_sweeps = -1;
        vector<int> local_best_grid(N, 0);

        auto score_of = [&](const EvalResult& res) -> double {
            if (res.simple) return 100000.0 + res.sweeps * 20.0;
            return res.settled * 50.0 + res.sweeps * 10.0;
        };

        int my_restarts = (restarts + num_threads - 1) / num_threads;
        for (int rep = 0; rep < my_restarts; ++rep) {
            vector<int> g(N);
            for (int i = 0; i < N; ++i) g[i] = rng() & 1;
            EvalResult cur_res = evaluate_alt_fast(m, n, g);
            double cur_sc = score_of(cur_res);
            if (cur_res.simple && cur_res.sweeps > local_best_sweeps) {
                local_best_sweeps = cur_res.sweeps;
                local_best_grid = g;
            }
            double T0 = 60.0, T1 = 0.4;
            for (int step = 0; step < steps_per_restart; ++step) {
                double T = T0 * pow(T1 / T0, (double)step / steps_per_restart);
                int mode = rng() % 10;
                int idx1 = rng() % N, idx2 = -1;
                g[idx1] ^= 1;
                if (mode < 2) {
                    idx2 = rng() % N;
                    if (idx2 == idx1) idx2 = (idx1 + 1) % N;
                    g[idx2] ^= 1;
                }
                EvalResult nr = evaluate_alt_fast(m, n, g);
                double nsc = score_of(nr);
                if (nr.simple && nr.sweeps > local_best_sweeps) {
                    local_best_sweeps = nr.sweeps;
                    local_best_grid = g;
                }
                double diff = nsc - cur_sc;
                if (diff >= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(diff / T)) {
                    cur_res = nr; cur_sc = nsc;
                } else {
                    g[idx1] ^= 1;
                    if (idx2 >= 0) g[idx2] ^= 1;
                }
            }
        }
        lock_guard<mutex> lk(mtx);
        if (local_best_sweeps > global_best_sweeps) {
            global_best_sweeps = local_best_sweeps;
            global_best_grid = local_best_grid;
        }
    };

    vector<thread> threads;
    for (int t = 0; t < num_threads; ++t) threads.emplace_back(worker, t);
    for (auto& th : threads) th.join();

    cout << "=== " << m << "x" << n << " FAST SA === Best: " << global_best_sweeps
         << " / " << N << " (ratio = " << fixed << setprecision(4) << (double)global_best_sweeps / N << ")\n";
    for (int r = 0; r < m; ++r) {
        for (int c = 0; c < n; ++c) cout << (global_best_grid[r * n + c] ? '#' : '.');
        cout << "\n";
    }
    cout << endl;
}

int main() {
    run_sa(7, 7, 64, 50000, 8);
    run_sa(8, 8, 64, 60000, 8);
    run_sa(9, 9, 48, 70000, 8);
    run_sa(10, 10, 48, 80000, 8);
    return 0;
}
