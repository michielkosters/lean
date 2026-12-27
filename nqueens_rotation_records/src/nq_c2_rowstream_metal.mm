#import <Metal/Metal.h>
#import <Foundation/Foundation.h>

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

struct FC4Task {
    uint32_t rowOff;
    uint32_t baseMask;
    uint32_t a0, a1, a2, a3;
    uint8_t r0, r1, r2, r3;
    uint8_t sh0, sh1, sh2, sh3;
};

struct FC6Task {
    uint32_t rowOff;
    uint32_t baseMask;
    uint32_t a0, a1, a2, a3, a4, a5;
    uint8_t r0, r1, r2, r3, r4, r5;
    uint8_t sh0, sh1, sh2, sh3, sh4, sh5;
};

struct FC8Task {
    uint32_t rowOff;
    uint32_t baseMask;
    uint32_t a0, a1, a2, a3, a4, a5, a6, a7;
    uint8_t r0, r1, r2, r3, r4, r5, r6, r7;
    uint8_t sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7;
};

struct DeepTask {
    uint32_t rowOff;
    uint32_t baseMask;
    uint32_t rem;
    uint32_t pad;
    uint32_t av[20];
    uint8_t r[20];
    uint8_t sh[20];
};

struct OddParams {
    uint32_t numTasks;
    uint32_t c0Full;
    uint32_t m0;
    uint32_t pad;
};

static const char* kMetalSource = R"METAL(
#include <metal_stdlib>
using namespace metal;

struct FC4Task {
    uint rowOff;
    uint baseMask;
    uint a0, a1, a2, a3;
    uchar r0, r1, r2, r3;
    uchar sh0, sh1, sh2, sh3;
};

struct FC6Task {
    uint rowOff;
    uint baseMask;
    uint a0, a1, a2, a3, a4, a5;
    uchar r0, r1, r2, r3, r4, r5;
    uchar sh0, sh1, sh2, sh3, sh4, sh5;
};

struct FC8Task {
    uint rowOff;
    uint baseMask;
    uint a0, a1, a2, a3, a4, a5, a6, a7;
    uchar r0, r1, r2, r3, r4, r5, r6, r7;
    uchar sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7;
};

struct DeepTask {
    uint rowOff;
    uint baseMask;
    uint rem;
    uint pad;
    uint av[20];
    uchar r[20];
    uchar sh[20];
};

struct OddParams {
    uint numTasks;
    uint c0Full;
    uint m0;
    uint pad;
};

kernel void compactAndMax(
    device const uint* src [[buffer(0)]],
    device ushort* dst16 [[buffer(1)]],
    device uchar* dst8 [[buffer(2)]],
    device atomic_uint* maxValOut [[buffer(3)]],
    constant uint& n [[buffer(4)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid < n) {
        uint v = src[tid];
        dst16[tid] = (ushort)v;
        dst8[tid] = (uchar)v;
        if (v > 255u) {
            atomic_fetch_max_explicit(maxValOut, v, memory_order_relaxed);
        }
    }
}

// ============================================================
// EVEN n = 2m KERNELS (FC4, FC6, FC8, Deep)
// ============================================================

kernel void buildEvenFC4(
    constant uint& numTasks [[buffer(0)]],
    device const FC4Task* tasks [[buffer(1)]],
    constant uint* compat [[buffer(2)]],
    device const uint* rankOfMask [[buffer(3)]],
    device atomic_uint* table [[buffer(4)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= numTasks) return;
    FC4Task tk = tasks[tid];
    device atomic_uint* rowPtr = table + tk.rowOff;
    uint r0 = tk.r0, r1 = tk.r1, r2 = tk.r2, r3 = tk.r3;
    uint rb0 = r0 * 576u, rb1 = r1 * 576u, rb2 = r2 * 576u;
    uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3;
    uint baseMask = tk.baseMask;

    while (a0 != 0u) {
        uint j0 = ctz(a0); a0 &= a0 - 1u;
        uint p0 = rb0 + j0 * 24u;
        uint b1 = a1 & compat[p0 + r1]; if (b1 == 0u) continue;
        uint b2 = a2 & compat[p0 + r2]; if (b2 == 0u) continue;
        uint b3 = a3 & compat[p0 + r3]; if (b3 == 0u) continue;
        uint c0 = baseMask ^ (1u << j0);

        while (b1 != 0u) {
            uint j1 = ctz(b1); b1 &= b1 - 1u;
            uint p1 = rb1 + j1 * 24u;
            uint d2 = b2 & compat[p1 + r2]; if (d2 == 0u) continue;
            uint d3 = b3 & compat[p1 + r3]; if (d3 == 0u) continue;
            uint c1 = c0 ^ (1u << j1);

            while (d2 != 0u) {
                uint j2 = ctz(d2); d2 &= d2 - 1u;
                uint f3 = d3 & compat[rb2 + j2 * 24u + r3];
                if (f3 != 0u) {
                    uint c2 = c1 ^ (1u << j2);
                    while (f3 != 0u) {
                        uint j3 = ctz(f3); f3 &= f3 - 1u;
                        atomic_fetch_add_explicit(&rowPtr[rankOfMask[c2 ^ (1u << j3)]], 1u, memory_order_relaxed);
                    }
                }
            }
        }
    }
}

kernel void buildEvenFC6(
    constant uint& numTasks [[buffer(0)]],
    device const FC6Task* tasks [[buffer(1)]],
    constant uint* compat [[buffer(2)]],
    device const uint* rankOfMask [[buffer(3)]],
    device atomic_uint* table [[buffer(4)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= numTasks) return;
    FC6Task tk = tasks[tid];
    device atomic_uint* rowPtr = table + tk.rowOff;
    uint r0 = tk.r0, r1 = tk.r1, r2 = tk.r2, r3 = tk.r3, r4 = tk.r4, r5 = tk.r5;
    uint rb0 = r0 * 576u, rb1 = r1 * 576u, rb2 = r2 * 576u, rb3 = r3 * 576u, rb4 = r4 * 576u;
    uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3, a4 = tk.a4, a5 = tk.a5;
    uint baseMask = tk.baseMask;

    while (a0 != 0u) {
        uint j0 = ctz(a0); a0 &= a0 - 1u;
        uint p0 = rb0 + j0 * 24u;
        uint b1 = a1 & compat[p0 + r1]; if (b1 == 0u) continue;
        uint b2 = a2 & compat[p0 + r2]; if (b2 == 0u) continue;
        uint b3 = a3 & compat[p0 + r3]; if (b3 == 0u) continue;
        uint b4 = a4 & compat[p0 + r4]; if (b4 == 0u) continue;
        uint b5 = a5 & compat[p0 + r5]; if (b5 == 0u) continue;
        uint c0 = baseMask ^ (1u << j0);

        while (b1 != 0u) {
            uint j1 = ctz(b1); b1 &= b1 - 1u;
            uint p1 = rb1 + j1 * 24u;
            uint d2 = b2 & compat[p1 + r2]; if (d2 == 0u) continue;
            uint d3 = b3 & compat[p1 + r3]; if (d3 == 0u) continue;
            uint d4 = b4 & compat[p1 + r4]; if (d4 == 0u) continue;
            uint d5 = b5 & compat[p1 + r5]; if (d5 == 0u) continue;
            uint c1 = c0 ^ (1u << j1);

            while (d2 != 0u) {
                uint j2 = ctz(d2); d2 &= d2 - 1u;
                uint p2 = rb2 + j2 * 24u;
                uint f3 = d3 & compat[p2 + r3]; if (f3 == 0u) continue;
                uint f4 = d4 & compat[p2 + r4]; if (f4 == 0u) continue;
                uint f5 = d5 & compat[p2 + r5]; if (f5 == 0u) continue;
                uint c2 = c1 ^ (1u << j2);

                while (f3 != 0u) {
                    uint j3 = ctz(f3); f3 &= f3 - 1u;
                    uint p3 = rb3 + j3 * 24u;
                    uint g4 = f4 & compat[p3 + r4]; if (g4 == 0u) continue;
                    uint g5 = f5 & compat[p3 + r5]; if (g5 == 0u) continue;
                    uint c3 = c2 ^ (1u << j3);

                    while (g4 != 0u) {
                        uint j4 = ctz(g4); g4 &= g4 - 1u;
                        uint h5 = g5 & compat[rb4 + j4 * 24u + r5];
                        if (h5 != 0u) {
                            uint c4 = c3 ^ (1u << j4);
                            while (h5 != 0u) {
                                uint j5 = ctz(h5); h5 &= h5 - 1u;
                                atomic_fetch_add_explicit(&rowPtr[rankOfMask[c4 ^ (1u << j5)]], 1u, memory_order_relaxed);
                            }
                        }
                    }
                }
            }
        }
    }
}

kernel void buildEvenFC8(
    constant uint& numTasks [[buffer(0)]],
    device const FC8Task* tasks [[buffer(1)]],
    constant uint* compat [[buffer(2)]],
    device const uint* rankOfMask [[buffer(3)]],
    device atomic_uint* table [[buffer(4)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= numTasks) return;
    FC8Task tk = tasks[tid];
    device atomic_uint* rowPtr = table + tk.rowOff;
    uint r0 = tk.r0, r1 = tk.r1, r2 = tk.r2, r3 = tk.r3;
    uint r4 = tk.r4, r5 = tk.r5, r6 = tk.r6, r7 = tk.r7;
    uint rb0 = r0*576u, rb1 = r1*576u, rb2 = r2*576u, rb3 = r3*576u;
    uint rb4 = r4*576u, rb5 = r5*576u, rb6 = r6*576u;
    uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3;
    uint a4 = tk.a4, a5 = tk.a5, a6 = tk.a6, a7 = tk.a7;
    uint baseMask = tk.baseMask;

    while (a0 != 0u) {
        uint j0 = ctz(a0); a0 &= a0 - 1u;
        uint p0 = rb0 + j0 * 24u;
        uint b1 = a1 & compat[p0 + r1]; if (!b1) continue;
        uint b2 = a2 & compat[p0 + r2]; if (!b2) continue;
        uint b3 = a3 & compat[p0 + r3]; if (!b3) continue;
        uint b4 = a4 & compat[p0 + r4]; if (!b4) continue;
        uint b5 = a5 & compat[p0 + r5]; if (!b5) continue;
        uint b6 = a6 & compat[p0 + r6]; if (!b6) continue;
        uint b7 = a7 & compat[p0 + r7]; if (!b7) continue;
        uint c0 = baseMask ^ (1u << j0);

        while (b1 != 0u) {
            uint j1 = ctz(b1); b1 &= b1 - 1u;
            uint p1 = rb1 + j1 * 24u;
            uint d2 = b2 & compat[p1 + r2]; if (!d2) continue;
            uint d3 = b3 & compat[p1 + r3]; if (!d3) continue;
            uint d4 = b4 & compat[p1 + r4]; if (!d4) continue;
            uint d5 = b5 & compat[p1 + r5]; if (!d5) continue;
            uint d6 = b6 & compat[p1 + r6]; if (!d6) continue;
            uint d7 = b7 & compat[p1 + r7]; if (!d7) continue;
            uint c1 = c0 ^ (1u << j1);

            while (d2 != 0u) {
                uint j2 = ctz(d2); d2 &= d2 - 1u;
                uint p2 = rb2 + j2 * 24u;
                uint e3 = d3 & compat[p2 + r3]; if (!e3) continue;
                uint e4 = d4 & compat[p2 + r4]; if (!e4) continue;
                uint e5 = d5 & compat[p2 + r5]; if (!e5) continue;
                uint e6 = d6 & compat[p2 + r6]; if (!e6) continue;
                uint e7 = d7 & compat[p2 + r7]; if (!e7) continue;
                uint c2 = c1 ^ (1u << j2);

                while (e3 != 0u) {
                    uint j3 = ctz(e3); e3 &= e3 - 1u;
                    uint p3 = rb3 + j3 * 24u;
                    uint f4 = e4 & compat[p3 + r4]; if (!f4) continue;
                    uint f5 = e5 & compat[p3 + r5]; if (!f5) continue;
                    uint f6 = e6 & compat[p3 + r6]; if (!f6) continue;
                    uint f7 = e7 & compat[p3 + r7]; if (!f7) continue;
                    uint c3 = c2 ^ (1u << j3);

                    while (f4 != 0u) {
                        uint j4 = ctz(f4); f4 &= f4 - 1u;
                        uint p4 = rb4 + j4 * 24u;
                        uint g5 = f5 & compat[p4 + r5]; if (!g5) continue;
                        uint g6 = f6 & compat[p4 + r6]; if (!g6) continue;
                        uint g7 = f7 & compat[p4 + r7]; if (!g7) continue;
                        uint c4 = c3 ^ (1u << j4);

                        while (g5 != 0u) {
                            uint j5 = ctz(g5); g5 &= g5 - 1u;
                            uint p5 = rb5 + j5 * 24u;
                            uint h6 = g6 & compat[p5 + r6]; if (!h6) continue;
                            uint h7 = g7 & compat[p5 + r7]; if (!h7) continue;
                            uint c5 = c4 ^ (1u << j5);

                            while (h6 != 0u) {
                                uint j6 = ctz(h6); h6 &= h6 - 1u;
                                uint k7 = h7 & compat[rb6 + j6 * 24u + r7];
                                if (k7 != 0u) {
                                    uint c6 = c5 ^ (1u << j6);
                                    while (k7 != 0u) {
                                        uint j7 = ctz(k7); k7 &= k7 - 1u;
                                        atomic_fetch_add_explicit(&rowPtr[rankOfMask[c6 ^ (1u << j7)]], 1u, memory_order_relaxed);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// Iterative stack FC kernel for EVEN n (handles arbitrary rem <= 20, drops to FC3 at bottom!)
kernel void buildEvenDeep(
    constant uint& numTasks [[buffer(0)]],
    device const DeepTask* tasks [[buffer(1)]],
    constant uint* compat [[buffer(2)]],
    device const uint* rankOfMask [[buffer(3)]],
    device atomic_uint* table [[buffer(4)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= numTasks) return;
    DeepTask tk = tasks[tid];
    device atomic_uint* rowPtr = table + tk.rowOff;
    uint rem = tk.rem;

    uint stAv[8][12];
    uchar stR[8][12];
    uint stMask[8];
    uint stCur[8];
    uchar stRem[8];
    uchar stRow[8];

    int sp = 0;
    {
        // Pick MRV
        uint best = 0u, bestPc = popcount(tk.av[0]);
        for (uint i = 1u; i < rem; i++) {
            uint c = popcount(tk.av[i]);
            if (c < bestPc) { bestPc = c; best = i; if (c <= 1u) break; }
        }
        stCur[0] = tk.av[best];
        stRow[0] = tk.r[best];
        stMask[0] = tk.baseMask;
        stRem[0] = (uchar)(rem - 1u);
        uint p = 0u;
        for (uint i = 0u; i < rem; i++) if (i != best) { stAv[0][p] = tk.av[i]; stR[0][p] = tk.r[i]; p++; }
    }

    while (sp >= 0) {
        uint cur = stCur[sp];
        if (cur == 0u) { sp--; continue; }
        uint j = ctz(cur);
        stCur[sp] = cur & (cur - 1u);

        uint nrem = stRem[sp];
        uint nextMask = stMask[sp] ^ (1u << j);
        uint pBase = (uint)stRow[sp] * 576u + j * 24u;

        if (nrem == 4u) {
            uint a0 = stAv[sp][0] & compat[pBase + stR[sp][0]]; if (!a0) continue;
            uint a1 = stAv[sp][1] & compat[pBase + stR[sp][1]]; if (!a1) continue;
            uint a2 = stAv[sp][2] & compat[pBase + stR[sp][2]]; if (!a2) continue;
            uint a3 = stAv[sp][3] & compat[pBase + stR[sp][3]]; if (!a3) continue;
            uint r0 = stR[sp][0], r1 = stR[sp][1], r2 = stR[sp][2], r3 = stR[sp][3];
            uint rb0 = r0 * 576u, rb1 = r1 * 576u, rb2 = r2 * 576u;
            while (a0 != 0u) {
                uint j0 = ctz(a0); a0 &= a0 - 1u;
                uint q0 = rb0 + j0 * 24u;
                uint b1 = a1 & compat[q0 + r1]; if (!b1) continue;
                uint b2 = a2 & compat[q0 + r2]; if (!b2) continue;
                uint b3 = a3 & compat[q0 + r3]; if (!b3) continue;
                uint c0 = nextMask ^ (1u << j0);
                while (b1 != 0u) {
                    uint j1 = ctz(b1); b1 &= b1 - 1u;
                    uint q1 = rb1 + j1 * 24u;
                    uint d2 = b2 & compat[q1 + r2]; if (!d2) continue;
                    uint d3 = b3 & compat[q1 + r3]; if (!d3) continue;
                    uint c1 = c0 ^ (1u << j1);
                    while (d2 != 0u) {
                        uint j2 = ctz(d2); d2 &= d2 - 1u;
                        uint f3 = d3 & compat[rb2 + j2 * 24u + r3];
                        if (f3 != 0u) {
                            uint c2 = c1 ^ (1u << j2);
                            while (f3 != 0u) {
                                uint j3 = ctz(f3); f3 &= f3 - 1u;
                                atomic_fetch_add_explicit(&rowPtr[rankOfMask[c2 ^ (1u << j3)]], 1u, memory_order_relaxed);
                            }
                        }
                    }
                }
            }
            continue;
        }

        uint nextAv[12];
        uint best = 0u, bestPc = 32u;
        bool ok = true;
        for (uint i = 0u; i < nrem; i++) {
            uint na = stAv[sp][i] & compat[pBase + stR[sp][i]];
            if (na == 0u) { ok = false; break; }
            nextAv[i] = na;
            uint pc = popcount(na);
            if (pc < bestPc) { bestPc = pc; best = i; }
        }
        if (!ok) continue;

        int nsp = sp + 1;
        stCur[nsp] = nextAv[best];
        stRow[nsp] = stR[sp][best];
        stMask[nsp] = nextMask;
        stRem[nsp] = (uchar)(nrem - 1u);
        uint p = 0u;
        for (uint i = 0u; i < nrem; i++) if (i != best) { stAv[nsp][p] = nextAv[i]; stR[nsp][p] = stR[sp][i]; p++; }
        sp = nsp;
    }
}

template <typename T>
inline void queryEvenFC4Impl(
    constant uint& numTasks,
    device const FC4Task* tasks,
    constant uint* compat,
    device const uint* rankOfMask,
    device const T* table,
    device ulong* groupResults,
    uint tid, uint lid, uint gid,
    threadgroup ulong* tgSum)
{
    ulong total = 0UL;
    if (tid < numTasks) {
        FC4Task tk = tasks[tid];
        device const T* rowPtr = table + tk.rowOff;
        uint r0 = tk.r0, r1 = tk.r1, r2 = tk.r2, r3 = tk.r3;
        uint rb0 = r0*576u, rb1 = r1*576u, rb2 = r2*576u;
        uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3;
        uint baseMask = tk.baseMask;

        while (a0 != 0u) {
            uint j0 = ctz(a0); a0 &= a0 - 1u;
            uint p0 = rb0 + j0 * 24u;
            uint b1 = a1 & compat[p0 + r1]; if (b1 == 0u) continue;
            uint b2 = a2 & compat[p0 + r2]; if (b2 == 0u) continue;
            uint b3 = a3 & compat[p0 + r3]; if (b3 == 0u) continue;
            uint c0 = baseMask ^ (1u << j0);

            uint sub = 0u;
            while (b1 != 0u) {
                uint j1 = ctz(b1); b1 &= b1 - 1u;
                uint p1 = rb1 + j1 * 24u;
                uint d2 = b2 & compat[p1 + r2]; if (d2 == 0u) continue;
                uint d3 = b3 & compat[p1 + r3]; if (d3 == 0u) continue;
                uint c1 = c0 ^ (1u << j1);

                while (d2 != 0u) {
                    uint j2 = ctz(d2); d2 &= d2 - 1u;
                    uint f3 = d3 & compat[rb2 + j2 * 24u + r3];
                    if (f3 != 0u) {
                        uint c2 = c1 ^ (1u << j2);
                        while (f3 != 0u) {
                            uint j3 = ctz(f3); f3 &= f3 - 1u;
                            sub += (uint)rowPtr[rankOfMask[c2 ^ (1u << j3)]];
                        }
                    }
                }
            }
            total += (ulong)sub;
        }
    }
    tgSum[lid] = total;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint s = 128u; s > 0u; s >>= 1) {
        if (lid < s) tgSum[lid] += tgSum[lid + s];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lid == 0u) groupResults[gid] = tgSum[0];
}

template <typename T>
inline void queryEvenFC6Impl(
    constant uint& numTasks,
    device const FC6Task* tasks,
    constant uint* compat,
    device const uint* rankOfMask,
    device const T* table,
    device ulong* groupResults,
    uint tid, uint lid, uint gid,
    threadgroup ulong* tgSum)
{
    ulong total = 0UL;
    if (tid < numTasks) {
        FC6Task tk = tasks[tid];
        device const T* rowPtr = table + tk.rowOff;
        uint r0 = tk.r0, r1 = tk.r1, r2 = tk.r2, r3 = tk.r3, r4 = tk.r4, r5 = tk.r5;
        uint rb0 = r0*576u, rb1 = r1*576u, rb2 = r2*576u, rb3 = r3*576u, rb4 = r4*576u;
        uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3, a4 = tk.a4, a5 = tk.a5;
        uint baseMask = tk.baseMask;

        while (a0 != 0u) {
            uint j0 = ctz(a0); a0 &= a0 - 1u;
            uint p0 = rb0 + j0 * 24u;
            uint b1 = a1 & compat[p0 + r1]; if (b1 == 0u) continue;
            uint b2 = a2 & compat[p0 + r2]; if (b2 == 0u) continue;
            uint b3 = a3 & compat[p0 + r3]; if (b3 == 0u) continue;
            uint b4 = a4 & compat[p0 + r4]; if (b4 == 0u) continue;
            uint b5 = a5 & compat[p0 + r5]; if (b5 == 0u) continue;
            uint c0 = baseMask ^ (1u << j0);

            while (b1 != 0u) {
                uint j1 = ctz(b1); b1 &= b1 - 1u;
                uint p1 = rb1 + j1 * 24u;
                uint d2 = b2 & compat[p1 + r2]; if (d2 == 0u) continue;
                uint d3 = b3 & compat[p1 + r3]; if (d3 == 0u) continue;
                uint d4 = b4 & compat[p1 + r4]; if (d4 == 0u) continue;
                uint d5 = b5 & compat[p1 + r5]; if (d5 == 0u) continue;
                uint c1 = c0 ^ (1u << j1);

                uint sub = 0u;
                while (d2 != 0u) {
                    uint j2 = ctz(d2); d2 &= d2 - 1u;
                    uint p2 = rb2 + j2 * 24u;
                    uint f3 = d3 & compat[p2 + r3]; if (f3 == 0u) continue;
                    uint f4 = d4 & compat[p2 + r4]; if (f4 == 0u) continue;
                    uint f5 = d5 & compat[p2 + r5]; if (f5 == 0u) continue;
                    uint c2 = c1 ^ (1u << j2);

                    while (f3 != 0u) {
                        uint j3 = ctz(f3); f3 &= f3 - 1u;
                        uint p3 = rb3 + j3 * 24u;
                        uint g4 = f4 & compat[p3 + r4]; if (g4 == 0u) continue;
                        uint g5 = f5 & compat[p3 + r5]; if (g5 == 0u) continue;
                        uint c3 = c2 ^ (1u << j3);

                        while (g4 != 0u) {
                            uint j4 = ctz(g4); g4 &= g4 - 1u;
                            uint h5 = g5 & compat[rb4 + j4 * 24u + r5];
                            if (h5 != 0u) {
                                uint c4 = c3 ^ (1u << j4);
                                while (h5 != 0u) {
                                    uint j5 = ctz(h5); h5 &= h5 - 1u;
                                    sub += (uint)rowPtr[rankOfMask[c4 ^ (1u << j5)]];
                                }
                            }
                        }
                    }
                }
                total += (ulong)sub;
            }
        }
    }
    tgSum[lid] = total;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint s = 128u; s > 0u; s >>= 1) {
        if (lid < s) tgSum[lid] += tgSum[lid + s];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lid == 0u) groupResults[gid] = tgSum[0];
}

template <typename T>
inline void queryEvenFC8Impl(
    constant uint& numTasks,
    device const FC8Task* tasks,
    constant uint* compat,
    device const uint* rankOfMask,
    device const T* table,
    device ulong* groupResults,
    uint tid, uint lid, uint gid,
    threadgroup ulong* tgSum)
{
    ulong total = 0UL;
    if (tid < numTasks) {
        FC8Task tk = tasks[tid];
        device const T* rowPtr = table + tk.rowOff;
        uint r0 = tk.r0, r1 = tk.r1, r2 = tk.r2, r3 = tk.r3;
        uint r4 = tk.r4, r5 = tk.r5, r6 = tk.r6, r7 = tk.r7;
        uint rb0 = r0*576u, rb1 = r1*576u, rb2 = r2*576u, rb3 = r3*576u;
        uint rb4 = r4*576u, rb5 = r5*576u, rb6 = r6*576u;
        uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3;
        uint a4 = tk.a4, a5 = tk.a5, a6 = tk.a6, a7 = tk.a7;
        uint baseMask = tk.baseMask;

        while (a0 != 0u) {
            uint j0 = ctz(a0); a0 &= a0 - 1u;
            uint p0 = rb0 + j0 * 24u;
            uint b1 = a1 & compat[p0 + r1]; if (!b1) continue;
            uint b2 = a2 & compat[p0 + r2]; if (!b2) continue;
            uint b3 = a3 & compat[p0 + r3]; if (!b3) continue;
            uint b4 = a4 & compat[p0 + r4]; if (!b4) continue;
            uint b5 = a5 & compat[p0 + r5]; if (!b5) continue;
            uint b6 = a6 & compat[p0 + r6]; if (!b6) continue;
            uint b7 = a7 & compat[p0 + r7]; if (!b7) continue;
            uint c0 = baseMask ^ (1u << j0);

            while (b1 != 0u) {
                uint j1 = ctz(b1); b1 &= b1 - 1u;
                uint p1 = rb1 + j1 * 24u;
                uint d2 = b2 & compat[p1 + r2]; if (!d2) continue;
                uint d3 = b3 & compat[p1 + r3]; if (!d3) continue;
                uint d4 = b4 & compat[p1 + r4]; if (!d4) continue;
                uint d5 = b5 & compat[p1 + r5]; if (!d5) continue;
                uint d6 = b6 & compat[p1 + r6]; if (!d6) continue;
                uint d7 = b7 & compat[p1 + r7]; if (!d7) continue;
                uint c1 = c0 ^ (1u << j1);

                while (d2 != 0u) {
                    uint j2 = ctz(d2); d2 &= d2 - 1u;
                    uint p2 = rb2 + j2 * 24u;
                    uint e3 = d3 & compat[p2 + r3]; if (!e3) continue;
                    uint e4 = d4 & compat[p2 + r4]; if (!e4) continue;
                    uint e5 = d5 & compat[p2 + r5]; if (!e5) continue;
                    uint e6 = d6 & compat[p2 + r6]; if (!e6) continue;
                    uint e7 = d7 & compat[p2 + r7]; if (!e7) continue;
                    uint c2 = c1 ^ (1u << j2);

                    uint sub = 0u;
                    while (e3 != 0u) {
                        uint j3 = ctz(e3); e3 &= e3 - 1u;
                        uint p3 = rb3 + j3 * 24u;
                        uint f4 = e4 & compat[p3 + r4]; if (!f4) continue;
                        uint f5 = e5 & compat[p3 + r5]; if (!f5) continue;
                        uint f6 = e6 & compat[p3 + r6]; if (!f6) continue;
                        uint f7 = e7 & compat[p3 + r7]; if (!f7) continue;
                        uint c3 = c2 ^ (1u << j3);

                        while (f4 != 0u) {
                            uint j4 = ctz(f4); f4 &= f4 - 1u;
                            uint p4 = rb4 + j4 * 24u;
                            uint g5 = f5 & compat[p4 + r5]; if (!g5) continue;
                            uint g6 = f6 & compat[p4 + r6]; if (!g6) continue;
                            uint g7 = f7 & compat[p4 + r7]; if (!g7) continue;
                            uint c4 = c3 ^ (1u << j4);

                            while (g5 != 0u) {
                                uint j5 = ctz(g5); g5 &= g5 - 1u;
                                uint p5 = rb5 + j5 * 24u;
                                uint h6 = g6 & compat[p5 + r6]; if (!h6) continue;
                                uint h7 = g7 & compat[p5 + r7]; if (!h7) continue;
                                uint c5 = c4 ^ (1u << j5);

                                while (h6 != 0u) {
                                    uint j6 = ctz(h6); h6 &= h6 - 1u;
                                    uint k7 = h7 & compat[rb6 + j6 * 24u + r7];
                                    if (k7 != 0u) {
                                        uint c6 = c5 ^ (1u << j6);
                                        while (k7 != 0u) {
                                            uint j7 = ctz(k7); k7 &= k7 - 1u;
                                            sub += (uint)rowPtr[rankOfMask[c6 ^ (1u << j7)]];
                                        }
                                    }
                                }
                            }
                        }
                    }
                    total += (ulong)sub;
                }
            }
        }
    }
    tgSum[lid] = total;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint s = 128u; s > 0u; s >>= 1) {
        if (lid < s) tgSum[lid] += tgSum[lid + s];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lid == 0u) groupResults[gid] = tgSum[0];
}

#define DECL_EVEN_Q(NAME, TASK, IMPL, T) \
kernel void NAME( \
    constant uint& numTasks [[buffer(0)]], \
    device const TASK* tasks [[buffer(1)]], \
    constant uint* compat [[buffer(2)]], \
    device const uint* rankOfMask [[buffer(3)]], \
    device const T* table [[buffer(4)]], \
    device ulong* groupResults [[buffer(5)]], \
    uint tid [[thread_position_in_grid]], \
    uint lid [[thread_position_in_threadgroup]], \
    uint gid [[threadgroup_position_in_grid]]) { \
    threadgroup ulong tgSum[256]; \
    IMPL<T>(numTasks, tasks, compat, rankOfMask, table, groupResults, tid, lid, gid, tgSum); \
}

DECL_EVEN_Q(queryEvenFC4_u8,  FC4Task, queryEvenFC4Impl, uchar)
DECL_EVEN_Q(queryEvenFC4_u16, FC4Task, queryEvenFC4Impl, ushort)
DECL_EVEN_Q(queryEvenFC4_u32, FC4Task, queryEvenFC4Impl, uint)
DECL_EVEN_Q(queryEvenFC6_u8,  FC6Task, queryEvenFC6Impl, uchar)
DECL_EVEN_Q(queryEvenFC6_u16, FC6Task, queryEvenFC6Impl, ushort)
DECL_EVEN_Q(queryEvenFC6_u32, FC6Task, queryEvenFC6Impl, uint)
DECL_EVEN_Q(queryEvenFC8_u8,  FC8Task, queryEvenFC8Impl, uchar)
DECL_EVEN_Q(queryEvenFC8_u16, FC8Task, queryEvenFC8Impl, ushort)
DECL_EVEN_Q(queryEvenFC8_u32, FC8Task, queryEvenFC8Impl, uint)

// ============================================================
// ODD n = 2m + 1 KERNELS (FC4, FC6, FC8, Deep)
// ============================================================

#define ODD_BUILD_LEAF(H_MASK, C_PREV, SH_LAST) \
    uint m0b = (H_MASK) & 0x55555555u; \
    uint m1b = ((H_MASK) >> 1) & 0x55555555u; \
    uint any = m0b | m1b; \
    uint both = m0b & m1b; \
    uint cm0 = (C_PREV) & c0Full; \
    uint cm1 = (C_PREV) >> m0; \
    if ((SH_LAST) == 0u) { \
        uint r1v = rankC1[cm1]; \
        while (any != 0u) { \
            uint b = ctz(any); any &= any - 1u; \
            uint mult = 1u + ((both >> b) & 1u); \
            uint col = rankC0Scaled[cm0 ^ (1u << (b >> 1))] + r1v; \
            atomic_fetch_add_explicit(&rowPtr[col], mult, memory_order_relaxed); \
        } \
    } else { \
        uint r0s = rankC0Scaled[cm0]; \
        while (any != 0u) { \
            uint b = ctz(any); any &= any - 1u; \
            uint mult = 1u + ((both >> b) & 1u); \
            uint col = r0s + rankC1[cm1 ^ (1u << (b >> 1))]; \
            atomic_fetch_add_explicit(&rowPtr[col], mult, memory_order_relaxed); \
        } \
    }

#define ODD_QUERY_LEAF(H_MASK, C_PREV, SH_LAST, ACC) \
    uint m0b = (H_MASK) & 0x55555555u; \
    uint m1b = ((H_MASK) >> 1) & 0x55555555u; \
    uint any = m0b | m1b; \
    uint both = m0b & m1b; \
    uint cm0 = (C_PREV) & c0Full; \
    uint cm1 = (C_PREV) >> m0; \
    if ((SH_LAST) == 0u) { \
        uint r1v = rankC1[cm1]; \
        while (any != 0u) { \
            uint b = ctz(any); any &= any - 1u; \
            uint mult = 1u + ((both >> b) & 1u); \
            (ACC) += mult * (uint)rowPtr[rankC0Scaled[cm0 ^ (1u << (b >> 1))] + r1v]; \
        } \
    } else { \
        uint r0s = rankC0Scaled[cm0]; \
        while (any != 0u) { \
            uint b = ctz(any); any &= any - 1u; \
            uint mult = 1u + ((both >> b) & 1u); \
            (ACC) += mult * (uint)rowPtr[r0s + rankC1[cm1 ^ (1u << (b >> 1))]]; \
        } \
    }

kernel void buildOddFC4(
    constant OddParams& P [[buffer(0)]],
    device const FC4Task* tasks [[buffer(1)]],
    constant uint* compat [[buffer(2)]],
    constant uint* rankC0Scaled [[buffer(3)]],
    constant uint* rankC1 [[buffer(4)]],
    device atomic_uint* table [[buffer(5)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= P.numTasks) return;
    FC4Task tk = tasks[tid];
    device atomic_uint* rowPtr = table + tk.rowOff;
    uint r0 = tk.r0, r1 = tk.r1, r2 = tk.r2, r3 = tk.r3;
    uint rb0 = r0*576u, rb1 = r1*576u, rb2 = r2*576u;
    uint sh0 = tk.sh0, sh1 = tk.sh1, sh2 = tk.sh2, sh3 = tk.sh3;
    uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3;
    uint baseMask = tk.baseMask;
    uint c0Full = P.c0Full, m0 = P.m0;

    while (a0 != 0u) {
        uint v0 = ctz(a0); a0 &= a0 - 1u;
        uint p0 = rb0 + v0 * 24u;
        uint b1 = a1 & compat[p0 + r1]; if (b1 == 0u) continue;
        uint b2 = a2 & compat[p0 + r2]; if (b2 == 0u) continue;
        uint b3 = a3 & compat[p0 + r3]; if (b3 == 0u) continue;
        uint c0 = baseMask ^ (1u << ((v0 >> 1) + sh0));

        while (b1 != 0u) {
            uint v1 = ctz(b1); b1 &= b1 - 1u;
            uint p1 = rb1 + v1 * 24u;
            uint d2 = b2 & compat[p1 + r2]; if (d2 == 0u) continue;
            uint d3 = b3 & compat[p1 + r3]; if (d3 == 0u) continue;
            uint c1 = c0 ^ (1u << ((v1 >> 1) + sh1));

            while (d2 != 0u) {
                uint v2 = ctz(d2); d2 &= d2 - 1u;
                uint f3 = d3 & compat[rb2 + v2 * 24u + r3];
                if (f3 != 0u) {
                    uint c2 = c1 ^ (1u << ((v2 >> 1) + sh2));
                    ODD_BUILD_LEAF(f3, c2, sh3)
                }
            }
        }
    }
}

kernel void buildOddFC6(
    constant OddParams& P [[buffer(0)]],
    device const FC6Task* tasks [[buffer(1)]],
    constant uint* compat [[buffer(2)]],
    constant uint* rankC0Scaled [[buffer(3)]],
    constant uint* rankC1 [[buffer(4)]],
    device atomic_uint* table [[buffer(5)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= P.numTasks) return;
    FC6Task tk = tasks[tid];
    device atomic_uint* rowPtr = table + tk.rowOff;
    uint r0 = tk.r0, r1 = tk.r1, r2 = tk.r2, r3 = tk.r3, r4 = tk.r4, r5 = tk.r5;
    uint rb0 = r0*576u, rb1 = r1*576u, rb2 = r2*576u, rb3 = r3*576u, rb4 = r4*576u;
    uint sh0 = tk.sh0, sh1 = tk.sh1, sh2 = tk.sh2, sh3 = tk.sh3, sh4 = tk.sh4, sh5 = tk.sh5;
    uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3, a4 = tk.a4, a5 = tk.a5;
    uint baseMask = tk.baseMask;
    uint c0Full = P.c0Full, m0 = P.m0;

    while (a0 != 0u) {
        uint v0 = ctz(a0); a0 &= a0 - 1u;
        uint p0 = rb0 + v0 * 24u;
        uint b1 = a1 & compat[p0 + r1]; if (b1 == 0u) continue;
        uint b2 = a2 & compat[p0 + r2]; if (b2 == 0u) continue;
        uint b3 = a3 & compat[p0 + r3]; if (b3 == 0u) continue;
        uint b4 = a4 & compat[p0 + r4]; if (b4 == 0u) continue;
        uint b5 = a5 & compat[p0 + r5]; if (b5 == 0u) continue;
        uint c0 = baseMask ^ (1u << ((v0 >> 1) + sh0));

        while (b1 != 0u) {
            uint v1 = ctz(b1); b1 &= b1 - 1u;
            uint p1 = rb1 + v1 * 24u;
            uint d2 = b2 & compat[p1 + r2]; if (d2 == 0u) continue;
            uint d3 = b3 & compat[p1 + r3]; if (d3 == 0u) continue;
            uint d4 = b4 & compat[p1 + r4]; if (d4 == 0u) continue;
            uint d5 = b5 & compat[p1 + r5]; if (d5 == 0u) continue;
            uint c1 = c0 ^ (1u << ((v1 >> 1) + sh1));

            while (d2 != 0u) {
                uint v2 = ctz(d2); d2 &= d2 - 1u;
                uint p2 = rb2 + v2 * 24u;
                uint f3 = d3 & compat[p2 + r3]; if (f3 == 0u) continue;
                uint f4 = d4 & compat[p2 + r4]; if (f4 == 0u) continue;
                uint f5 = d5 & compat[p2 + r5]; if (f5 == 0u) continue;
                uint c2 = c1 ^ (1u << ((v2 >> 1) + sh2));

                while (f3 != 0u) {
                    uint v3 = ctz(f3); f3 &= f3 - 1u;
                    uint p3 = rb3 + v3 * 24u;
                    uint g4 = f4 & compat[p3 + r4]; if (g4 == 0u) continue;
                    uint g5 = f5 & compat[p3 + r5]; if (g5 == 0u) continue;
                    uint c3 = c2 ^ (1u << ((v3 >> 1) + sh3));

                    while (g4 != 0u) {
                        uint v4 = ctz(g4); g4 &= g4 - 1u;
                        uint h5 = g5 & compat[rb4 + v4 * 24u + r5];
                        if (h5 != 0u) {
                            uint c4 = c3 ^ (1u << ((v4 >> 1) + sh4));
                            ODD_BUILD_LEAF(h5, c4, sh5)
                        }
                    }
                }
            }
        }
    }
}

kernel void buildOddFC8(
    constant OddParams& P [[buffer(0)]],
    device const FC8Task* tasks [[buffer(1)]],
    constant uint* compat [[buffer(2)]],
    constant uint* rankC0Scaled [[buffer(3)]],
    constant uint* rankC1 [[buffer(4)]],
    device atomic_uint* table [[buffer(5)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= P.numTasks) return;
    FC8Task tk = tasks[tid];
    device atomic_uint* rowPtr = table + tk.rowOff;
    uint r0 = tk.r0, r1 = tk.r1, r2 = tk.r2, r3 = tk.r3;
    uint r4 = tk.r4, r5 = tk.r5, r6 = tk.r6, r7 = tk.r7;
    uint rb0 = r0*576u, rb1 = r1*576u, rb2 = r2*576u, rb3 = r3*576u;
    uint rb4 = r4*576u, rb5 = r5*576u, rb6 = r6*576u;
    uint sh0 = tk.sh0, sh1 = tk.sh1, sh2 = tk.sh2, sh3 = tk.sh3;
    uint sh4 = tk.sh4, sh5 = tk.sh5, sh6 = tk.sh6, sh7 = tk.sh7;
    uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3;
    uint a4 = tk.a4, a5 = tk.a5, a6 = tk.a6, a7 = tk.a7;
    uint baseMask = tk.baseMask;
    uint c0Full = P.c0Full, m0 = P.m0;

    while (a0 != 0u) {
        uint v0 = ctz(a0); a0 &= a0 - 1u;
        uint p0 = rb0 + v0 * 24u;
        uint b1 = a1 & compat[p0 + r1]; if (!b1) continue;
        uint b2 = a2 & compat[p0 + r2]; if (!b2) continue;
        uint b3 = a3 & compat[p0 + r3]; if (!b3) continue;
        uint b4 = a4 & compat[p0 + r4]; if (!b4) continue;
        uint b5 = a5 & compat[p0 + r5]; if (!b5) continue;
        uint b6 = a6 & compat[p0 + r6]; if (!b6) continue;
        uint b7 = a7 & compat[p0 + r7]; if (!b7) continue;
        uint c0 = baseMask ^ (1u << ((v0 >> 1) + sh0));

        while (b1 != 0u) {
            uint v1 = ctz(b1); b1 &= b1 - 1u;
            uint p1 = rb1 + v1 * 24u;
            uint d2 = b2 & compat[p1 + r2]; if (!d2) continue;
            uint d3 = b3 & compat[p1 + r3]; if (!d3) continue;
            uint d4 = b4 & compat[p1 + r4]; if (!d4) continue;
            uint d5 = b5 & compat[p1 + r5]; if (!d5) continue;
            uint d6 = b6 & compat[p1 + r6]; if (!d6) continue;
            uint d7 = b7 & compat[p1 + r7]; if (!d7) continue;
            uint c1 = c0 ^ (1u << ((v1 >> 1) + sh1));

            while (d2 != 0u) {
                uint v2 = ctz(d2); d2 &= d2 - 1u;
                uint p2 = rb2 + v2 * 24u;
                uint e3 = d3 & compat[p2 + r3]; if (!e3) continue;
                uint e4 = d4 & compat[p2 + r4]; if (!e4) continue;
                uint e5 = d5 & compat[p2 + r5]; if (!e5) continue;
                uint e6 = d6 & compat[p2 + r6]; if (!e6) continue;
                uint e7 = d7 & compat[p2 + r7]; if (!e7) continue;
                uint c2 = c1 ^ (1u << ((v2 >> 1) + sh2));

                while (e3 != 0u) {
                    uint v3 = ctz(e3); e3 &= e3 - 1u;
                    uint p3 = rb3 + v3 * 24u;
                    uint f4 = e4 & compat[p3 + r4]; if (!f4) continue;
                    uint f5 = e5 & compat[p3 + r5]; if (!f5) continue;
                    uint f6 = e6 & compat[p3 + r6]; if (!f6) continue;
                    uint f7 = e7 & compat[p3 + r7]; if (!f7) continue;
                    uint c3 = c2 ^ (1u << ((v3 >> 1) + sh3));

                    while (f4 != 0u) {
                        uint v4 = ctz(f4); f4 &= f4 - 1u;
                        uint p4 = rb4 + v4 * 24u;
                        uint g5 = f5 & compat[p4 + r5]; if (!g5) continue;
                        uint g6 = f6 & compat[p4 + r6]; if (!g6) continue;
                        uint g7 = f7 & compat[p4 + r7]; if (!g7) continue;
                        uint c4 = c3 ^ (1u << ((v4 >> 1) + sh4));

                        while (g5 != 0u) {
                            uint v5 = ctz(g5); g5 &= g5 - 1u;
                            uint p5 = rb5 + v5 * 24u;
                            uint h6 = g6 & compat[p5 + r6]; if (!h6) continue;
                            uint h7 = g7 & compat[p5 + r7]; if (!h7) continue;
                            uint c5 = c4 ^ (1u << ((v5 >> 1) + sh5));

                            while (h6 != 0u) {
                                uint v6 = ctz(h6); h6 &= h6 - 1u;
                                uint k7 = h7 & compat[rb6 + v6 * 24u + r7];
                                if (k7 != 0u) {
                                    uint c6 = c5 ^ (1u << ((v6 >> 1) + sh6));
                                    ODD_BUILD_LEAF(k7, c6, sh7)
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

kernel void buildOddDeep(
    constant OddParams& P [[buffer(0)]],
    device const DeepTask* tasks [[buffer(1)]],
    constant uint* compat [[buffer(2)]],
    constant uint* rankC0Scaled [[buffer(3)]],
    constant uint* rankC1 [[buffer(4)]],
    device atomic_uint* table [[buffer(5)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= P.numTasks) return;
    DeepTask tk = tasks[tid];
    device atomic_uint* rowPtr = table + tk.rowOff;
    uint c0Full = P.c0Full, m0 = P.m0;
    uint rem = tk.rem;

    uint stAv[8][12];
    uchar stR[8][12];
    uchar stSh[8][12];
    uint stMask[8];
    uint stCur[8];
    uchar stRem[8];
    uchar stRow[8];
    uchar stRowSh[8];

    int sp = 0;
    {
        uint best = 0u, bestPc = popcount(tk.av[0]);
        for (uint i = 1u; i < rem; i++) {
            uint c = popcount(tk.av[i]);
            if (c < bestPc) { bestPc = c; best = i; if (c <= 1u) break; }
        }
        stCur[0] = tk.av[best];
        stRow[0] = tk.r[best];
        stRowSh[0] = tk.sh[best];
        stMask[0] = tk.baseMask;
        stRem[0] = (uchar)(rem - 1u);
        uint p = 0u;
        for (uint i = 0u; i < rem; i++) if (i != best) { stAv[0][p] = tk.av[i]; stR[0][p] = tk.r[i]; stSh[0][p] = tk.sh[i]; p++; }
    }

    while (sp >= 0) {
        uint cur = stCur[sp];
        if (cur == 0u) { sp--; continue; }
        uint v = ctz(cur);
        stCur[sp] = cur & (cur - 1u);

        uint nrem = stRem[sp];
        uint nextMask = stMask[sp] ^ (1u << ((v >> 1) + (uint)stRowSh[sp]));
        uint pBase = (uint)stRow[sp] * 576u + v * 24u;

        if (nrem == 4u) {
            uint a0 = stAv[sp][0] & compat[pBase + stR[sp][0]]; if (!a0) continue;
            uint a1 = stAv[sp][1] & compat[pBase + stR[sp][1]]; if (!a1) continue;
            uint a2 = stAv[sp][2] & compat[pBase + stR[sp][2]]; if (!a2) continue;
            uint a3 = stAv[sp][3] & compat[pBase + stR[sp][3]]; if (!a3) continue;
            uint r0 = stR[sp][0], r1 = stR[sp][1], r2 = stR[sp][2], r3 = stR[sp][3];
            uint sh0 = stSh[sp][0], sh1 = stSh[sp][1], sh2 = stSh[sp][2], sh3 = stSh[sp][3];
            uint rb0 = r0 * 576u, rb1 = r1 * 576u, rb2 = r2 * 576u;
            while (a0 != 0u) {
                uint v0 = ctz(a0); a0 &= a0 - 1u;
                uint q0 = rb0 + v0 * 24u;
                uint b1 = a1 & compat[q0 + r1]; if (!b1) continue;
                uint b2 = a2 & compat[q0 + r2]; if (!b2) continue;
                uint b3 = a3 & compat[q0 + r3]; if (!b3) continue;
                uint c0 = nextMask ^ (1u << ((v0 >> 1) + sh0));
                while (b1 != 0u) {
                    uint v1 = ctz(b1); b1 &= b1 - 1u;
                    uint q1 = rb1 + v1 * 24u;
                    uint d2 = b2 & compat[q1 + r2]; if (!d2) continue;
                    uint d3 = b3 & compat[q1 + r3]; if (!d3) continue;
                    uint c1 = c0 ^ (1u << ((v1 >> 1) + sh1));
                    while (d2 != 0u) {
                        uint v2 = ctz(d2); d2 &= d2 - 1u;
                        uint f3 = d3 & compat[rb2 + v2 * 24u + r3];
                        if (f3 != 0u) {
                            uint c2 = c1 ^ (1u << ((v2 >> 1) + sh2));
                            ODD_BUILD_LEAF(f3, c2, sh3)
                        }
                    }
                }
            }
            continue;
        }

        uint nextAv[12];
        uint best = 0u, bestPc = 32u;
        bool ok = true;
        for (uint i = 0u; i < nrem; i++) {
            uint na = stAv[sp][i] & compat[pBase + stR[sp][i]];
            if (na == 0u) { ok = false; break; }
            nextAv[i] = na;
            uint pc = popcount(na);
            if (pc < bestPc) { bestPc = pc; best = i; }
        }
        if (!ok) continue;

        int nsp = sp + 1;
        stCur[nsp] = nextAv[best];
        stRow[nsp] = stR[sp][best];
        stRowSh[nsp] = stSh[sp][best];
        stMask[nsp] = nextMask;
        stRem[nsp] = (uchar)(nrem - 1u);
        uint p = 0u;
        for (uint i = 0u; i < nrem; i++) if (i != best) { stAv[nsp][p] = nextAv[i]; stR[nsp][p] = stR[sp][i]; stSh[nsp][p] = stSh[sp][i]; p++; }
        sp = nsp;
    }
}

template <typename T>
inline void queryOddFC4Impl(
    constant OddParams& P,
    device const FC4Task* tasks,
    constant uint* compat,
    constant uint* rankC0Scaled,
    constant uint* rankC1,
    device const T* table,
    device ulong* groupResults,
    uint tid, uint lid, uint gid,
    threadgroup ulong* tgSum)
{
    ulong total = 0UL;
    if (tid < P.numTasks) {
        FC4Task tk = tasks[tid];
        device const T* rowPtr = table + tk.rowOff;
        uint r0 = tk.r0, r1 = tk.r1, r2 = tk.r2, r3 = tk.r3;
        uint rb0 = r0*576u, rb1 = r1*576u, rb2 = r2*576u;
        uint sh0 = tk.sh0, sh1 = tk.sh1, sh2 = tk.sh2, sh3 = tk.sh3;
        uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3;
        uint baseMask = tk.baseMask;
        uint c0Full = P.c0Full, m0 = P.m0;

        while (a0 != 0u) {
            uint v0 = ctz(a0); a0 &= a0 - 1u;
            uint p0 = rb0 + v0 * 24u;
            uint b1 = a1 & compat[p0 + r1]; if (b1 == 0u) continue;
            uint b2 = a2 & compat[p0 + r2]; if (b2 == 0u) continue;
            uint b3 = a3 & compat[p0 + r3]; if (b3 == 0u) continue;
            uint c0 = baseMask ^ (1u << ((v0 >> 1) + sh0));

            uint sub = 0u;
            while (b1 != 0u) {
                uint v1 = ctz(b1); b1 &= b1 - 1u;
                uint p1 = rb1 + v1 * 24u;
                uint d2 = b2 & compat[p1 + r2]; if (d2 == 0u) continue;
                uint d3 = b3 & compat[p1 + r3]; if (d3 == 0u) continue;
                uint c1 = c0 ^ (1u << ((v1 >> 1) + sh1));

                while (d2 != 0u) {
                    uint v2 = ctz(d2); d2 &= d2 - 1u;
                    uint f3 = d3 & compat[rb2 + v2 * 24u + r3];
                    if (f3 != 0u) {
                        uint c2 = c1 ^ (1u << ((v2 >> 1) + sh2));
                        ODD_QUERY_LEAF(f3, c2, sh3, sub)
                    }
                }
            }
            total += (ulong)sub;
        }
    }
    tgSum[lid] = total;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint s = 128u; s > 0u; s >>= 1) {
        if (lid < s) tgSum[lid] += tgSum[lid + s];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lid == 0u) groupResults[gid] = tgSum[0];
}

template <typename T>
inline void queryOddFC6Impl(
    constant OddParams& P,
    device const FC6Task* tasks,
    constant uint* compat,
    constant uint* rankC0Scaled,
    constant uint* rankC1,
    device const T* table,
    device ulong* groupResults,
    uint tid, uint lid, uint gid,
    threadgroup ulong* tgSum)
{
    ulong total = 0UL;
    if (tid < P.numTasks) {
        FC6Task tk = tasks[tid];
        device const T* rowPtr = table + tk.rowOff;
        uint r0 = tk.r0, r1 = tk.r1, r2 = tk.r2, r3 = tk.r3, r4 = tk.r4, r5 = tk.r5;
        uint rb0 = r0*576u, rb1 = r1*576u, rb2 = r2*576u, rb3 = r3*576u, rb4 = r4*576u;
        uint sh0 = tk.sh0, sh1 = tk.sh1, sh2 = tk.sh2, sh3 = tk.sh3, sh4 = tk.sh4, sh5 = tk.sh5;
        uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3, a4 = tk.a4, a5 = tk.a5;
        uint baseMask = tk.baseMask;
        uint c0Full = P.c0Full, m0 = P.m0;

        while (a0 != 0u) {
            uint v0 = ctz(a0); a0 &= a0 - 1u;
            uint p0 = rb0 + v0 * 24u;
            uint b1 = a1 & compat[p0 + r1]; if (b1 == 0u) continue;
            uint b2 = a2 & compat[p0 + r2]; if (b2 == 0u) continue;
            uint b3 = a3 & compat[p0 + r3]; if (b3 == 0u) continue;
            uint b4 = a4 & compat[p0 + r4]; if (b4 == 0u) continue;
            uint b5 = a5 & compat[p0 + r5]; if (b5 == 0u) continue;
            uint c0 = baseMask ^ (1u << ((v0 >> 1) + sh0));

            while (b1 != 0u) {
                uint v1 = ctz(b1); b1 &= b1 - 1u;
                uint p1 = rb1 + v1 * 24u;
                uint d2 = b2 & compat[p1 + r2]; if (d2 == 0u) continue;
                uint d3 = b3 & compat[p1 + r3]; if (d3 == 0u) continue;
                uint d4 = b4 & compat[p1 + r4]; if (d4 == 0u) continue;
                uint d5 = b5 & compat[p1 + r5]; if (d5 == 0u) continue;
                uint c1 = c0 ^ (1u << ((v1 >> 1) + sh1));

                uint sub = 0u;
                while (d2 != 0u) {
                    uint v2 = ctz(d2); d2 &= d2 - 1u;
                    uint p2 = rb2 + v2 * 24u;
                    uint f3 = d3 & compat[p2 + r3]; if (f3 == 0u) continue;
                    uint f4 = d4 & compat[p2 + r4]; if (f4 == 0u) continue;
                    uint f5 = d5 & compat[p2 + r5]; if (f5 == 0u) continue;
                    uint c2 = c1 ^ (1u << ((v2 >> 1) + sh2));

                    while (f3 != 0u) {
                        uint v3 = ctz(f3); f3 &= f3 - 1u;
                        uint p3 = rb3 + v3 * 24u;
                        uint g4 = f4 & compat[p3 + r4]; if (g4 == 0u) continue;
                        uint g5 = f5 & compat[p3 + r5]; if (g5 == 0u) continue;
                        uint c3 = c2 ^ (1u << ((v3 >> 1) + sh3));

                        while (g4 != 0u) {
                            uint v4 = ctz(g4); g4 &= g4 - 1u;
                            uint h5 = g5 & compat[rb4 + v4 * 24u + r5];
                            if (h5 != 0u) {
                                uint c4 = c3 ^ (1u << ((v4 >> 1) + sh4));
                                ODD_QUERY_LEAF(h5, c4, sh5, sub)
                            }
                        }
                    }
                }
                total += (ulong)sub;
            }
        }
    }
    tgSum[lid] = total;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint s = 128u; s > 0u; s >>= 1) {
        if (lid < s) tgSum[lid] += tgSum[lid + s];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lid == 0u) groupResults[gid] = tgSum[0];
}

template <typename T>
inline void queryOddFC8Impl(
    constant OddParams& P,
    device const FC8Task* tasks,
    constant uint* compat,
    constant uint* rankC0Scaled,
    constant uint* rankC1,
    device const T* table,
    device ulong* groupResults,
    uint tid, uint lid, uint gid,
    threadgroup ulong* tgSum)
{
    ulong total = 0UL;
    if (tid < P.numTasks) {
        FC8Task tk = tasks[tid];
        device const T* rowPtr = table + tk.rowOff;
        uint r0 = tk.r0, r1 = tk.r1, r2 = tk.r2, r3 = tk.r3;
        uint r4 = tk.r4, r5 = tk.r5, r6 = tk.r6, r7 = tk.r7;
        uint rb0 = r0*576u, rb1 = r1*576u, rb2 = r2*576u, rb3 = r3*576u;
        uint rb4 = r4*576u, rb5 = r5*576u, rb6 = r6*576u;
        uint sh0 = tk.sh0, sh1 = tk.sh1, sh2 = tk.sh2, sh3 = tk.sh3;
        uint sh4 = tk.sh4, sh5 = tk.sh5, sh6 = tk.sh6, sh7 = tk.sh7;
        uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3;
        uint a4 = tk.a4, a5 = tk.a5, a6 = tk.a6, a7 = tk.a7;
        uint baseMask = tk.baseMask;
        uint c0Full = P.c0Full, m0 = P.m0;

        while (a0 != 0u) {
            uint v0 = ctz(a0); a0 &= a0 - 1u;
            uint p0 = rb0 + v0 * 24u;
            uint b1 = a1 & compat[p0 + r1]; if (!b1) continue;
            uint b2 = a2 & compat[p0 + r2]; if (!b2) continue;
            uint b3 = a3 & compat[p0 + r3]; if (!b3) continue;
            uint b4 = a4 & compat[p0 + r4]; if (!b4) continue;
            uint b5 = a5 & compat[p0 + r5]; if (!b5) continue;
            uint b6 = a6 & compat[p0 + r6]; if (!b6) continue;
            uint b7 = a7 & compat[p0 + r7]; if (!b7) continue;
            uint c0 = baseMask ^ (1u << ((v0 >> 1) + sh0));

            while (b1 != 0u) {
                uint v1 = ctz(b1); b1 &= b1 - 1u;
                uint p1 = rb1 + v1 * 24u;
                uint d2 = b2 & compat[p1 + r2]; if (!d2) continue;
                uint d3 = b3 & compat[p1 + r3]; if (!d3) continue;
                uint d4 = b4 & compat[p1 + r4]; if (!d4) continue;
                uint d5 = b5 & compat[p1 + r5]; if (!d5) continue;
                uint d6 = b6 & compat[p1 + r6]; if (!d6) continue;
                uint d7 = b7 & compat[p1 + r7]; if (!d7) continue;
                uint c1 = c0 ^ (1u << ((v1 >> 1) + sh1));

                while (d2 != 0u) {
                    uint v2 = ctz(d2); d2 &= d2 - 1u;
                    uint p2 = rb2 + v2 * 24u;
                    uint e3 = d3 & compat[p2 + r3]; if (!e3) continue;
                    uint e4 = d4 & compat[p2 + r4]; if (!e4) continue;
                    uint e5 = d5 & compat[p2 + r5]; if (!e5) continue;
                    uint e6 = d6 & compat[p2 + r6]; if (!e6) continue;
                    uint e7 = d7 & compat[p2 + r7]; if (!e7) continue;
                    uint c2 = c1 ^ (1u << ((v2 >> 1) + sh2));

                    uint sub = 0u;
                    while (e3 != 0u) {
                        uint v3 = ctz(e3); e3 &= e3 - 1u;
                        uint p3 = rb3 + v3 * 24u;
                        uint f4 = e4 & compat[p3 + r4]; if (!f4) continue;
                        uint f5 = e5 & compat[p3 + r5]; if (!f5) continue;
                        uint f6 = e6 & compat[p3 + r6]; if (!f6) continue;
                        uint f7 = e7 & compat[p3 + r7]; if (!f7) continue;
                        uint c3 = c2 ^ (1u << ((v3 >> 1) + sh3));

                        while (f4 != 0u) {
                            uint v4 = ctz(f4); f4 &= f4 - 1u;
                            uint p4 = rb4 + v4 * 24u;
                            uint g5 = f5 & compat[p4 + r5]; if (!g5) continue;
                            uint g6 = f6 & compat[p4 + r6]; if (!g6) continue;
                            uint g7 = f7 & compat[p4 + r7]; if (!g7) continue;
                            uint c4 = c3 ^ (1u << ((v4 >> 1) + sh4));

                            while (g5 != 0u) {
                                uint v5 = ctz(g5); g5 &= g5 - 1u;
                                uint p5 = rb5 + v5 * 24u;
                                uint h6 = g6 & compat[p5 + r6]; if (!h6) continue;
                                uint h7 = g7 & compat[p5 + r7]; if (!h7) continue;
                                uint c5 = c4 ^ (1u << ((v5 >> 1) + sh5));

                                while (h6 != 0u) {
                                    uint v6 = ctz(h6); h6 &= h6 - 1u;
                                    uint k7 = h7 & compat[rb6 + v6 * 24u + r7];
                                    if (k7 != 0u) {
                                        uint c6 = c5 ^ (1u << ((v6 >> 1) + sh6));
                                        ODD_QUERY_LEAF(k7, c6, sh7, sub)
                                    }
                                }
                            }
                        }
                    }
                    total += (ulong)sub;
                }
            }
        }
    }
    tgSum[lid] = total;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint s = 128u; s > 0u; s >>= 1) {
        if (lid < s) tgSum[lid] += tgSum[lid + s];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lid == 0u) groupResults[gid] = tgSum[0];
}

template <typename T>
inline void queryOddDeepImpl(
    constant OddParams& P,
    device const DeepTask* tasks,
    constant uint* compat,
    constant uint* rankC0Scaled,
    constant uint* rankC1,
    device const T* table,
    device ulong* groupResults,
    uint tid, uint lid, uint gid,
    threadgroup ulong* tgSum)
{
    ulong total = 0UL;
    if (tid < P.numTasks) {
        DeepTask tk = tasks[tid];
        device const T* rowPtr = table + tk.rowOff;
        uint c0Full = P.c0Full, m0 = P.m0;
        uint rem = tk.rem;

        uint stAv[8][12];
        uchar stR[8][12];
        uchar stSh[8][12];
        uint stMask[8];
        uint stCur[8];
        uchar stRem[8];
        uchar stRow[8];
        uchar stRowSh[8];

        int sp = 0;
        {
            uint best = 0u, bestPc = popcount(tk.av[0]);
            for (uint i = 1u; i < rem; i++) {
                uint c = popcount(tk.av[i]);
                if (c < bestPc) { bestPc = c; best = i; if (c <= 1u) break; }
            }
            stCur[0] = tk.av[best];
            stRow[0] = tk.r[best];
            stRowSh[0] = tk.sh[best];
            stMask[0] = tk.baseMask;
            stRem[0] = (uchar)(rem - 1u);
            uint p = 0u;
            for (uint i = 0u; i < rem; i++) if (i != best) { stAv[0][p] = tk.av[i]; stR[0][p] = tk.r[i]; stSh[0][p] = tk.sh[i]; p++; }
        }

        while (sp >= 0) {
            uint cur = stCur[sp];
            if (cur == 0u) { sp--; continue; }
            uint v = ctz(cur);
            stCur[sp] = cur & (cur - 1u);

            uint nrem = stRem[sp];
            uint nextMask = stMask[sp] ^ (1u << ((v >> 1) + (uint)stRowSh[sp]));
            uint pBase = (uint)stRow[sp] * 576u + v * 24u;

            if (nrem == 4u) {
                uint a0 = stAv[sp][0] & compat[pBase + stR[sp][0]]; if (!a0) continue;
                uint a1 = stAv[sp][1] & compat[pBase + stR[sp][1]]; if (!a1) continue;
                uint a2 = stAv[sp][2] & compat[pBase + stR[sp][2]]; if (!a2) continue;
                uint a3 = stAv[sp][3] & compat[pBase + stR[sp][3]]; if (!a3) continue;
                uint r0 = stR[sp][0], r1 = stR[sp][1], r2 = stR[sp][2], r3 = stR[sp][3];
                uint sh0 = stSh[sp][0], sh1 = stSh[sp][1], sh2 = stSh[sp][2], sh3 = stSh[sp][3];
                uint rb0 = r0 * 576u, rb1 = r1 * 576u, rb2 = r2 * 576u;
                uint sub = 0u;
                while (a0 != 0u) {
                    uint v0 = ctz(a0); a0 &= a0 - 1u;
                    uint q0 = rb0 + v0 * 24u;
                    uint b1 = a1 & compat[q0 + r1]; if (!b1) continue;
                    uint b2 = a2 & compat[q0 + r2]; if (!b2) continue;
                    uint b3 = a3 & compat[q0 + r3]; if (!b3) continue;
                    uint c0 = nextMask ^ (1u << ((v0 >> 1) + sh0));
                    while (b1 != 0u) {
                        uint v1 = ctz(b1); b1 &= b1 - 1u;
                        uint q1 = rb1 + v1 * 24u;
                        uint d2 = b2 & compat[q1 + r2]; if (!d2) continue;
                        uint d3 = b3 & compat[q1 + r3]; if (!d3) continue;
                        uint c1 = c0 ^ (1u << ((v1 >> 1) + sh1));
                        while (d2 != 0u) {
                            uint v2 = ctz(d2); d2 &= d2 - 1u;
                            uint f3 = d3 & compat[rb2 + v2 * 24u + r3];
                            if (f3 != 0u) {
                                uint c2 = c1 ^ (1u << ((v2 >> 1) + sh2));
                                ODD_QUERY_LEAF(f3, c2, sh3, sub)
                            }
                        }
                    }
                }
                total += (ulong)sub;
                continue;
            }

            uint nextAv[12];
            uint best = 0u, bestPc = 32u;
            bool ok = true;
            for (uint i = 0u; i < nrem; i++) {
                uint na = stAv[sp][i] & compat[pBase + stR[sp][i]];
                if (na == 0u) { ok = false; break; }
                nextAv[i] = na;
                uint pc = popcount(na);
                if (pc < bestPc) { bestPc = pc; best = i; }
            }
            if (!ok) continue;

            int nsp = sp + 1;
            stCur[nsp] = nextAv[best];
            stRow[nsp] = stR[sp][best];
            stRowSh[nsp] = stSh[sp][best];
            stMask[nsp] = nextMask;
            stRem[nsp] = (uchar)(nrem - 1u);
            uint p = 0u;
            for (uint i = 0u; i < nrem; i++) if (i != best) { stAv[nsp][p] = nextAv[i]; stR[nsp][p] = stR[sp][i]; stSh[nsp][p] = stSh[sp][i]; p++; }
            sp = nsp;
        }
    }
    tgSum[lid] = total;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint s = 128u; s > 0u; s >>= 1) {
        if (lid < s) tgSum[lid] += tgSum[lid + s];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lid == 0u) groupResults[gid] = tgSum[0];
}

#define DECL_ODD_Q(NAME, TASK, IMPL, T) \
kernel void NAME( \
    constant OddParams& P [[buffer(0)]], \
    device const TASK* tasks [[buffer(1)]], \
    constant uint* compat [[buffer(2)]], \
    constant uint* rankC0Scaled [[buffer(3)]], \
    constant uint* rankC1 [[buffer(4)]], \
    device const T* table [[buffer(5)]], \
    device ulong* groupResults [[buffer(6)]], \
    uint tid [[thread_position_in_grid]], \
    uint lid [[thread_position_in_threadgroup]], \
    uint gid [[threadgroup_position_in_grid]]) { \
    threadgroup ulong tgSum[256]; \
    IMPL<T>(P, tasks, compat, rankC0Scaled, rankC1, table, groupResults, tid, lid, gid, tgSum); \
}

DECL_ODD_Q(queryOddFC4_u8,  FC4Task, queryOddFC4Impl, uchar)
DECL_ODD_Q(queryOddFC4_u16, FC4Task, queryOddFC4Impl, ushort)
DECL_ODD_Q(queryOddFC4_u32, FC4Task, queryOddFC4Impl, uint)
DECL_ODD_Q(queryOddFC6_u8,  FC6Task, queryOddFC6Impl, uchar)
DECL_ODD_Q(queryOddFC6_u16, FC6Task, queryOddFC6Impl, ushort)
DECL_ODD_Q(queryOddFC6_u32, FC6Task, queryOddFC6Impl, uint)
DECL_ODD_Q(queryOddFC8_u8,  FC8Task, queryOddFC8Impl, uchar)
DECL_ODD_Q(queryOddFC8_u16, FC8Task, queryOddFC8Impl, ushort)
DECL_ODD_Q(queryOddFC8_u32, FC8Task, queryOddFC8Impl, uint)
DECL_ODD_Q(queryOddDeep_u8,  DeepTask, queryOddDeepImpl, uchar)
DECL_ODD_Q(queryOddDeep_u16, DeepTask, queryOddDeepImpl, ushort)
DECL_ODD_Q(queryOddDeep_u32, DeepTask, queryOddDeepImpl, uint)
)METAL";

struct MetalCtx {
    id<MTLDevice> dev;
    id<MTLCommandQueue> queue;
    id<MTLComputePipelineState> psoCompact;
    id<MTLComputePipelineState> psoBuildEven4, psoBuildEven6, psoBuildEven8, psoBuildEvenDeep;
    id<MTLComputePipelineState> psoQueryEven4[3], psoQueryEven6[3], psoQueryEven8[3];
    id<MTLComputePipelineState> psoBuildOdd4, psoBuildOdd6, psoBuildOdd8, psoBuildOddDeep;
    id<MTLComputePipelineState> psoQueryOdd4[3], psoQueryOdd6[3], psoQueryOdd8[3], psoQueryOddDeep[3];

    id<MTLBuffer> table32Buf = nil; size_t table32Cap = 0;
    id<MTLBuffer> table16Buf = nil; size_t table16Cap = 0;
    id<MTLBuffer> table8Buf = nil;  size_t table8Cap = 0;
    id<MTLBuffer> taskBuf = nil;    size_t taskCap = 0;
    id<MTLBuffer> resBuf = nil;     size_t resCap = 0;
    id<MTLBuffer> maxValBuf = nil;

    id<MTLComputePipelineState> makePSO(id<MTLLibrary> lib, const char* name) {
        NSError* err = nil;
        id<MTLFunction> fn = [lib newFunctionWithName:[NSString stringWithUTF8String:name]];
        if (!fn) { cerr << "Missing kernel: " << name << endl; exit(1); }
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
        if (!pso) { cerr << "PSO error for " << name << ": " << [[err localizedDescription] UTF8String] << endl; exit(1); }
        return pso;
    }

    MetalCtx() {
        dev = MTLCreateSystemDefaultDevice();
        if (!dev) { cerr << "No Metal device!" << endl; exit(1); }
        queue = [dev newCommandQueue];
        NSError* err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:[NSString stringWithUTF8String:kMetalSource] options:nil error:&err];
        if (!lib) { cerr << "Metal compile error: " << [[err localizedDescription] UTF8String] << endl; exit(1); }

        psoCompact = makePSO(lib, "compactAndMax");
        psoBuildEven4 = makePSO(lib, "buildEvenFC4");
        psoBuildEven6 = makePSO(lib, "buildEvenFC6");
        psoBuildEven8 = makePSO(lib, "buildEvenFC8");
        psoBuildEvenDeep = makePSO(lib, "buildEvenDeep");
        psoQueryEven4[0] = makePSO(lib, "queryEvenFC4_u8");
        psoQueryEven4[1] = makePSO(lib, "queryEvenFC4_u16");
        psoQueryEven4[2] = makePSO(lib, "queryEvenFC4_u32");
        psoQueryEven6[0] = makePSO(lib, "queryEvenFC6_u8");
        psoQueryEven6[1] = makePSO(lib, "queryEvenFC6_u16");
        psoQueryEven6[2] = makePSO(lib, "queryEvenFC6_u32");
        psoQueryEven8[0] = makePSO(lib, "queryEvenFC8_u8");
        psoQueryEven8[1] = makePSO(lib, "queryEvenFC8_u16");
        psoQueryEven8[2] = makePSO(lib, "queryEvenFC8_u32");

        psoBuildOdd4 = makePSO(lib, "buildOddFC4");
        psoBuildOdd6 = makePSO(lib, "buildOddFC6");
        psoBuildOdd8 = makePSO(lib, "buildOddFC8");
        psoBuildOddDeep = makePSO(lib, "buildOddDeep");
        psoQueryOdd4[0] = makePSO(lib, "queryOddFC4_u8");
        psoQueryOdd4[1] = makePSO(lib, "queryOddFC4_u16");
        psoQueryOdd4[2] = makePSO(lib, "queryOddFC4_u32");
        psoQueryOdd6[0] = makePSO(lib, "queryOddFC6_u8");
        psoQueryOdd6[1] = makePSO(lib, "queryOddFC6_u16");
        psoQueryOdd6[2] = makePSO(lib, "queryOddFC6_u32");
        psoQueryOdd8[0] = makePSO(lib, "queryOddFC8_u8");
        psoQueryOdd8[1] = makePSO(lib, "queryOddFC8_u16");
        psoQueryOdd8[2] = makePSO(lib, "queryOddFC8_u32");
        psoQueryOddDeep[0] = makePSO(lib, "queryOddDeep_u8");
        psoQueryOddDeep[1] = makePSO(lib, "queryOddDeep_u16");
        psoQueryOddDeep[2] = makePSO(lib, "queryOddDeep_u32");

        maxValBuf = [dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
    }

    void ensureBuf(__strong id<MTLBuffer>& buf, size_t& cap, size_t need) {
        if (need <= cap && buf != nil) return;
        size_t nc = max(need, max(cap * 2, (size_t)4096));
        buf = [dev newBufferWithLength:nc options:MTLResourceStorageModeShared];
        cap = nc;
    }

    void ensureTables(size_t elems) {
        ensureBuf(table32Buf, table32Cap, elems * 4);
        ensureBuf(table16Buf, table16Cap, elems * 2);
        ensureBuf(table8Buf, table8Cap, elems);
    }
};

template <typename TaskT, int K, bool IS_ODD>
static inline void genTasksCPU(int rem, const int* rList, const uint32_t* av, const uint8_t* shList,
                               uint32_t baseMask, uint32_t rowOff, const uint32_t* compat,
                               vector<TaskT>& out) {
    if (rem == K) {
        int idx[K]; int pc[K];
        for (int i = 0; i < K; i++) { idx[i] = i; pc[i] = __builtin_popcount(av[i]); }
        for (int i = 1; i < K; i++) {
            int k = idx[i], pk = pc[i], j = i - 1;
            while (j >= 0 && pc[j] > pk) { idx[j + 1] = idx[j]; pc[j + 1] = pc[j]; j--; }
            idx[j + 1] = k; pc[j + 1] = pk;
        }
        TaskT tk{};
        tk.rowOff = rowOff;
        tk.baseMask = baseMask;
        if constexpr (K == 4) {
            tk.a0 = av[idx[0]]; tk.a1 = av[idx[1]]; tk.a2 = av[idx[2]]; tk.a3 = av[idx[3]];
            tk.r0 = rList[idx[0]]; tk.r1 = rList[idx[1]]; tk.r2 = rList[idx[2]]; tk.r3 = rList[idx[3]];
            tk.sh0 = shList[idx[0]]; tk.sh1 = shList[idx[1]]; tk.sh2 = shList[idx[2]]; tk.sh3 = shList[idx[3]];
        } else if constexpr (K == 6) {
            tk.a0 = av[idx[0]]; tk.a1 = av[idx[1]]; tk.a2 = av[idx[2]];
            tk.a3 = av[idx[3]]; tk.a4 = av[idx[4]]; tk.a5 = av[idx[5]];
            tk.r0 = rList[idx[0]]; tk.r1 = rList[idx[1]]; tk.r2 = rList[idx[2]];
            tk.r3 = rList[idx[3]]; tk.r4 = rList[idx[4]]; tk.r5 = rList[idx[5]];
            tk.sh0 = shList[idx[0]]; tk.sh1 = shList[idx[1]]; tk.sh2 = shList[idx[2]];
            tk.sh3 = shList[idx[3]]; tk.sh4 = shList[idx[4]]; tk.sh5 = shList[idx[5]];
        } else {
            tk.a0 = av[idx[0]]; tk.a1 = av[idx[1]]; tk.a2 = av[idx[2]]; tk.a3 = av[idx[3]];
            tk.a4 = av[idx[4]]; tk.a5 = av[idx[5]]; tk.a6 = av[idx[6]]; tk.a7 = av[idx[7]];
            tk.r0 = rList[idx[0]]; tk.r1 = rList[idx[1]]; tk.r2 = rList[idx[2]]; tk.r3 = rList[idx[3]];
            tk.r4 = rList[idx[4]]; tk.r5 = rList[idx[5]]; tk.r6 = rList[idx[6]]; tk.r7 = rList[idx[7]];
            tk.sh0 = shList[idx[0]]; tk.sh1 = shList[idx[1]]; tk.sh2 = shList[idx[2]]; tk.sh3 = shList[idx[3]];
            tk.sh4 = shList[idx[4]]; tk.sh5 = shList[idx[5]]; tk.sh6 = shList[idx[6]]; tk.sh7 = shList[idx[7]];
        }
        out.push_back(tk);
        return;
    }
    int best = 0, bestPc = __builtin_popcount(av[0]);
    for (int i = 1; i < rem; i++) {
        int c = __builtin_popcount(av[i]);
        if (c < bestPc) { bestPc = c; best = i; if (c <= 1) break; }
    }
    int r = rList[best];
    uint32_t a = av[best];
    uint8_t sh = shList[best];
    int nextR[24]; uint32_t remAv[24]; uint8_t nextSh[24]; int p = 0;
    for (int i = 0; i < rem; i++) if (i != best) { nextR[p] = rList[i]; remAv[p] = av[i]; nextSh[p] = shList[i]; p++; }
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
        if (ok) {
            uint32_t nb = IS_ODD ? (baseMask ^ (1u << ((v >> 1) + sh))) : (baseMask ^ (1u << v));
            genTasksCPU<TaskT, K, IS_ODD>(nrem, nextR, nextAv, nextSh, nb, rowOff, compat, out);
        }
    }
}

template <bool IS_ODD>
static inline void genDeepTasksCPU(int rem, int expandLeft, const int* rList, const uint32_t* av, const uint8_t* shList,
                                   uint32_t baseMask, uint32_t rowOff, const uint32_t* compat,
                                   vector<DeepTask>& out) {
    if (expandLeft == 0 || rem <= 4) {
        DeepTask tk{};
        tk.rowOff = rowOff;
        tk.baseMask = baseMask;
        tk.rem = (uint32_t)rem;
        for (int i = 0; i < rem; i++) { tk.av[i] = av[i]; tk.r[i] = (uint8_t)rList[i]; tk.sh[i] = shList[i]; }
        out.push_back(tk);
        return;
    }
    int best = 0, bestPc = __builtin_popcount(av[0]);
    for (int i = 1; i < rem; i++) {
        int c = __builtin_popcount(av[i]);
        if (c < bestPc) { bestPc = c; best = i; if (c <= 1) break; }
    }
    int r = rList[best];
    uint32_t a = av[best];
    uint8_t sh = shList[best];
    int nextR[24]; uint32_t remAv[24]; uint8_t nextSh[24]; int p = 0;
    for (int i = 0; i < rem; i++) if (i != best) { nextR[p] = rList[i]; remAv[p] = av[i]; nextSh[p] = shList[i]; p++; }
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
        if (ok) {
            uint32_t nb = IS_ODD ? (baseMask ^ (1u << ((v >> 1) + sh))) : (baseMask ^ (1u << v));
            genDeepTasksCPU<IS_ODD>(nrem, expandLeft - 1, nextR, nextAv, nextSh, nb, rowOff, compat, out);
        }
    }
}

// ============================================================
// EVEN n = 2m Metal Solver
// ============================================================
struct EvenMetalSolver {
    MetalCtx& ctx;
    int n, m, numThreads;
    uint32_t fullMask;
    uint32_t compat[24 * 24 * 24];
    uint32_t initAvail[24];
    vector<uint32_t> rankOfMask;
    id<MTLBuffer> compatBuf, rankBuf;

    EvenMetalSolver(MetalCtx& c, int n_, int th) : ctx(c), n(n_), m(n_ / 2), numThreads(th) {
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
        rankOfMask.assign(1u << m, 0);
        compatBuf = [ctx.dev newBufferWithBytes:compat length:sizeof(compat) options:MTLResourceStorageModeShared];
        rankBuf = [ctx.dev newBufferWithLength:rankOfMask.size() * 4 options:MTLResourceStorageModeShared];
    }

    void cpuBuildSmall(int rem, const int* rList, const uint32_t* av, uint32_t colMask, uint32_t* rowPtr) const {
        if (rem == 0) { rowPtr[rankOfMask[colMask]]++; return; }
        int r = rList[0]; uint32_t a = av[0]; uint32_t nextAv[4];
        while (a) {
            int j = __builtin_ctz(a); a &= a - 1u;
            const uint32_t* cp = compat + r * 576 + j * 24;
            bool ok = true;
            for (int i = 1; i < rem; i++) {
                uint32_t na = av[i] & cp[rList[i]];
                if (!na) { ok = false; break; }
                nextAv[i - 1] = na;
            }
            if (ok) cpuBuildSmall(rem - 1, rList + 1, nextAv, colMask ^ (1u << j), rowPtr);
        }
    }

    uint64_t cpuQuerySmall(int rem, const int* rList, const uint32_t* av, uint32_t compMask, const uint32_t* rowPtr) const {
        if (rem == 0) return rowPtr[rankOfMask[compMask]];
        int r = rList[0]; uint32_t a = av[0]; uint32_t nextAv[4]; uint64_t sum = 0;
        while (a) {
            int j = __builtin_ctz(a); a &= a - 1u;
            const uint32_t* cp = compat + r * 576 + j * 24;
            bool ok = true;
            for (int i = 1; i < rem; i++) {
                uint32_t na = av[i] & cp[rList[i]];
                if (!na) { ok = false; break; }
                nextAv[i - 1] = na;
            }
            if (ok) sum += cpuQuerySmall(rem - 1, rList + 1, nextAv, compMask ^ (1u << j), rowPtr);
        }
        return sum;
    }

    template <typename TaskT>
    void dispatchBuildVecs(const vector<vector<TaskT>>& tTasks, id<MTLComputePipelineState> pso, size_t& totalOut) {
        const size_t CHUNK = 2000000;
        ctx.ensureBuf(ctx.taskBuf, ctx.taskCap, CHUNK * sizeof(TaskT));
        TaskT* dst = (TaskT*)[ctx.taskBuf contents];
        size_t cur = 0;
        auto flush = [&]() {
            if (cur == 0) return;
            uint32_t cnt = (uint32_t)cur;
            @autoreleasepool {
                id<MTLCommandBuffer> cb = [ctx.queue commandBuffer];
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                [enc setComputePipelineState:pso];
                [enc setBytes:&cnt length:4 atIndex:0];
                [enc setBuffer:ctx.taskBuf offset:0 atIndex:1];
                [enc setBuffer:compatBuf offset:0 atIndex:2];
                [enc setBuffer:rankBuf offset:0 atIndex:3];
                [enc setBuffer:ctx.table32Buf offset:0 atIndex:4];
                [enc dispatchThreads:MTLSizeMake((cnt + 255) & ~255u, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                [enc endEncoding];
                [cb commit];
                [cb waitUntilCompleted];
            }
            cur = 0;
        };
        for (const auto& v : tTasks) {
            totalOut += v.size();
            size_t pos = 0;
            while (pos < v.size()) {
                size_t take = min(CHUNK - cur, v.size() - pos);
                memcpy(dst + cur, v.data() + pos, take * sizeof(TaskT));
                cur += take; pos += take;
                if (cur == CHUNK) flush();
            }
        }
        flush();
    }

    template <typename TaskT>
    uint64_t dispatchQueryVecs(const vector<vector<TaskT>>& tTasks, id<MTLComputePipelineState> pso, id<MTLBuffer> tblBuf, size_t& totalOut) {
        const size_t CHUNK = 2000000;
        ctx.ensureBuf(ctx.taskBuf, ctx.taskCap, CHUNK * sizeof(TaskT));
        ctx.ensureBuf(ctx.resBuf, ctx.resCap, ((CHUNK + 255) / 256) * sizeof(uint64_t));
        TaskT* dst = (TaskT*)[ctx.taskBuf contents];
        size_t cur = 0;
        uint64_t sum = 0;
        auto flush = [&]() {
            if (cur == 0) return;
            uint32_t cnt = (uint32_t)cur;
            uint32_t numGroups = (cnt + 255) / 256;
            @autoreleasepool {
                id<MTLCommandBuffer> cb = [ctx.queue commandBuffer];
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                [enc setComputePipelineState:pso];
                [enc setBytes:&cnt length:4 atIndex:0];
                [enc setBuffer:ctx.taskBuf offset:0 atIndex:1];
                [enc setBuffer:compatBuf offset:0 atIndex:2];
                [enc setBuffer:rankBuf offset:0 atIndex:3];
                [enc setBuffer:tblBuf offset:0 atIndex:4];
                [enc setBuffer:ctx.resBuf offset:0 atIndex:5];
                [enc dispatchThreads:MTLSizeMake(numGroups * 256, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                [enc endEncoding];
                [cb commit];
                [cb waitUntilCompleted];
            }
            const uint64_t* res = (const uint64_t*)[ctx.resBuf contents];
            for (uint32_t g = 0; g < numGroups; g++) sum += res[g];
            cur = 0;
        };
        for (const auto& v : tTasks) {
            totalOut += v.size();
            size_t pos = 0;
            while (pos < v.size()) {
                size_t take = min(CHUNK - cur, v.size() - pos);
                memcpy(dst + cur, v.data() + pos, take * sizeof(TaskT));
                cur += take; pos += take;
                if (cur == CHUNK) flush();
            }
        }
        flush();
        return sum;
    }

    uint64_t solve(bool verbose = false) {
        uint64_t grandTotal = 0;
        for (int k = 1; k <= m / 2; k++) {
            auto tk0 = chrono::steady_clock::now();
            bool halfSym = (2 * k == m);
            int bK = halfSym ? k : (m - k);
            int qK = k;

            vector<uint32_t> bMasks, workMasks;
            for (uint32_t mask = 0; mask <= fullMask; mask++) {
                if (__builtin_popcount(mask) == bK) {
                    rankOfMask[mask] = (uint32_t)bMasks.size();
                    bMasks.push_back(mask);
                }
            }
            memcpy([rankBuf contents], rankOfMask.data(), rankOfMask.size() * 4);

            for (uint32_t mask : bMasks) {
                if (halfSym && (mask & 1u)) continue;
                workMasks.push_back(mask);
            }
            uint32_t numCols = (uint32_t)bMasks.size();

            size_t targetElems = 3000000;
            size_t batchRows = max((size_t)1, min(workMasks.size(), targetElems / max((uint32_t)1, numCols)));
            ctx.ensureTables(batchRows * numCols);

            uint64_t kSum = 0;
            double tBC = 0, tBG = 0, tQC = 0, tQG = 0;
            size_t nBT = 0, nQT = 0;
            uint32_t kMaxVal = 0;

            for (size_t bStart = 0; bStart < workMasks.size(); bStart += batchRows) {
                size_t bCnt = min(batchRows, workMasks.size() - bStart);
                uint32_t totalElems = (uint32_t)(bCnt * numCols);
                memset([ctx.table32Buf contents], 0, totalElems * 4);

                auto tb0 = chrono::steady_clock::now();
                // 1. BUILD (size bK): <4 CPU, 4..7 FC4, 8..10 FC6, >=11 Deep
                if (bK < 4) {
                    uint32_t* tbl = (uint32_t*)[ctx.table32Buf contents];
                    for (size_t i = 0; i < bCnt; i++) {
                        uint32_t rMask = workMasks[bStart + i];
                        int rList[24]; uint32_t av[24]; int nr = 0;
                        for (int r = 0; r < m; r++) if (rMask & (1u << r)) { rList[nr] = r; av[nr] = initAvail[r]; nr++; }
                        cpuBuildSmall(nr, rList, av, 0, tbl + i * numCols);
                    }
                    tBC += chrono::duration<double>(chrono::steady_clock::now() - tb0).count();
                } else if (bK >= 12) {
                    int expLvl = max(3, bK - 11);
                    vector<vector<DeepTask>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24] = {0};
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            uint32_t rMask = workMasks[bStart + i];
                            int nr = 0;
                            for (int r = 0; r < m; r++) if (rMask & (1u << r)) { rList[nr] = r; av[nr] = initAvail[r]; nr++; }
                            genDeepTasksCPU<false>(nr, expLvl, rList, av, sh, 0, (uint32_t)(i * numCols), compat, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tb1 = chrono::steady_clock::now();
                    tBC += chrono::duration<double>(tb1 - tb0).count();
                    dispatchBuildVecs(tTasks, ctx.psoBuildEvenDeep, nBT);
                    tBG += chrono::duration<double>(chrono::steady_clock::now() - tb1).count();
                } else if (bK == 11) {
                    vector<vector<FC8Task>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24] = {0};
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            uint32_t rMask = workMasks[bStart + i];
                            int nr = 0;
                            for (int r = 0; r < m; r++) if (rMask & (1u << r)) { rList[nr] = r; av[nr] = initAvail[r]; nr++; }
                            genTasksCPU<FC8Task, 8, false>(nr, rList, av, sh, 0, (uint32_t)(i * numCols), compat, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tb1 = chrono::steady_clock::now();
                    tBC += chrono::duration<double>(tb1 - tb0).count();
                    dispatchBuildVecs(tTasks, ctx.psoBuildEven8, nBT);
                    tBG += chrono::duration<double>(chrono::steady_clock::now() - tb1).count();
                } else if (bK >= 8) {
                    vector<vector<FC6Task>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24] = {0};
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            uint32_t rMask = workMasks[bStart + i];
                            int nr = 0;
                            for (int r = 0; r < m; r++) if (rMask & (1u << r)) { rList[nr] = r; av[nr] = initAvail[r]; nr++; }
                            genTasksCPU<FC6Task, 6, false>(nr, rList, av, sh, 0, (uint32_t)(i * numCols), compat, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tb1 = chrono::steady_clock::now();
                    tBC += chrono::duration<double>(tb1 - tb0).count();
                    dispatchBuildVecs(tTasks, ctx.psoBuildEven6, nBT);
                    tBG += chrono::duration<double>(chrono::steady_clock::now() - tb1).count();
                } else {
                    vector<vector<FC4Task>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24] = {0};
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            uint32_t rMask = workMasks[bStart + i];
                            int nr = 0;
                            for (int r = 0; r < m; r++) if (rMask & (1u << r)) { rList[nr] = r; av[nr] = initAvail[r]; nr++; }
                            genTasksCPU<FC4Task, 4, false>(nr, rList, av, sh, 0, (uint32_t)(i * numCols), compat, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tb1 = chrono::steady_clock::now();
                    tBC += chrono::duration<double>(tb1 - tb0).count();
                    dispatchBuildVecs(tTasks, ctx.psoBuildEven4, nBT);
                    tBG += chrono::duration<double>(chrono::steady_clock::now() - tb1).count();
                }

                // Check non-zero rows
                const uint32_t* t32 = (const uint32_t*)[ctx.table32Buf contents];
                vector<uint8_t> rowNonZero(bCnt, 0);
                bool anyNZ = false;
                for (size_t i = 0; i < bCnt; i++) {
                    const uint32_t* p = t32 + i * numCols;
                    for (uint32_t c = 0; c < numCols; c++) {
                        if (p[c]) { rowNonZero[i] = 1; anyNZ = true; break; }
                    }
                }
                if (!anyNZ) continue;

                // 2. COMPACT & MAX
                uint32_t* maxPtr = (uint32_t*)[ctx.maxValBuf contents];
                *maxPtr = 0;
                @autoreleasepool {
                    id<MTLCommandBuffer> cb = [ctx.queue commandBuffer];
                    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                    [enc setComputePipelineState:ctx.psoCompact];
                    [enc setBuffer:ctx.table32Buf offset:0 atIndex:0];
                    [enc setBuffer:ctx.table16Buf offset:0 atIndex:1];
                    [enc setBuffer:ctx.table8Buf offset:0 atIndex:2];
                    [enc setBuffer:ctx.maxValBuf offset:0 atIndex:3];
                    [enc setBytes:&totalElems length:4 atIndex:4];
                    [enc dispatchThreads:MTLSizeMake((totalElems + 255) & ~255u, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                    [enc endEncoding];
                    [cb commit];
                    [cb waitUntilCompleted];
                }
                uint32_t mv = *maxPtr;
                if (mv > kMaxVal) kMaxVal = mv;
                int tblMode = (mv <= 255) ? 0 : ((mv <= 65535) ? 1 : 2);
                id<MTLBuffer> tblBuf = (tblMode == 0) ? ctx.table8Buf : ((tblMode == 1) ? ctx.table16Buf : ctx.table32Buf);

                // 3. QUERY (size qK <= m/2 <= 11): <4 CPU, 4..7 FC4, >=8 FC6
                auto tq0 = chrono::steady_clock::now();
                if (qK < 4) {
                    for (size_t i = 0; i < bCnt; i++) {
                        if (!rowNonZero[i]) continue;
                        uint32_t qMask = fullMask ^ workMasks[bStart + i];
                        int rList[24]; uint32_t av[24]; int nr = 0;
                        for (int r = 0; r < m; r++) if (qMask & (1u << r)) { rList[nr] = r; av[nr] = initAvail[r]; nr++; }
                        kSum += cpuQuerySmall(nr, rList, av, fullMask, t32 + i * numCols);
                    }
                    tQC += chrono::duration<double>(chrono::steady_clock::now() - tq0).count();
                } else if (qK >= 8) {
                    vector<vector<FC6Task>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24] = {0};
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            if (!rowNonZero[i]) continue;
                            uint32_t qMask = fullMask ^ workMasks[bStart + i];
                            int nr = 0;
                            for (int r = 0; r < m; r++) if (qMask & (1u << r)) { rList[nr] = r; av[nr] = initAvail[r]; nr++; }
                            genTasksCPU<FC6Task, 6, false>(nr, rList, av, sh, fullMask, (uint32_t)(i * numCols), compat, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tq1 = chrono::steady_clock::now();
                    tQC += chrono::duration<double>(tq1 - tq0).count();
                    kSum += dispatchQueryVecs(tTasks, ctx.psoQueryEven6[tblMode], tblBuf, nQT);
                    tQG += chrono::duration<double>(chrono::steady_clock::now() - tq1).count();
                } else {
                    vector<vector<FC4Task>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24] = {0};
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            if (!rowNonZero[i]) continue;
                            uint32_t qMask = fullMask ^ workMasks[bStart + i];
                            int nr = 0;
                            for (int r = 0; r < m; r++) if (qMask & (1u << r)) { rList[nr] = r; av[nr] = initAvail[r]; nr++; }
                            genTasksCPU<FC4Task, 4, false>(nr, rList, av, sh, fullMask, (uint32_t)(i * numCols), compat, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tq1 = chrono::steady_clock::now();
                    tQC += chrono::duration<double>(tq1 - tq0).count();
                    kSum += dispatchQueryVecs(tTasks, ctx.psoQueryEven4[tblMode], tblBuf, nQT);
                    tQG += chrono::duration<double>(chrono::steady_clock::now() - tq1).count();
                }
            }
            kSum *= 2;
            grandTotal += kSum;
            if (verbose) {
                double sec = chrono::duration<double>(chrono::steady_clock::now() - tk0).count();
                cout << "  [EVEN n=" << n << "] k=" << setw(2) << k << " (bK=" << setw(2) << bK << ",qK=" << setw(2) << qK
                     << ") rows=" << setw(6) << workMasks.size() << " bT=" << setw(8) << nBT << " qT=" << setw(8) << nQT
                     << " maxV=" << setw(5) << kMaxVal
                     << " [bC=" << fixed << setprecision(2) << tBC << " bG=" << tBG << " qC=" << tQC << " qG=" << tQG << "] tot=" << sec << "s" << endl;
            }
        }
        return grandTotal;
    }
};

// ============================================================
// ODD n = 2m + 1 Metal Solver
// ============================================================
struct OddMetalSolver {
    MetalCtx& ctx;
    int n, m, m0, m1, numThreads;
    uint32_t c0Full, c1Full, fullPack;
    uint32_t compatB[24 * 24 * 24], compatW[24 * 24 * 24];
    uint32_t initB[24], initW[24];
    vector<uint32_t> rankC0Scaled, rankC1;
    id<MTLBuffer> compatBBuf, compatWBuf, rankC0Buf, rankC1Buf;

    OddMetalSolver(MetalCtx& c, int n_, int th) : ctx(c), n(n_), m(n_ / 2), m0((m + 1) / 2), m1(m / 2), numThreads(th) {
        c0Full = (1u << m0) - 1u;
        c1Full = (1u << m1) - 1u;
        fullPack = (1u << m) - 1u;
        buildCompat(false, compatB, initB);
        buildCompat(true, compatW, initW);
        rankC0Scaled.assign(1u << m0, 0);
        rankC1.assign(1u << m1, 0);
        compatBBuf = [ctx.dev newBufferWithBytes:compatB length:sizeof(compatB) options:MTLResourceStorageModeShared];
        compatWBuf = [ctx.dev newBufferWithBytes:compatW length:sizeof(compatW) options:MTLResourceStorageModeShared];
        rankC0Buf = [ctx.dev newBufferWithLength:rankC0Scaled.size() * 4 options:MTLResourceStorageModeShared];
        rankC1Buf = [ctx.dev newBufferWithLength:rankC1.size() * 4 options:MTLResourceStorageModeShared];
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
                        if (jVal[r2][v2] != j1 && dVal[r2][v2] != d1 && aVal[r2][v2] != a1) mask |= (1u << v2);
                    }
                    compat[r1 * 576 + v1 * 24 + r2] = mask;
                }
            }
        }
    }

    void cpuBuildSmall(int rem, const int* rList, const uint32_t* av, const uint8_t* sh, uint32_t colMask, uint32_t* rowPtr) const {
        if (rem == 0) {
            rowPtr[rankC0Scaled[colMask & c0Full] + rankC1[colMask >> m0]]++;
            return;
        }
        int r = rList[0]; uint32_t a = av[0]; uint32_t nextAv[4];
        while (a) {
            int v = __builtin_ctz(a); a &= a - 1u;
            const uint32_t* cp = compatB + r * 576 + v * 24;
            bool ok = true;
            for (int i = 1; i < rem; i++) {
                uint32_t na = av[i] & cp[rList[i]];
                if (!na) { ok = false; break; }
                nextAv[i - 1] = na;
            }
            if (ok) cpuBuildSmall(rem - 1, rList + 1, nextAv, sh + 1, colMask ^ (1u << ((v >> 1) + sh[0])), rowPtr);
        }
    }

    uint64_t cpuQuerySmall(int rem, const int* rList, const uint32_t* av, const uint8_t* sh, uint32_t compMask, const uint32_t* rowPtr) const {
        if (rem == 0) return rowPtr[rankC0Scaled[compMask & c0Full] + rankC1[compMask >> m0]];
        int r = rList[0]; uint32_t a = av[0]; uint32_t nextAv[4]; uint64_t sum = 0;
        while (a) {
            int v = __builtin_ctz(a); a &= a - 1u;
            const uint32_t* cp = compatW + r * 576 + v * 24;
            bool ok = true;
            for (int i = 1; i < rem; i++) {
                uint32_t na = av[i] & cp[rList[i]];
                if (!na) { ok = false; break; }
                nextAv[i - 1] = na;
            }
            if (ok) sum += cpuQuerySmall(rem - 1, rList + 1, nextAv, sh + 1, compMask ^ (1u << ((v >> 1) + sh[0])), rowPtr);
        }
        return sum;
    }

    template <typename TaskT>
    void dispatchBuildVecs(const vector<vector<TaskT>>& tTasks, id<MTLComputePipelineState> pso, size_t& totalOut) {
        const size_t CHUNK = 2000000;
        ctx.ensureBuf(ctx.taskBuf, ctx.taskCap, CHUNK * sizeof(TaskT));
        TaskT* dst = (TaskT*)[ctx.taskBuf contents];
        size_t cur = 0;
        auto flush = [&]() {
            if (cur == 0) return;
            uint32_t cnt = (uint32_t)cur;
            OddParams P{cnt, c0Full, (uint32_t)m0, 0};
            @autoreleasepool {
                id<MTLCommandBuffer> cb = [ctx.queue commandBuffer];
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                [enc setComputePipelineState:pso];
                [enc setBytes:&P length:sizeof(P) atIndex:0];
                [enc setBuffer:ctx.taskBuf offset:0 atIndex:1];
                [enc setBuffer:compatBBuf offset:0 atIndex:2];
                [enc setBuffer:rankC0Buf offset:0 atIndex:3];
                [enc setBuffer:rankC1Buf offset:0 atIndex:4];
                [enc setBuffer:ctx.table32Buf offset:0 atIndex:5];
                [enc dispatchThreads:MTLSizeMake((cnt + 255) & ~255u, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                [enc endEncoding];
                [cb commit];
                [cb waitUntilCompleted];
            }
            cur = 0;
        };
        for (const auto& v : tTasks) {
            totalOut += v.size();
            size_t pos = 0;
            while (pos < v.size()) {
                size_t take = min(CHUNK - cur, v.size() - pos);
                memcpy(dst + cur, v.data() + pos, take * sizeof(TaskT));
                cur += take; pos += take;
                if (cur == CHUNK) flush();
            }
        }
        flush();
    }

    template <typename TaskT>
    uint64_t dispatchQueryVecs(const vector<vector<TaskT>>& tTasks, id<MTLComputePipelineState> pso, id<MTLBuffer> tblBuf, size_t& totalOut) {
        const size_t CHUNK = 2000000;
        ctx.ensureBuf(ctx.taskBuf, ctx.taskCap, CHUNK * sizeof(TaskT));
        ctx.ensureBuf(ctx.resBuf, ctx.resCap, ((CHUNK + 255) / 256) * sizeof(uint64_t));
        TaskT* dst = (TaskT*)[ctx.taskBuf contents];
        size_t cur = 0;
        uint64_t sum = 0;
        auto flush = [&]() {
            if (cur == 0) return;
            uint32_t cnt = (uint32_t)cur;
            uint32_t numGroups = (cnt + 255) / 256;
            OddParams P{cnt, c0Full, (uint32_t)m0, 0};
            @autoreleasepool {
                id<MTLCommandBuffer> cb = [ctx.queue commandBuffer];
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                [enc setComputePipelineState:pso];
                [enc setBytes:&P length:sizeof(P) atIndex:0];
                [enc setBuffer:ctx.taskBuf offset:0 atIndex:1];
                [enc setBuffer:compatWBuf offset:0 atIndex:2];
                [enc setBuffer:rankC0Buf offset:0 atIndex:3];
                [enc setBuffer:rankC1Buf offset:0 atIndex:4];
                [enc setBuffer:tblBuf offset:0 atIndex:5];
                [enc setBuffer:ctx.resBuf offset:0 atIndex:6];
                [enc dispatchThreads:MTLSizeMake(numGroups * 256, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                [enc endEncoding];
                [cb commit];
                [cb waitUntilCompleted];
            }
            const uint64_t* res = (const uint64_t*)[ctx.resBuf contents];
            for (uint32_t g = 0; g < numGroups; g++) sum += res[g];
            cur = 0;
        };
        for (const auto& v : tTasks) {
            totalOut += v.size();
            size_t pos = 0;
            while (pos < v.size()) {
                size_t take = min(CHUNK - cur, v.size() - pos);
                memcpy(dst + cur, v.data() + pos, take * sizeof(TaskT));
                cur += take; pos += take;
                if (cur == CHUNK) flush();
            }
        }
        flush();
        return sum;
    }

    uint64_t solve(bool verbose = false) {
        uint64_t grandTotal = 0;
        for (int k1 = 0; k1 <= m1; k1++) {
            int k0 = k1 + (m0 - m1);
            if (k0 < 0 || k0 > m0) continue;
            int kB = k0 + k1;
            int kW = m - kB;
            if (kB > m - 1) continue;

            auto tk0 = chrono::steady_clock::now();
            vector<uint32_t> masks0, masks1;
            for (uint32_t mask = 0; mask <= c0Full; mask++)
                if (__builtin_popcount(mask) == k0) masks0.push_back(mask);
            for (uint32_t mask = 0; mask <= c1Full; mask++)
                if (__builtin_popcount(mask) == k1) masks1.push_back(mask);

            uint32_t numC1 = (uint32_t)masks1.size();
            for (size_t i = 0; i < masks0.size(); i++) rankC0Scaled[masks0[i]] = (uint32_t)(i * numC1);
            for (size_t i = 0; i < masks1.size(); i++) rankC1[masks1[i]] = (uint32_t)i;
            memcpy([rankC0Buf contents], rankC0Scaled.data(), rankC0Scaled.size() * 4);
            memcpy([rankC1Buf contents], rankC1.data(), rankC1.size() * 4);

            uint32_t numCols = (uint32_t)(masks0.size() * masks1.size());
            vector<pair<uint32_t, uint32_t>> workRows;
            workRows.reserve(numCols);
            for (uint32_t r0 : masks0)
                for (uint32_t r1 : masks1)
                    workRows.push_back({r0, r1});

            size_t targetElems = 3000000;
            size_t batchRows = max((size_t)1, min(workRows.size(), targetElems / max((uint32_t)1, numCols)));
            ctx.ensureTables(batchRows * numCols);

            uint64_t mult = 1;
            if (kB > 0) mult *= 2;
            if (kW > 0) mult *= 2;

            uint64_t kSum = 0;
            double tBC = 0, tBG = 0, tQC = 0, tQG = 0;
            size_t nBT = 0, nQT = 0;
            uint32_t kMaxVal = 0;

            for (size_t bStart = 0; bStart < workRows.size(); bStart += batchRows) {
                size_t bCnt = min(batchRows, workRows.size() - bStart);
                uint32_t totalElems = (uint32_t)(bCnt * numCols);
                memset([ctx.table32Buf contents], 0, totalElems * 4);

                auto tb0 = chrono::steady_clock::now();
                // 1. BUILD BLACK (kB): <4 CPU, 4..7 FC4, 8..10 FC6, >=11 Deep
                if (kB < 4) {
                    uint32_t* tbl = (uint32_t*)[ctx.table32Buf contents];
                    for (size_t i = 0; i < bCnt; i++) {
                        uint32_t r0 = workRows[bStart + i].first, r1 = workRows[bStart + i].second;
                        int rList[24]; uint32_t av[24]; uint8_t sh[24]; int nr = 0;
                        for (int b = 0; b < m0; b++) if (r0 & (1u << b)) { rList[nr] = 2 * b; av[nr] = initB[2 * b]; sh[nr] = 0; nr++; }
                        for (int b = 0; b < m1; b++) if (r1 & (1u << b)) { rList[nr] = 2 * b + 1; av[nr] = initB[2 * b + 1]; sh[nr] = (uint8_t)m0; nr++; }
                        if (nr > 0) av[0] &= 0x55555555u;
                        cpuBuildSmall(nr, rList, av, sh, 0, tbl + i * numCols);
                    }
                    tBC += chrono::duration<double>(chrono::steady_clock::now() - tb0).count();
                } else if (kB >= 12) {
                    int expLvl = max(3, kB - 11);
                    vector<vector<DeepTask>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24];
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            uint32_t r0 = workRows[bStart + i].first, r1 = workRows[bStart + i].second;
                            int nr = 0;
                            for (int b = 0; b < m0; b++) if (r0 & (1u << b)) { rList[nr] = 2 * b; av[nr] = initB[2 * b]; sh[nr] = 0; nr++; }
                            for (int b = 0; b < m1; b++) if (r1 & (1u << b)) { rList[nr] = 2 * b + 1; av[nr] = initB[2 * b + 1]; sh[nr] = (uint8_t)m0; nr++; }
                            if (nr > 0) av[0] &= 0x55555555u;
                            genDeepTasksCPU<true>(nr, expLvl, rList, av, sh, 0, (uint32_t)(i * numCols), compatB, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tb1 = chrono::steady_clock::now();
                    tBC += chrono::duration<double>(tb1 - tb0).count();
                    dispatchBuildVecs(tTasks, ctx.psoBuildOddDeep, nBT);
                    tBG += chrono::duration<double>(chrono::steady_clock::now() - tb1).count();
                } else if (kB == 11) {
                    vector<vector<FC8Task>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24];
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            uint32_t r0 = workRows[bStart + i].first, r1 = workRows[bStart + i].second;
                            int nr = 0;
                            for (int b = 0; b < m0; b++) if (r0 & (1u << b)) { rList[nr] = 2 * b; av[nr] = initB[2 * b]; sh[nr] = 0; nr++; }
                            for (int b = 0; b < m1; b++) if (r1 & (1u << b)) { rList[nr] = 2 * b + 1; av[nr] = initB[2 * b + 1]; sh[nr] = (uint8_t)m0; nr++; }
                            if (nr > 0) av[0] &= 0x55555555u;
                            genTasksCPU<FC8Task, 8, true>(nr, rList, av, sh, 0, (uint32_t)(i * numCols), compatB, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tb1 = chrono::steady_clock::now();
                    tBC += chrono::duration<double>(tb1 - tb0).count();
                    dispatchBuildVecs(tTasks, ctx.psoBuildOdd8, nBT);
                    tBG += chrono::duration<double>(chrono::steady_clock::now() - tb1).count();
                } else if (kB >= 8) {
                    vector<vector<FC6Task>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24];
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            uint32_t r0 = workRows[bStart + i].first, r1 = workRows[bStart + i].second;
                            int nr = 0;
                            for (int b = 0; b < m0; b++) if (r0 & (1u << b)) { rList[nr] = 2 * b; av[nr] = initB[2 * b]; sh[nr] = 0; nr++; }
                            for (int b = 0; b < m1; b++) if (r1 & (1u << b)) { rList[nr] = 2 * b + 1; av[nr] = initB[2 * b + 1]; sh[nr] = (uint8_t)m0; nr++; }
                            if (nr > 0) av[0] &= 0x55555555u;
                            genTasksCPU<FC6Task, 6, true>(nr, rList, av, sh, 0, (uint32_t)(i * numCols), compatB, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tb1 = chrono::steady_clock::now();
                    tBC += chrono::duration<double>(tb1 - tb0).count();
                    dispatchBuildVecs(tTasks, ctx.psoBuildOdd6, nBT);
                    tBG += chrono::duration<double>(chrono::steady_clock::now() - tb1).count();
                } else {
                    vector<vector<FC4Task>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24];
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            uint32_t r0 = workRows[bStart + i].first, r1 = workRows[bStart + i].second;
                            int nr = 0;
                            for (int b = 0; b < m0; b++) if (r0 & (1u << b)) { rList[nr] = 2 * b; av[nr] = initB[2 * b]; sh[nr] = 0; nr++; }
                            for (int b = 0; b < m1; b++) if (r1 & (1u << b)) { rList[nr] = 2 * b + 1; av[nr] = initB[2 * b + 1]; sh[nr] = (uint8_t)m0; nr++; }
                            if (nr > 0) av[0] &= 0x55555555u;
                            genTasksCPU<FC4Task, 4, true>(nr, rList, av, sh, 0, (uint32_t)(i * numCols), compatB, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tb1 = chrono::steady_clock::now();
                    tBC += chrono::duration<double>(tb1 - tb0).count();
                    dispatchBuildVecs(tTasks, ctx.psoBuildOdd4, nBT);
                    tBG += chrono::duration<double>(chrono::steady_clock::now() - tb1).count();
                }

                // Check non-zero rows
                const uint32_t* t32 = (const uint32_t*)[ctx.table32Buf contents];
                vector<uint8_t> rowNonZero(bCnt, 0);
                bool anyNZ = false;
                for (size_t i = 0; i < bCnt; i++) {
                    const uint32_t* p = t32 + i * numCols;
                    for (uint32_t c = 0; c < numCols; c++) {
                        if (p[c]) { rowNonZero[i] = 1; anyNZ = true; break; }
                    }
                }
                if (!anyNZ) continue;

                // 2. COMPACT & MAX
                uint32_t* maxPtr = (uint32_t*)[ctx.maxValBuf contents];
                *maxPtr = 0;
                @autoreleasepool {
                    id<MTLCommandBuffer> cb = [ctx.queue commandBuffer];
                    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                    [enc setComputePipelineState:ctx.psoCompact];
                    [enc setBuffer:ctx.table32Buf offset:0 atIndex:0];
                    [enc setBuffer:ctx.table16Buf offset:0 atIndex:1];
                    [enc setBuffer:ctx.table8Buf offset:0 atIndex:2];
                    [enc setBuffer:ctx.maxValBuf offset:0 atIndex:3];
                    [enc setBytes:&totalElems length:4 atIndex:4];
                    [enc dispatchThreads:MTLSizeMake((totalElems + 255) & ~255u, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                    [enc endEncoding];
                    [cb commit];
                    [cb waitUntilCompleted];
                }
                uint32_t mv = *maxPtr;
                if (mv > kMaxVal) kMaxVal = mv;
                int tblMode = (mv <= 255) ? 0 : ((mv <= 65535) ? 1 : 2);
                id<MTLBuffer> tblBuf = (tblMode == 0) ? ctx.table8Buf : ((tblMode == 1) ? ctx.table16Buf : ctx.table32Buf);

                // 3. QUERY WHITE (kW): <4 CPU, 4..7 FC4, 8..10 FC6, >=11 Deep
                auto tq0 = chrono::steady_clock::now();
                if (kW < 4) {
                    for (size_t i = 0; i < bCnt; i++) {
                        if (!rowNonZero[i]) continue;
                        uint32_t r0W = c0Full ^ workRows[bStart + i].first;
                        uint32_t r1W = c1Full ^ workRows[bStart + i].second;
                        int rList[24]; uint32_t av[24]; uint8_t sh[24]; int nr = 0;
                        for (int b = 0; b < m0; b++) if (r0W & (1u << b)) { rList[nr] = 2 * b; av[nr] = initW[2 * b]; sh[nr] = (uint8_t)m0; nr++; }
                        for (int b = 0; b < m1; b++) if (r1W & (1u << b)) { rList[nr] = 2 * b + 1; av[nr] = initW[2 * b + 1]; sh[nr] = 0; nr++; }
                        if (nr > 0) av[0] &= 0x55555555u;
                        kSum += cpuQuerySmall(nr, rList, av, sh, fullPack, t32 + i * numCols);
                    }
                    tQC += chrono::duration<double>(chrono::steady_clock::now() - tq0).count();
                } else if (kW >= 11) {
                    int expLvl = max(3, kW - 11);
                    vector<vector<DeepTask>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24];
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            if (!rowNonZero[i]) continue;
                            uint32_t r0W = c0Full ^ workRows[bStart + i].first;
                            uint32_t r1W = c1Full ^ workRows[bStart + i].second;
                            int nr = 0;
                            for (int b = 0; b < m0; b++) if (r0W & (1u << b)) { rList[nr] = 2 * b; av[nr] = initW[2 * b]; sh[nr] = (uint8_t)m0; nr++; }
                            for (int b = 0; b < m1; b++) if (r1W & (1u << b)) { rList[nr] = 2 * b + 1; av[nr] = initW[2 * b + 1]; sh[nr] = 0; nr++; }
                            if (nr > 0) av[0] &= 0x55555555u;
                            genDeepTasksCPU<true>(nr, expLvl, rList, av, sh, fullPack, (uint32_t)(i * numCols), compatW, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tq1 = chrono::steady_clock::now();
                    tQC += chrono::duration<double>(tq1 - tq0).count();
                    kSum += dispatchQueryVecs(tTasks, ctx.psoQueryOddDeep[tblMode], tblBuf, nQT);
                    tQG += chrono::duration<double>(chrono::steady_clock::now() - tq1).count();
                } else if (kW >= 9) {
                    vector<vector<FC6Task>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24];
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            if (!rowNonZero[i]) continue;
                            uint32_t r0W = c0Full ^ workRows[bStart + i].first;
                            uint32_t r1W = c1Full ^ workRows[bStart + i].second;
                            int nr = 0;
                            for (int b = 0; b < m0; b++) if (r0W & (1u << b)) { rList[nr] = 2 * b; av[nr] = initW[2 * b]; sh[nr] = (uint8_t)m0; nr++; }
                            for (int b = 0; b < m1; b++) if (r1W & (1u << b)) { rList[nr] = 2 * b + 1; av[nr] = initW[2 * b + 1]; sh[nr] = 0; nr++; }
                            if (nr > 0) av[0] &= 0x55555555u;
                            genTasksCPU<FC6Task, 6, true>(nr, rList, av, sh, fullPack, (uint32_t)(i * numCols), compatW, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tq1 = chrono::steady_clock::now();
                    tQC += chrono::duration<double>(tq1 - tq0).count();
                    kSum += dispatchQueryVecs(tTasks, ctx.psoQueryOdd6[tblMode], tblBuf, nQT);
                    tQG += chrono::duration<double>(chrono::steady_clock::now() - tq1).count();
                } else {
                    vector<vector<FC4Task>> tTasks(numThreads);
                    atomic<size_t> nextI{0};
                    auto w = [&](int tid) {
                        int rList[24]; uint32_t av[24]; uint8_t sh[24];
                        while (true) {
                            size_t i = nextI.fetch_add(1, memory_order_relaxed);
                            if (i >= bCnt) break;
                            if (!rowNonZero[i]) continue;
                            uint32_t r0W = c0Full ^ workRows[bStart + i].first;
                            uint32_t r1W = c1Full ^ workRows[bStart + i].second;
                            int nr = 0;
                            for (int b = 0; b < m0; b++) if (r0W & (1u << b)) { rList[nr] = 2 * b; av[nr] = initW[2 * b]; sh[nr] = (uint8_t)m0; nr++; }
                            for (int b = 0; b < m1; b++) if (r1W & (1u << b)) { rList[nr] = 2 * b + 1; av[nr] = initW[2 * b + 1]; sh[nr] = 0; nr++; }
                            if (nr > 0) av[0] &= 0x55555555u;
                            genTasksCPU<FC4Task, 4, true>(nr, rList, av, sh, fullPack, (uint32_t)(i * numCols), compatW, tTasks[tid]);
                        }
                    };
                    vector<thread> ths;
                    for (int t = 0; t < numThreads; t++) ths.emplace_back(w, t);
                    for (auto& th : ths) th.join();
                    auto tq1 = chrono::steady_clock::now();
                    tQC += chrono::duration<double>(tq1 - tq0).count();
                    kSum += dispatchQueryVecs(tTasks, ctx.psoQueryOdd4[tblMode], tblBuf, nQT);
                    tQG += chrono::duration<double>(chrono::steady_clock::now() - tq1).count();
                }
            }
            kSum *= mult;
            grandTotal += kSum;
            if (verbose) {
                double sec = chrono::duration<double>(chrono::steady_clock::now() - tk0).count();
                cout << "  [ODD  n=" << n << "] kB=" << setw(2) << kB << " kW=" << setw(2) << kW
                     << " rows=" << setw(6) << workRows.size() << " bT=" << setw(8) << nBT << " qT=" << setw(8) << nQT
                     << " maxV=" << setw(5) << kMaxVal
                     << " [bC=" << fixed << setprecision(2) << tBC << " bG=" << tBG << " qC=" << tQC << " qG=" << tQG << "] tot=" << sec << "s" << endl;
            }
        }
        return grandTotal;
    }
};

int main(int argc, char** argv) {
    int nMin = (argc > 1) ? atoi(argv[1]) : 30;
    int nMax = (argc > 2) ? atoi(argv[2]) : 35;
    int threads = (argc > 3) ? atoi(argv[3]) : 10;
    bool verbose = (argc > 4) ? (atoi(argv[4]) != 0) : true;

    MetalCtx ctx;
    cout << "Metal GPU: " << [[ctx.dev name] UTF8String] << " | CPU threads: " << threads << endl;

    for (int n = nMin; n <= nMax; n++) {
        auto t0 = chrono::steady_clock::now();
        uint64_t ans = (n % 2 == 0) ? EvenMetalSolver(ctx, n, threads).solve(verbose)
                                    : OddMetalSolver(ctx, n, threads).solve(verbose);
        auto t1 = chrono::steady_clock::now();
        double sec = chrono::duration<double>(t1 - t0).count();
        cout << "n=" << setw(2) << n << " ans=" << setw(18) << ans;
        if (n <= 40) {
            cout << " [" << (ans == OEIS[n] ? "PASS" : "FAIL") << "]";
            if (ans != OEIS[n]) { cout << " expected=" << OEIS[n] << endl; return 1; }
        }
        cout << "  time=" << fixed << setprecision(3) << sec << " s" << endl;
    }
    return 0;
}
