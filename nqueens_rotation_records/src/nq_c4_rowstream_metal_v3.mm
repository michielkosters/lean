#import <Metal/Metal.h>
#import <Foundation/Foundation.h>

#include <iostream>
#include <vector>
#include <cstdint>
#include <chrono>
#include <algorithm>
#include <iomanip>
#include <cstring>
#include <thread>
#include <atomic>
#include <string>

using namespace std;

// RowStream-v3 Metal GPU Solver for A260189(4m+1) and A033148(4m+1)
// Upgrades over v2:
// 1. Pure-register unrolled template EvenDFS<1..7> GPU kernels (zero thread-local stack spills!)
// 2. Cascaded 2-level GPU task expanders (expand2<12>, expand2<10>, expand2<8>) with dynamic MRV
//    and indirect GPU dispatch into dfsOddFC6 + GPU reduction (CPU never expands > 4 levels!)
// 3. uint32_t rankOfMask (supports m=19 where C(19,10)=92378 > 65535)
// 4. Adaptive u8 / u16 / u32 evenTable + __uint128_t A033148(4m+1) output

struct EvenParams {
    uint32_t fullMask;
    uint32_t numTasks;
};

struct EvenTask {
    uint64_t dmask;
    uint32_t baseRowOffset;
    uint32_t maskO;
    uint16_t minA;
    uint16_t pairsLeft;
};

struct FC4Task {
    uint32_t rowOff;
    uint32_t baseCompO;
    uint32_t a0, a1, a2, a3;
    uint8_t e0, e1, e2, e3;
};

struct FC6Task {
    uint32_t rowOff;
    uint32_t baseCompO;
    uint32_t a0, a1, a2, a3, a4, a5;
    uint8_t e0, e1, e2, e3, e4, e5, pad0, pad1;
};

struct Task8 {
    uint32_t rowOff;
    uint32_t baseCompO;
    uint32_t av[8];
    uint8_t e[8];
};

struct Task10 {
    uint32_t rowOff;
    uint32_t baseCompO;
    uint32_t av[10];
    uint8_t e[10];
    uint8_t pad[2];
};

struct Task12 {
    uint32_t rowOff;
    uint32_t baseCompO;
    uint32_t av[12];
    uint8_t e[12];
};

struct ExpandParams {
    uint32_t offset;
    uint32_t count;
    uint32_t maxOut;
    uint32_t pad;
};

static_assert(sizeof(FC4Task) == 28, "FC4Task size");
static_assert(sizeof(FC6Task) == 40, "FC6Task size");
static_assert(sizeof(Task8) == 48, "Task8 size");
static_assert(sizeof(Task10) == 60, "Task10 size");
static_assert(sizeof(Task12) == 68, "Task12 size");

static string u128ToString(__uint128_t v) {
    if (v == 0) return "0";
    string s;
    while (v > 0) {
        s.push_back((char)('0' + (int)(v % 10)));
        v /= 10;
    }
    reverse(s.begin(), s.end());
    return s;
}

static const char* kMetalSource = R"METAL(
#include <metal_stdlib>
using namespace metal;

struct EvenParams {
    uint fullMask;
    uint numTasks;
};

struct EvenTask {
    ulong dmask;
    uint baseRowOffset;
    uint maskO;
    ushort minA;
    ushort pairsLeft;
};

struct FC4Task {
    uint rowOff;
    uint baseCompO;
    uint a0, a1, a2, a3;
    uchar e0, e1, e2, e3;
};

struct FC6Task {
    uint rowOff;
    uint baseCompO;
    uint a0, a1, a2, a3, a4, a5;
    uchar e0, e1, e2, e3, e4, e5, pad0, pad1;
};

struct Task8 {
    uint rowOff;
    uint baseCompO;
    uint av[8];
    uchar e[8];
};

struct Task10 {
    uint rowOff;
    uint baseCompO;
    uint av[10];
    uchar e[10];
    uchar pad[2];
};

struct Task12 {
    uint rowOff;
    uint baseCompO;
    uint av[12];
    uchar e[12];
};

struct ExpandParams {
    uint offset;
    uint count;
    uint maxOut;
    uint pad;
};

// ======================== PURE-REGISTER UNROLLED EVEN DFS ========================

template <int R, typename RankT>
struct EvenDFS {
    static inline void run(uint maskO, ulong dmask, uint availA, int cntA, uint baseRow,
                           device const RankT* rankOfMask, device atomic_uint* evenTable) {
        constexpr int need = R << 1;
        while (cntA >= need) {
            uint a = ctz(availA);
            availA &= availA - 1u;
            cntA--;
            uint conf = (uint)(dmask >> (a + 1u)) | ((uint)dmask << a);
            uint availB = availA & ~conf;
            uint bm = maskO | (1u << a);
            while (availB != 0u) {
                uint b = ctz(availB);
                availB &= availB - 1u;
                ulong nextD = dmask | (1UL << (a + b + 1u)) | (ulong)(1u << (b - a));
                EvenDFS<R - 1, RankT>::run(bm | (1u << b), nextD, availA ^ (1u << b), cntA - 1, baseRow, rankOfMask, evenTable);
            }
        }
    }
};

template <typename RankT>
struct EvenDFS<1, RankT> {
    static inline void run(uint maskO, ulong dmask, uint availA, int cntA, uint baseRow,
                           device const RankT* rankOfMask, device atomic_uint* evenTable) {
        while (cntA >= 2) {
            uint a = ctz(availA);
            availA &= availA - 1u;
            cntA--;
            uint conf = (uint)(dmask >> (a + 1u)) | ((uint)dmask << a);
            uint availB = availA & ~conf;
            uint bm = maskO | (1u << a);
            while (availB != 0u) {
                uint b = ctz(availB);
                availB &= availB - 1u;
                uint col = (uint)rankOfMask[bm | (1u << b)];
                atomic_fetch_add_explicit(&evenTable[baseRow + col], 1u, memory_order_relaxed);
            }
        }
    }
};

#define DEFINE_EVEN_KERNEL(R) \
kernel void dfsEvenO_R##R##_r16( \
    constant EvenParams& P [[buffer(0)]], \
    device const EvenTask* tasks [[buffer(1)]], \
    device const ushort* rankOfMask [[buffer(2)]], \
    device atomic_uint* evenTable [[buffer(3)]], \
    uint tid [[thread_position_in_grid]]) \
{ \
    if (tid >= P.numTasks) return; \
    EvenTask tk = tasks[tid]; \
    uint availA = (~tk.maskO) & P.fullMask & (~((1u << (uint)tk.minA) - 1u)); \
    int cntA = popcount(availA); \
    EvenDFS<R, ushort>::run(tk.maskO, tk.dmask, availA, cntA, tk.baseRowOffset, rankOfMask, evenTable); \
} \
kernel void dfsEvenO_R##R##_r32( \
    constant EvenParams& P [[buffer(0)]], \
    device const EvenTask* tasks [[buffer(1)]], \
    device const uint* rankOfMask [[buffer(2)]], \
    device atomic_uint* evenTable [[buffer(3)]], \
    uint tid [[thread_position_in_grid]]) \
{ \
    if (tid >= P.numTasks) return; \
    EvenTask tk = tasks[tid]; \
    uint availA = (~tk.maskO) & P.fullMask & (~((1u << (uint)tk.minA) - 1u)); \
    int cntA = popcount(availA); \
    EvenDFS<R, uint>::run(tk.maskO, tk.dmask, availA, cntA, tk.baseRowOffset, rankOfMask, evenTable); \
}

DEFINE_EVEN_KERNEL(1)
DEFINE_EVEN_KERNEL(2)
DEFINE_EVEN_KERNEL(3)
DEFINE_EVEN_KERNEL(4)
DEFINE_EVEN_KERNEL(5)
DEFINE_EVEN_KERNEL(6)
DEFINE_EVEN_KERNEL(7)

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

// ======================== GPU 2-LEVEL MRV TASK EXPANDERS ========================

kernel void resetCounter(device uint* counter [[buffer(0)]]) {
    counter[0] = 0u;
}

kernel void prepareIndirect(
    device const uint* countBuf [[buffer(0)]],
    device uint* indirectArgs [[buffer(1)]])
{
    uint n = countBuf[0];
    indirectArgs[0] = (n + 255u) >> 8;
    indirectArgs[1] = 1u;
    indirectArgs[2] = 1u;
}

kernel void reduceGroupResults(
    device const uint* countBuf [[buffer(0)]],
    device const ulong* groupResults [[buffer(1)]],
    device ulong* batchTotal [[buffer(2)]],
    uint lid [[thread_position_in_threadgroup]])
{
    uint numGroups = (countBuf[0] + 255u) >> 8;
    ulong s = 0UL;
    for (uint i = lid; i < numGroups; i += 256u) {
        s += groupResults[i];
    }
    threadgroup ulong tgSum[256];
    tgSum[lid] = s;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint stride = 128u; stride > 0u; stride >>= 1) {
        if (lid < stride) tgSum[lid] += tgSum[lid + stride];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lid == 0u) {
        batchTotal[0] += tgSum[0];
    }
}

template <int OutD, typename OutTask, bool SortToFC6>
struct WriteExpanded {
    static inline void write(device OutTask* outTasks, uint idx, uint rowOff, uint baseCompO,
                             thread const uint* av2, thread const uchar* remE1) {
        OutTask out;
        out.rowOff = rowOff;
        out.baseCompO = baseCompO;
        for (int i = 0; i < OutD; i++) {
            out.av[i] = av2[i];
            out.e[i] = remE1[i];
        }
        outTasks[idx] = out;
    }
};

template <>
struct WriteExpanded<6, FC6Task, true> {
    static inline void write(device FC6Task* outTasks, uint idx, uint rowOff, uint baseCompO,
                             thread const uint* av2, thread const uchar* remE1) {
        int ord[6] = {0, 1, 2, 3, 4, 5};
        int pc[6];
        for (int i = 0; i < 6; i++) pc[i] = popcount(av2[i]);
        for (int i = 1; i < 6; i++) {
            int k = ord[i], pk = pc[i], j = i - 1;
            while (j >= 0 && pc[j] > pk) { ord[j + 1] = ord[j]; pc[j + 1] = pc[j]; j--; }
            ord[j + 1] = k; pc[j + 1] = pk;
        }
        FC6Task out;
        out.rowOff = rowOff;
        out.baseCompO = baseCompO;
        out.a0 = av2[ord[0]]; out.a1 = av2[ord[1]]; out.a2 = av2[ord[2]];
        out.a3 = av2[ord[3]]; out.a4 = av2[ord[4]]; out.a5 = av2[ord[5]];
        out.e0 = remE1[ord[0]]; out.e1 = remE1[ord[1]]; out.e2 = remE1[ord[2]];
        out.e3 = remE1[ord[3]]; out.e4 = remE1[ord[4]]; out.e5 = remE1[ord[5]];
        out.pad0 = 0; out.pad1 = 0;
        outTasks[idx] = out;
    }
};

template <int D, typename InTask, typename OutTask, bool SortToFC6>
inline void expand2Impl(
    constant ExpandParams& P,
    device const InTask* inTasks,
    constant uint* pairCompat,
    device OutTask* outTasks,
    device atomic_uint* outCount,
    device atomic_uint* overflowFlag,
    uint tid)
{
    if (tid >= P.count) return;
    InTask tk = inTasks[P.offset + tid];

    uint av[D];
    uchar ev[D];
    for (int i = 0; i < D; i++) { av[i] = tk.av[i]; ev[i] = tk.e[i]; }

    int best0 = 0;
    int bestPc0 = popcount(av[0]);
    for (int i = 1; i < D; i++) {
        int c = popcount(av[i]);
        if (c < bestPc0) { bestPc0 = c; best0 = i; }
    }
    uint e0 = (uint)ev[best0];
    uint a0 = av[best0];

    uint remAv0[D - 1];
    uchar remE0[D - 1];
    int p0 = 0;
    for (int i = 0; i < D; i++) {
        if (i != best0) { remAv0[p0] = av[i]; remE0[p0] = ev[i]; p0++; }
    }

    while (a0 != 0u) {
        uint o0 = ctz(a0);
        a0 &= a0 - 1u;
        constant uint* pc0 = pairCompat + e0 * 400u + o0 * 20u;

        uint av1[D - 1];
        bool ok0 = true;
        int best1 = 0;
        int bestPc1 = 32;
        for (int i = 0; i < D - 1; i++) {
            uint na = remAv0[i] & pc0[(uint)remE0[i]];
            if (na == 0u) { ok0 = false; break; }
            av1[i] = na;
            int c = popcount(na);
            if (c < bestPc1) { bestPc1 = c; best1 = i; }
        }
        if (!ok0) continue;

        uint c0 = tk.baseCompO ^ (1u << o0);
        uint e1 = (uint)remE0[best1];
        uint a1 = av1[best1];

        uint remAv1[D - 2];
        uchar remE1[D - 2];
        int p1 = 0;
        for (int i = 0; i < D - 1; i++) {
            if (i != best1) { remAv1[p1] = av1[i]; remE1[p1] = remE0[i]; p1++; }
        }

        while (a1 != 0u) {
            uint o1 = ctz(a1);
            a1 &= a1 - 1u;
            constant uint* pc1 = pairCompat + e1 * 400u + o1 * 20u;

            uint av2[D - 2];
            bool ok1 = true;
            for (int i = 0; i < D - 2; i++) {
                uint na = remAv1[i] & pc1[(uint)remE1[i]];
                if (na == 0u) { ok1 = false; break; }
                av2[i] = na;
            }
            if (!ok1) continue;

            uint idx = atomic_fetch_add_explicit(outCount, 1u, memory_order_relaxed);
            if (idx >= P.maxOut) {
                atomic_fetch_add_explicit(overflowFlag, 1u, memory_order_relaxed);
                continue;
            }
            uint c1 = c0 ^ (1u << o1);
            WriteExpanded<D - 2, OutTask, SortToFC6>::write(outTasks, idx, tk.rowOff, c1, av2, remE1);
        }
    }
}

kernel void expand2_12to10(
    constant ExpandParams& P [[buffer(0)]],
    device const Task12* inTasks [[buffer(1)]],
    constant uint* pairCompat [[buffer(2)]],
    device Task10* outTasks [[buffer(3)]],
    device atomic_uint* outCount [[buffer(4)]],
    device atomic_uint* overflowFlag [[buffer(5)]],
    uint tid [[thread_position_in_grid]])
{
    expand2Impl<12, Task12, Task10, false>(P, inTasks, pairCompat, outTasks, outCount, overflowFlag, tid);
}

kernel void expand2_10to8(
    constant ExpandParams& P [[buffer(0)]],
    device const Task10* inTasks [[buffer(1)]],
    constant uint* pairCompat [[buffer(2)]],
    device Task8* outTasks [[buffer(3)]],
    device atomic_uint* outCount [[buffer(4)]],
    device atomic_uint* overflowFlag [[buffer(5)]],
    uint tid [[thread_position_in_grid]])
{
    expand2Impl<10, Task10, Task8, false>(P, inTasks, pairCompat, outTasks, outCount, overflowFlag, tid);
}

kernel void expand2_8to6(
    constant ExpandParams& P [[buffer(0)]],
    device const Task8* inTasks [[buffer(1)]],
    constant uint* pairCompat [[buffer(2)]],
    device FC6Task* outTasks [[buffer(3)]],
    device atomic_uint* outCount [[buffer(4)]],
    device atomic_uint* overflowFlag [[buffer(5)]],
    uint tid [[thread_position_in_grid]])
{
    expand2Impl<8, Task8, FC6Task, true>(P, inTasks, pairCompat, outTasks, outCount, overflowFlag, tid);
}

// ======================== PURE-REGISTER ODD FC4 / FC6 KERNELS ========================

template <typename T, typename RankT>
inline void dfsOddFC4Impl(
    uint numTasks,
    device const FC4Task* tasks,
    constant uint* pairCompat,
    device const RankT* rankOfMask,
    device const T* evenTable,
    device ulong* groupResults,
    uint tid, uint lid, uint gid,
    threadgroup ulong* tgSum)
{
    uint total = 0u;
    if (tid < numTasks) {
        FC4Task tk = tasks[tid];
        device const T* rowPtr = evenTable + tk.rowOff;
        uint e0 = (uint)tk.e0, e1 = (uint)tk.e1, e2 = (uint)tk.e2, e3 = (uint)tk.e3;
        uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3;
        uint baseCompO = tk.baseCompO;
        uint e0_400 = e0 * 400u, e1_400 = e1 * 400u, e2_400 = e2 * 400u;

        while (a0 != 0u) {
            uint o0 = ctz(a0); a0 &= a0 - 1u;
            uint p0 = e0_400 + o0 * 20u;
            uint b1 = a1 & pairCompat[p0 + e1]; if (b1 == 0u) continue;
            uint b2 = a2 & pairCompat[p0 + e2]; if (b2 == 0u) continue;
            uint b3 = a3 & pairCompat[p0 + e3]; if (b3 == 0u) continue;
            uint c0 = baseCompO ^ (1u << o0);

            while (b1 != 0u) {
                uint o1 = ctz(b1); b1 &= b1 - 1u;
                uint p1 = e1_400 + o1 * 20u;
                uint d2 = b2 & pairCompat[p1 + e2]; if (d2 == 0u) continue;
                uint d3 = b3 & pairCompat[p1 + e3]; if (d3 == 0u) continue;
                uint c1 = c0 ^ (1u << o1);

                while (d2 != 0u) {
                    uint o2 = ctz(d2); d2 &= d2 - 1u;
                    uint f3 = d3 & pairCompat[e2_400 + o2 * 20u + e3];
                    if (f3 != 0u) {
                        uint c2 = c1 ^ (1u << o2);
                        while (f3 != 0u) {
                            uint o3 = ctz(f3); f3 &= f3 - 1u;
                            total += (uint)rowPtr[(uint)rankOfMask[c2 ^ (1u << o3)]];
                        }
                    }
                }
            }
        }
    }

    tgSum[lid] = (ulong)total;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint s = 128u; s > 0u; s >>= 1) {
        if (lid < s) tgSum[lid] += tgSum[lid + s];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lid == 0u) groupResults[gid] = tgSum[0];
}

template <typename T, typename RankT>
inline void dfsOddFC6Impl(
    uint numTasks,
    device const FC6Task* tasks,
    constant uint* pairCompat,
    device const RankT* rankOfMask,
    device const T* evenTable,
    device ulong* groupResults,
    uint tid, uint lid, uint gid,
    threadgroup ulong* tgSum)
{
    ulong total = 0UL;
    if (tid < numTasks) {
        FC6Task tk = tasks[tid];
        device const T* rowPtr = evenTable + tk.rowOff;
        uint e0 = (uint)tk.e0, e1 = (uint)tk.e1, e2 = (uint)tk.e2;
        uint e3 = (uint)tk.e3, e4 = (uint)tk.e4, e5 = (uint)tk.e5;
        uint a0 = tk.a0, a1 = tk.a1, a2 = tk.a2, a3 = tk.a3, a4 = tk.a4, a5 = tk.a5;
        uint baseCompO = tk.baseCompO;
        uint e0_400 = e0 * 400u, e1_400 = e1 * 400u, e2_400 = e2 * 400u;
        uint e3_400 = e3 * 400u, e4_400 = e4 * 400u;

        while (a0 != 0u) {
            uint o0 = ctz(a0); a0 &= a0 - 1u;
            uint p0 = e0_400 + o0 * 20u;
            uint b1 = a1 & pairCompat[p0 + e1]; if (b1 == 0u) continue;
            uint b2 = a2 & pairCompat[p0 + e2]; if (b2 == 0u) continue;
            uint b3 = a3 & pairCompat[p0 + e3]; if (b3 == 0u) continue;
            uint b4 = a4 & pairCompat[p0 + e4]; if (b4 == 0u) continue;
            uint b5 = a5 & pairCompat[p0 + e5]; if (b5 == 0u) continue;
            uint c0 = baseCompO ^ (1u << o0);

            while (b1 != 0u) {
                uint o1 = ctz(b1); b1 &= b1 - 1u;
                uint p1 = e1_400 + o1 * 20u;
                uint d2 = b2 & pairCompat[p1 + e2]; if (d2 == 0u) continue;
                uint d3 = b3 & pairCompat[p1 + e3]; if (d3 == 0u) continue;
                uint d4 = b4 & pairCompat[p1 + e4]; if (d4 == 0u) continue;
                uint d5 = b5 & pairCompat[p1 + e5]; if (d5 == 0u) continue;
                uint c1 = c0 ^ (1u << o1);

                uint sub = 0u;
                while (d2 != 0u) {
                    uint o2 = ctz(d2); d2 &= d2 - 1u;
                    uint p2 = e2_400 + o2 * 20u;
                    uint f3 = d3 & pairCompat[p2 + e3]; if (f3 == 0u) continue;
                    uint f4 = d4 & pairCompat[p2 + e4]; if (f4 == 0u) continue;
                    uint f5 = d5 & pairCompat[p2 + e5]; if (f5 == 0u) continue;
                    uint c2 = c1 ^ (1u << o2);

                    while (f3 != 0u) {
                        uint o3 = ctz(f3); f3 &= f3 - 1u;
                        uint p3 = e3_400 + o3 * 20u;
                        uint g4 = f4 & pairCompat[p3 + e4]; if (g4 == 0u) continue;
                        uint g5 = f5 & pairCompat[p3 + e5]; if (g5 == 0u) continue;
                        uint c3 = c2 ^ (1u << o3);

                        while (g4 != 0u) {
                            uint o4 = ctz(g4); g4 &= g4 - 1u;
                            uint h5 = g5 & pairCompat[e4_400 + o4 * 20u + e5];
                            if (h5 != 0u) {
                                uint c4 = c3 ^ (1u << o4);
                                while (h5 != 0u) {
                                    uint o5 = ctz(h5); h5 &= h5 - 1u;
                                    sub += (uint)rowPtr[(uint)rankOfMask[c4 ^ (1u << o5)]];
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

#define DEFINE_FC4_KERNEL(SUFFIX, TYPE, RSUFFIX, RTYPE) \
kernel void dfsOddFC4_##SUFFIX##_##RSUFFIX( \
    constant uint& numTasks [[buffer(0)]], \
    device const FC4Task* tasks [[buffer(1)]], \
    constant uint* pairCompat [[buffer(2)]], \
    device const RTYPE* rankOfMask [[buffer(3)]], \
    device const TYPE* evenTable [[buffer(4)]], \
    device ulong* groupResults [[buffer(5)]], \
    uint tid [[thread_position_in_grid]], \
    uint lid [[thread_position_in_threadgroup]], \
    uint gid [[threadgroup_position_in_grid]]) \
{ \
    threadgroup ulong tgSum[256]; \
    dfsOddFC4Impl<TYPE, RTYPE>(numTasks, tasks, pairCompat, rankOfMask, evenTable, groupResults, tid, lid, gid, tgSum); \
}

#define DEFINE_FC6_KERNEL(SUFFIX, TYPE, RSUFFIX, RTYPE) \
kernel void dfsOddFC6_##SUFFIX##_##RSUFFIX( \
    device const uint* numTasksBuf [[buffer(0)]], \
    device const FC6Task* tasks [[buffer(1)]], \
    constant uint* pairCompat [[buffer(2)]], \
    device const RTYPE* rankOfMask [[buffer(3)]], \
    device const TYPE* evenTable [[buffer(4)]], \
    device ulong* groupResults [[buffer(5)]], \
    uint tid [[thread_position_in_grid]], \
    uint lid [[thread_position_in_threadgroup]], \
    uint gid [[threadgroup_position_in_grid]]) \
{ \
    threadgroup ulong tgSum[256]; \
    dfsOddFC6Impl<TYPE, RTYPE>(numTasksBuf[0], tasks, pairCompat, rankOfMask, evenTable, groupResults, tid, lid, gid, tgSum); \
}

DEFINE_FC4_KERNEL(u8, uchar, r16, ushort)
DEFINE_FC4_KERNEL(u16, ushort, r16, ushort)
DEFINE_FC4_KERNEL(u32, uint, r16, ushort)
DEFINE_FC4_KERNEL(u8, uchar, r32, uint)
DEFINE_FC4_KERNEL(u16, ushort, r32, uint)
DEFINE_FC4_KERNEL(u32, uint, r32, uint)

DEFINE_FC6_KERNEL(u8, uchar, r16, ushort)
DEFINE_FC6_KERNEL(u16, ushort, r16, ushort)
DEFINE_FC6_KERNEL(u32, uint, r16, ushort)
DEFINE_FC6_KERNEL(u8, uchar, r32, uint)
DEFINE_FC6_KERNEL(u16, ushort, r32, uint)
DEFINE_FC6_KERNEL(u32, uint, r32, uint)
)METAL";

struct MetalContext {
    id<MTLDevice> dev;
    id<MTLCommandQueue> queue;
    id<MTLComputePipelineState> psoEvenR[8][2]; // [R][0=r16, 1=r32]
    id<MTLComputePipelineState> psoCompact;
    id<MTLComputePipelineState> psoResetCounter;
    id<MTLComputePipelineState> psoPrepareIndirect;
    id<MTLComputePipelineState> psoReduceGroups;
    id<MTLComputePipelineState> psoExp12to10, psoExp10to8, psoExp8to6;
    id<MTLComputePipelineState> psoFC4[3][2]; // [tblMode: 0=u8,1=u16,2=u32][rankMode: 0=r16,1=r32]
    id<MTLComputePipelineState> psoFC6[3][2];

    id<MTLComputePipelineState> makePSO(id<MTLLibrary> lib, const char* name) {
        NSError* err = nil;
        id<MTLFunction> fn = [lib newFunctionWithName:[NSString stringWithUTF8String:name]];
        if (!fn) { cerr << "Missing Metal fn: " << name << "\n"; exit(1); }
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
        if (!pso) {
            cerr << "PSO error for " << name << ": " << [[err localizedDescription] UTF8String] << "\n";
            exit(1);
        }
        return pso;
    }

    MetalContext() {
        dev = MTLCreateSystemDefaultDevice();
        if (!dev) { cerr << "No Metal device!\n"; exit(1); }
        queue = [dev newCommandQueue];
        NSError* err = nil;
        NSString* src = [NSString stringWithUTF8String:kMetalSource];
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:nil error:&err];
        if (!lib) {
            cerr << "Metal compile error: " << [[err localizedDescription] UTF8String] << "\n";
            exit(1);
        }
        psoEvenR[0][0] = psoEvenR[0][1] = nil;
        for (int r = 1; r <= 7; r++) {
            string s16 = "dfsEvenO_R" + to_string(r) + "_r16";
            string s32 = "dfsEvenO_R" + to_string(r) + "_r32";
            psoEvenR[r][0] = makePSO(lib, s16.c_str());
            psoEvenR[r][1] = makePSO(lib, s32.c_str());
        }
        psoCompact = makePSO(lib, "compactAndMax");
        psoResetCounter = makePSO(lib, "resetCounter");
        psoPrepareIndirect = makePSO(lib, "prepareIndirect");
        psoReduceGroups = makePSO(lib, "reduceGroupResults");
        psoExp12to10 = makePSO(lib, "expand2_12to10");
        psoExp10to8 = makePSO(lib, "expand2_10to8");
        psoExp8to6 = makePSO(lib, "expand2_8to6");
        const char* tNames[3] = {"u8", "u16", "u32"};
        const char* rNames[2] = {"r16", "r32"};
        for (int t = 0; t < 3; t++) {
            for (int rm = 0; rm < 2; rm++) {
                string n4 = string("dfsOddFC4_") + tNames[t] + "_" + rNames[rm];
                string n6 = string("dfsOddFC6_") + tNames[t] + "_" + rNames[rm];
                psoFC4[t][rm] = makePSO(lib, n4.c_str());
                psoFC6[t][rm] = makePSO(lib, n6.c_str());
            }
        }
    }
};

static constexpr uint32_t MAX_EXP_OUT = 4000000u;
static constexpr uint32_t EXP_CHUNK = 11000u; // 11000 * 19 * 18 = 3,762,000 < 4,000,000 (mathematically overflow-proof!)

struct RowStreamMetalV3 {
    MetalContext& ctx;
    int M, numThreads;
    int rMin, rMax, kMin, kMax;
    uint32_t fullMask;

    vector<int> C;
    vector<uint32_t> rankOfMask;
    uint64_t oddDiagMask[20][20];
    uint32_t pairCompat[20 * 20 * 20];

    id<MTLBuffer> rankOfMask16Buf;
    id<MTLBuffer> rankOfMask32Buf;
    id<MTLBuffer> pairCompatBuf;
    id<MTLBuffer> maxValBuf;
    id<MTLBuffer> evenTableBuf = nil; size_t evenTableCap = 0;
    id<MTLBuffer> evenTable16Buf = nil; size_t evenTable16Cap = 0;
    id<MTLBuffer> evenTable8Buf = nil; size_t evenTable8Cap = 0;
    id<MTLBuffer> evenTasksBuf = nil; size_t evenTasksCap = 0;

    // Odd task buffers
    id<MTLBuffer> fcTasksBuf = nil; size_t fcTasksCap = 0;
    id<MTLBuffer> resultsBuf = nil; size_t resultsCap = 0;
    id<MTLBuffer> countBuf;
    id<MTLBuffer> indirectBuf;
    id<MTLBuffer> batchTotalBuf;
    id<MTLBuffer> overflowBuf;

    // GPU-only expander staging buffers
    id<MTLBuffer> task12Buf = nil; size_t task12Cap = 0;
    id<MTLBuffer> task10Buf = nil; size_t task10Cap = 0;
    id<MTLBuffer> task8Buf = nil; size_t task8Cap = 0;
    id<MTLBuffer> fc6GpuBuf = nil;
    id<MTLBuffer> count10Buf;
    id<MTLBuffer> count8Buf;

    RowStreamMetalV3(MetalContext& c, int m, int threads) : ctx(c), M(m), numThreads(threads) {
        fullMask = (1u << M) - 1;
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
                if (r >= rMin && r <= rMax) rankOfMask[mask] = (uint32_t)(C[r]++);
            }
        }

        for (int e = 0; e < M; e++) {
            int valE = 2 * (e + 1);
            for (int o = 0; o < M; o++) {
                int valO = 2 * o + 1;
                oddDiagMask[e][o] = (1ULL << ((valE + valO) / 2)) | (1ULL << (abs(valE - valO) / 2));
            }
        }

        memset(pairCompat, 0, sizeof(pairCompat));
        for (int e1 = 0; e1 < M; e1++) {
            for (int o1 = 0; o1 < M; o1++) {
                uint64_t dm1 = oddDiagMask[e1][o1];
                for (int e2 = 0; e2 < M; e2++) {
                    uint32_t mask = 0;
                    for (int o2 = 0; o2 < M; o2++) {
                        if (o2 != o1 && (oddDiagMask[e2][o2] & dm1) == 0) mask |= (1u << o2);
                    }
                    pairCompat[e1 * 400 + o1 * 20 + e2] = mask;
                }
            }
        }

        vector<uint16_t> rankOfMask16(1u << M, 0);
        for (size_t i = 0; i < rankOfMask.size(); i++) rankOfMask16[i] = (uint16_t)rankOfMask[i];

        rankOfMask16Buf = [ctx.dev newBufferWithBytes:rankOfMask16.data()
                                              length:rankOfMask16.size() * sizeof(uint16_t)
                                             options:MTLResourceStorageModeShared];
        rankOfMask32Buf = [ctx.dev newBufferWithBytes:rankOfMask.data()
                                              length:rankOfMask.size() * sizeof(uint32_t)
                                             options:MTLResourceStorageModeShared];
        pairCompatBuf = [ctx.dev newBufferWithBytes:pairCompat
                                             length:sizeof(pairCompat)
                                            options:MTLResourceStorageModeShared];
        maxValBuf = [ctx.dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
        countBuf = [ctx.dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
        count10Buf = [ctx.dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
        count8Buf = [ctx.dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
        indirectBuf = [ctx.dev newBufferWithLength:16 options:MTLResourceStorageModePrivate];
        batchTotalBuf = [ctx.dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
        overflowBuf = [ctx.dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
        fc6GpuBuf = [ctx.dev newBufferWithLength:(size_t)MAX_EXP_OUT * sizeof(FC6Task)
                                         options:MTLResourceStorageModePrivate];
        ensureBuf(resultsBuf, resultsCap, ((MAX_EXP_OUT + 255) / 256) * sizeof(uint64_t));
    }

    void ensureBuf(id<MTLBuffer>& buf, size_t& cap, size_t needBytes) {
        if (needBytes <= cap && buf != nil) return;
        size_t newCap = max(needBytes, cap * 2);
        if (newCap < 4096) newCap = 4096;
        buf = [ctx.dev newBufferWithLength:newCap options:MTLResourceStorageModeShared];
        cap = newCap;
    }

    void collectEForMask(uint32_t remE, uint64_t dmask, vector<uint64_t>& dmasks) const {
        if (!remE) { dmasks.push_back(dmask); return; }
        int a = __builtin_ctz(remE);
        uint32_t rest = remE ^ (1u << a);
        uint32_t conf = (uint32_t)(dmask >> (a + 2)) | ((uint32_t)dmask << a);
        uint32_t availB = rest & ~conf;
        while (availB) {
            int b = __builtin_ctz(availB);
            availB &= availB - 1;
            uint64_t nextD = dmask | (1ULL << (a + b + 2)) | (1ULL << (b - a));
            collectEForMask(rest ^ (1u << b), nextD, dmasks);
        }
    }

    void genFC4Tasks(int rem, const int* eList, const uint32_t* av, uint32_t baseCompO,
                     uint32_t rowOff, vector<FC4Task>& out) const {
        if (rem == 4) {
            int idx[4] = {0, 1, 2, 3};
            int pc[4] = {__builtin_popcount(av[0]), __builtin_popcount(av[1]),
                         __builtin_popcount(av[2]), __builtin_popcount(av[3])};
            for (int i = 1; i < 4; i++) {
                int k = idx[i], pk = pc[i], j = i - 1;
                while (j >= 0 && pc[j] > pk) { idx[j + 1] = idx[j]; pc[j + 1] = pc[j]; j--; }
                idx[j + 1] = k; pc[j + 1] = pk;
            }
            out.push_back({rowOff, baseCompO,
                           av[idx[0]], av[idx[1]], av[idx[2]], av[idx[3]],
                           (uint8_t)eList[idx[0]], (uint8_t)eList[idx[1]],
                           (uint8_t)eList[idx[2]], (uint8_t)eList[idx[3]]});
            return;
        }
        int best = 0, bestPc = __builtin_popcount(av[0]);
        for (int i = 1; i < rem; i++) {
            int c = __builtin_popcount(av[i]);
            if (c < bestPc) { bestPc = c; best = i; if (c <= 1) break; }
        }
        int e = eList[best];
        uint32_t a = av[best];
        int nextE[20]; uint32_t remAv[20]; int p = 0;
        for (int i = 0; i < rem; i++) if (i != best) { nextE[p] = eList[i]; remAv[p] = av[i]; p++; }
        int nrem = rem - 1;
        uint32_t nextAv[20];
        while (a) {
            int o = __builtin_ctz(a); a &= a - 1;
            const uint32_t* pcPtr = pairCompat + e * 400 + o * 20;
            bool ok = true;
            for (int i = 0; i < nrem; i++) {
                uint32_t na = remAv[i] & pcPtr[nextE[i]];
                if (!na) { ok = false; break; }
                nextAv[i] = na;
            }
            if (ok) genFC4Tasks(nrem, nextE, nextAv, baseCompO ^ (1u << o), rowOff, out);
        }
    }

    void genFC6Tasks(int rem, const int* eList, const uint32_t* av, uint32_t baseCompO,
                     uint32_t rowOff, vector<FC6Task>& out) const {
        if (rem == 6) {
            int idx[6] = {0, 1, 2, 3, 4, 5};
            int pc[6];
            for (int i = 0; i < 6; i++) pc[i] = __builtin_popcount(av[i]);
            for (int i = 1; i < 6; i++) {
                int k = idx[i], pk = pc[i], j = i - 1;
                while (j >= 0 && pc[j] > pk) { idx[j + 1] = idx[j]; pc[j + 1] = pc[j]; j--; }
                idx[j + 1] = k; pc[j + 1] = pk;
            }
            out.push_back({rowOff, baseCompO,
                           av[idx[0]], av[idx[1]], av[idx[2]], av[idx[3]], av[idx[4]], av[idx[5]],
                           (uint8_t)eList[idx[0]], (uint8_t)eList[idx[1]], (uint8_t)eList[idx[2]],
                           (uint8_t)eList[idx[3]], (uint8_t)eList[idx[4]], (uint8_t)eList[idx[5]], 0, 0});
            return;
        }
        int best = 0, bestPc = __builtin_popcount(av[0]);
        for (int i = 1; i < rem; i++) {
            int c = __builtin_popcount(av[i]);
            if (c < bestPc) { bestPc = c; best = i; if (c <= 1) break; }
        }
        int e = eList[best];
        uint32_t a = av[best];
        int nextE[20]; uint32_t remAv[20]; int p = 0;
        for (int i = 0; i < rem; i++) if (i != best) { nextE[p] = eList[i]; remAv[p] = av[i]; p++; }
        int nrem = rem - 1;
        uint32_t nextAv[20];
        while (a) {
            int o = __builtin_ctz(a); a &= a - 1;
            const uint32_t* pcPtr = pairCompat + e * 400 + o * 20;
            bool ok = true;
            for (int i = 0; i < nrem; i++) {
                uint32_t na = remAv[i] & pcPtr[nextE[i]];
                if (!na) { ok = false; break; }
                nextAv[i] = na;
            }
            if (ok) genFC6Tasks(nrem, nextE, nextAv, baseCompO ^ (1u << o), rowOff, out);
        }
    }

    template <int TargetD, typename OutTask>
    void genStageTasks(int rem, const int* eList, const uint32_t* av, uint32_t baseCompO,
                       uint32_t rowOff, vector<OutTask>& out) const {
        if (rem == TargetD) {
            OutTask tk{};
            tk.rowOff = rowOff;
            tk.baseCompO = baseCompO;
            for (int i = 0; i < TargetD; i++) {
                tk.av[i] = av[i];
                tk.e[i] = (uint8_t)eList[i];
            }
            out.push_back(tk);
            return;
        }
        int best = 0, bestPc = __builtin_popcount(av[0]);
        for (int i = 1; i < rem; i++) {
            int c = __builtin_popcount(av[i]);
            if (c < bestPc) { bestPc = c; best = i; if (c <= 1) break; }
        }
        int e = eList[best];
        uint32_t a = av[best];
        int nextE[20]; uint32_t remAv[20]; int p = 0;
        for (int i = 0; i < rem; i++) if (i != best) { nextE[p] = eList[i]; remAv[p] = av[i]; p++; }
        int nrem = rem - 1;
        uint32_t nextAv[20];
        while (a) {
            int o = __builtin_ctz(a); a &= a - 1;
            const uint32_t* pcPtr = pairCompat + e * 400 + o * 20;
            bool ok = true;
            for (int i = 0; i < nrem; i++) {
                uint32_t na = remAv[i] & pcPtr[nextE[i]];
                if (!na) { ok = false; break; }
                nextAv[i] = na;
            }
            if (ok) genStageTasks<TargetD, OutTask>(nrem, nextE, nextAv, baseCompO ^ (1u << o), rowOff, out);
        }
    }

    void evalSmallKCPU(int rem, const int* eList, const uint32_t* av, uint32_t baseCompO,
                       const uint32_t* rowPtr, uint64_t& ans) const {
        if (rem == 0) { ans += rowPtr[rankOfMask[baseCompO]]; return; }
        if (rem == 1) {
            uint32_t a0 = av[0];
            while (a0) { int o0 = __builtin_ctz(a0); a0 &= a0 - 1; ans += rowPtr[rankOfMask[baseCompO ^ (1u << o0)]]; }
            return;
        }
        int e = eList[0]; uint32_t a = av[0]; uint32_t nextAv[4];
        while (a) {
            int o = __builtin_ctz(a); a &= a - 1;
            const uint32_t* pcPtr = pairCompat + e * 400 + o * 20;
            bool ok = true;
            for (int i = 1; i < rem; i++) {
                uint32_t na = av[i] & pcPtr[eList[i]];
                if (!na) { ok = false; break; }
                nextAv[i - 1] = na;
            }
            if (ok) evalSmallKCPU(rem - 1, eList + 1, nextAv, baseCompO ^ (1u << o), rowPtr, ans);
        }
    }

    // Evaluate Task8 array already resident in task8Buf[0..numTask8-1] via GPU expand2_8to6 -> dfsOddFC6 -> reduce
    // Accumulates into batchTotalBuf[0].
    void evalTask8OnGPU(uint32_t numTask8, int tblMode, int rankMode, id<MTLBuffer> rankBuf, id<MTLBuffer> evenTbl) {
        if (numTask8 == 0) return;
        // Batch up to 32 sub-chunks per command buffer to keep GPU 100% saturated with zero sync!
        const uint32_t SUBS_PER_CB = 32;
        uint32_t off = 0;
        while (off < numTask8) {
            @autoreleasepool {
                id<MTLCommandBuffer> cb = [ctx.queue commandBuffer];
                for (uint32_t s = 0; s < SUBS_PER_CB && off < numTask8; s++, off += EXP_CHUNK) {
                    uint32_t cnt = min(EXP_CHUNK, numTask8 - off);
                    ExpandParams ep{off, cnt, MAX_EXP_OUT, 0u};

                    // 1. Reset fc6 count
                    {
                        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                        [enc setComputePipelineState:ctx.psoResetCounter];
                        [enc setBuffer:countBuf offset:0 atIndex:0];
                        [enc dispatchThreads:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(1, 1, 1)];
                        [enc endEncoding];
                    }
                    // 2. expand2_8to6
                    {
                        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                        [enc setComputePipelineState:ctx.psoExp8to6];
                        [enc setBytes:&ep length:sizeof(ep) atIndex:0];
                        [enc setBuffer:task8Buf offset:0 atIndex:1];
                        [enc setBuffer:pairCompatBuf offset:0 atIndex:2];
                        [enc setBuffer:fc6GpuBuf offset:0 atIndex:3];
                        [enc setBuffer:countBuf offset:0 atIndex:4];
                        [enc setBuffer:overflowBuf offset:0 atIndex:5];
                        NSUInteger tg = min((NSUInteger)256, ctx.psoExp8to6.maxTotalThreadsPerThreadgroup);
                        [enc dispatchThreads:MTLSizeMake(cnt, 1, 1) threadsPerThreadgroup:MTLSizeMake(tg, 1, 1)];
                        [enc endEncoding];
                    }
                    // 3. prepareIndirect
                    {
                        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                        [enc setComputePipelineState:ctx.psoPrepareIndirect];
                        [enc setBuffer:countBuf offset:0 atIndex:0];
                        [enc setBuffer:indirectBuf offset:0 atIndex:1];
                        [enc dispatchThreads:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(1, 1, 1)];
                        [enc endEncoding];
                    }
                    // 4. dfsOddFC6 (indirect)
                    {
                        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                        [enc setComputePipelineState:ctx.psoFC6[tblMode][rankMode]];
                        [enc setBuffer:countBuf offset:0 atIndex:0];
                        [enc setBuffer:fc6GpuBuf offset:0 atIndex:1];
                        [enc setBuffer:pairCompatBuf offset:0 atIndex:2];
                        [enc setBuffer:rankBuf offset:0 atIndex:3];
                        [enc setBuffer:evenTbl offset:0 atIndex:4];
                        [enc setBuffer:resultsBuf offset:0 atIndex:5];
                        [enc dispatchThreadgroupsWithIndirectBuffer:indirectBuf
                                               indirectBufferOffset:0
                                              threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                        [enc endEncoding];
                    }
                    // 5. reduceGroupResults -> batchTotalBuf[0]
                    {
                        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                        [enc setComputePipelineState:ctx.psoReduceGroups];
                        [enc setBuffer:countBuf offset:0 atIndex:0];
                        [enc setBuffer:resultsBuf offset:0 atIndex:1];
                        [enc setBuffer:batchTotalBuf offset:0 atIndex:2];
                        [enc dispatchThreadgroups:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                        [enc endEncoding];
                    }
                }
                [cb commit];
                [cb waitUntilCompleted];
                if (*(uint32_t*)overflowBuf.contents != 0u) {
                    cerr << "FATAL: expand2_8to6 overflow!\n"; exit(1);
                }
            }
        }
    }

    // Evaluate Task10 array already resident in task10Buf[0..numTask10-1]
    void evalTask10OnGPU(uint32_t numTask10, int tblMode, int rankMode, id<MTLBuffer> rankBuf, id<MTLBuffer> evenTbl) {
        if (numTask10 == 0) return;
        ensureBuf(task8Buf, task8Cap, (size_t)MAX_EXP_OUT * sizeof(Task8));
        for (uint32_t off = 0; off < numTask10; off += EXP_CHUNK) {
            uint32_t cnt = min(EXP_CHUNK, numTask10 - off);
            ExpandParams ep{off, cnt, MAX_EXP_OUT, 0u};
            *(uint32_t*)count8Buf.contents = 0u;
            {
                @autoreleasepool {
                    id<MTLCommandBuffer> cb = [ctx.queue commandBuffer];
                    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                    [enc setComputePipelineState:ctx.psoExp10to8];
                    [enc setBytes:&ep length:sizeof(ep) atIndex:0];
                    [enc setBuffer:task10Buf offset:0 atIndex:1];
                    [enc setBuffer:pairCompatBuf offset:0 atIndex:2];
                    [enc setBuffer:task8Buf offset:0 atIndex:3];
                    [enc setBuffer:count8Buf offset:0 atIndex:4];
                    [enc setBuffer:overflowBuf offset:0 atIndex:5];
                    NSUInteger tg = min((NSUInteger)256, ctx.psoExp10to8.maxTotalThreadsPerThreadgroup);
                    [enc dispatchThreads:MTLSizeMake(cnt, 1, 1) threadsPerThreadgroup:MTLSizeMake(tg, 1, 1)];
                    [enc endEncoding];
                    [cb commit];
                    [cb waitUntilCompleted];
                }
            }
            if (*(uint32_t*)overflowBuf.contents != 0u) {
                cerr << "FATAL: expand2_10to8 overflow!\n"; exit(1);
            }
            uint32_t n8 = *(uint32_t*)count8Buf.contents;
            evalTask8OnGPU(n8, tblMode, rankMode, rankBuf, evenTbl);
        }
    }

    // Evaluate Task12 array already resident in task12Buf[0..numTask12-1]
    void evalTask12OnGPU(uint32_t numTask12, int tblMode, int rankMode, id<MTLBuffer> rankBuf, id<MTLBuffer> evenTbl) {
        if (numTask12 == 0) return;
        ensureBuf(task10Buf, task10Cap, (size_t)MAX_EXP_OUT * sizeof(Task10));
        for (uint32_t off = 0; off < numTask12; off += EXP_CHUNK) {
            uint32_t cnt = min(EXP_CHUNK, numTask12 - off);
            ExpandParams ep{off, cnt, MAX_EXP_OUT, 0u};
            *(uint32_t*)count10Buf.contents = 0u;
            {
                @autoreleasepool {
                    id<MTLCommandBuffer> cb = [ctx.queue commandBuffer];
                    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                    [enc setComputePipelineState:ctx.psoExp12to10];
                    [enc setBytes:&ep length:sizeof(ep) atIndex:0];
                    [enc setBuffer:task12Buf offset:0 atIndex:1];
                    [enc setBuffer:pairCompatBuf offset:0 atIndex:2];
                    [enc setBuffer:task10Buf offset:0 atIndex:3];
                    [enc setBuffer:count10Buf offset:0 atIndex:4];
                    [enc setBuffer:overflowBuf offset:0 atIndex:5];
                    NSUInteger tg = min((NSUInteger)256, ctx.psoExp12to10.maxTotalThreadsPerThreadgroup);
                    [enc dispatchThreads:MTLSizeMake(cnt, 1, 1) threadsPerThreadgroup:MTLSizeMake(tg, 1, 1)];
                    [enc endEncoding];
                    [cb commit];
                    [cb waitUntilCompleted];
                }
            }
            if (*(uint32_t*)overflowBuf.contents != 0u) {
                cerr << "FATAL: expand2_12to10 overflow!\n"; exit(1);
            }
            uint32_t n10 = *(uint32_t*)count10Buf.contents;
            evalTask10OnGPU(n10, tblMode, rankMode, rankBuf, evenTbl);
        }
    }

    uint64_t solve(double& sEven, double& sOdd, uint32_t& globalMaxVal, size_t& peakTableBytes, bool verbose = false) {
        sEven = 0; sOdd = 0; globalMaxVal = 0; peakTableBytes = 0;
        uint64_t grandTotal = 0;

        for (int r = rMin; r <= rMax; r++) {
            int k = M - 2 * r;
            int rankMode = (C[r] > 65535) ? 1 : 0;
            id<MTLBuffer> rankBuf = (rankMode == 0) ? rankOfMask16Buf : rankOfMask32Buf;
            // Choose odd strategy:
            // k < 4:   CPU
            // 4..8:    CPU -> FC4 -> GPU dfsOddFC4
            // 9:       CPU -> FC6 -> GPU dfsOddFC6
            // 10..12:  CPU -> Task8 -> GPU expand2_8to6 -> dfsOddFC6
            // 13:      CPU -> Task10 -> GPU expand2_10to8 -> expand2_8to6 -> dfsOddFC6
            // 14..15:  CPU -> Task12 -> GPU expand2_12to10 -> expand2_10to8 -> expand2_8to6 -> dfsOddFC6
            const char* modeName = (k < 4) ? "CPU" : (k <= 8) ? "FC4" : (k == 9) ? "FC6" :
                                   (k <= 12) ? "E8->FC6" : (k == 13) ? "E10->FC6" : "E12->FC6";

            vector<uint32_t> masks;
            masks.reserve(C[r]);
            for (uint32_t mask = 0; mask < (1u << M); mask++) {
                if (__builtin_popcount(mask) == 2 * r) masks.push_back(mask);
            }

            size_t rowsPerBatch = max((size_t)16, min(masks.size(), (size_t)(2000000 / max(1, C[r]))));
            size_t totalBatches = (masks.size() + rowsPerBatch - 1) / rowsPerBatch;

            auto tr0 = chrono::high_resolution_clock::now();
            double rEven = 0, rOdd = 0;
            size_t batchNum = 0;

            for (size_t bStart = 0; bStart < masks.size(); bStart += rowsPerBatch) {
                batchNum++;
                @autoreleasepool {
                    size_t bEnd = min(masks.size(), bStart + rowsPerBatch);
                    size_t bRows = bEnd - bStart;

                    vector<vector<uint64_t>> batchDmasks(bRows);
                    atomic<size_t> nextRow{0};
                    {
                        vector<thread> threads;
                        for (int t = 0; t < numThreads; t++) {
                            threads.emplace_back([&]() {
                                while (true) {
                                    size_t i = nextRow.fetch_add(1, memory_order_relaxed);
                                    if (i >= bRows) break;
                                    collectEForMask(masks[bStart + i], 0, batchDmasks[i]);
                                }
                            });
                        }
                        for (auto& th : threads) th.join();
                    }

                    vector<uint32_t> activeMasks;
                    vector<size_t> activeIdx;
                    size_t totalDmasks = 0;
                    for (size_t i = 0; i < bRows; i++) {
                        if (!batchDmasks[i].empty()) {
                            activeMasks.push_back(masks[bStart + i]);
                            activeIdx.push_back(i);
                            totalDmasks += batchDmasks[i].size();
                        }
                    }
                    if (activeMasks.empty()) continue;

                    uint32_t totalTblElems = (uint32_t)(activeMasks.size() * (size_t)C[r]);
                    size_t tblBytes32 = (size_t)totalTblElems * sizeof(uint32_t);
                    size_t tblBytes16 = (size_t)totalTblElems * sizeof(uint16_t);
                    size_t tblBytes8 = (size_t)totalTblElems * sizeof(uint8_t);
                    if (tblBytes16 > peakTableBytes) peakTableBytes = tblBytes16;

                    auto t0 = chrono::high_resolution_clock::now();
                    ensureBuf(evenTableBuf, evenTableCap, tblBytes32);
                    ensureBuf(evenTable16Buf, evenTable16Cap, tblBytes16);
                    ensureBuf(evenTable8Buf, evenTable8Cap, tblBytes8);
                    uint32_t* tblPtr = (uint32_t*)evenTableBuf.contents;
                    uint32_t* mvPtr = (uint32_t*)maxValBuf.contents;
                    *mvPtr = 0;
                    memset(tblPtr, 0, tblBytes32);

                    vector<EvenTask> evenTasks;
                    bool expandOne = (r >= 2 && totalDmasks < 40000);
                    int pairsForKernel = expandOne ? (r - 1) : r;
                    for (size_t ai = 0; ai < activeMasks.size(); ai++) {
                        uint32_t baseRow = (uint32_t)(ai * (size_t)C[r]);
                        const auto& dms = batchDmasks[activeIdx[ai]];
                        if (r == 0) {
                            tblPtr[baseRow] += (uint32_t)dms.size();
                        } else if (!expandOne) {
                            for (uint64_t dm : dms) evenTasks.push_back({dm, baseRow, 0u, 0, (uint16_t)r});
                        } else {
                            for (uint64_t dm : dms) {
                                uint32_t availA = fullMask;
                                int cntA = M, need = r << 1;
                                while (cntA >= need) {
                                    int a = __builtin_ctz(availA); availA &= availA - 1; cntA--;
                                    uint32_t conf = (uint32_t)(dm >> (a + 1)) | ((uint32_t)dm << a);
                                    uint32_t availB = availA & ~conf;
                                    uint32_t baseMask = 1u << a;
                                    while (availB) {
                                        int b = __builtin_ctz(availB); availB &= availB - 1;
                                        uint64_t nextD = dm | (1ULL << (a + b + 1)) | (1ULL << (b - a));
                                        evenTasks.push_back({nextD, baseRow, baseMask | (1u << b), (uint16_t)(a + 1), (uint16_t)(r - 1)});
                                    }
                                }
                            }
                        }
                    }

                    // Launch Pure-Register GPU Even + CompactAndMax
                    id<MTLCommandBuffer> cbEven = [ctx.queue commandBuffer];
                    if (!evenTasks.empty()) {
                        if (pairsForKernel < 1 || pairsForKernel > 7) {
                            cerr << "FATAL: unsupported pairsForKernel=" << pairsForKernel << "\n"; exit(1);
                        }
                        EvenParams ep{fullMask, (uint32_t)evenTasks.size()};
                        ensureBuf(evenTasksBuf, evenTasksCap, evenTasks.size() * sizeof(EvenTask));
                        memcpy(evenTasksBuf.contents, evenTasks.data(), evenTasks.size() * sizeof(EvenTask));
                        id<MTLComputeCommandEncoder> enc = [cbEven computeCommandEncoder];
                        id<MTLComputePipelineState> pso = ctx.psoEvenR[pairsForKernel][rankMode];
                        [enc setComputePipelineState:pso];
                        [enc setBytes:&ep length:sizeof(ep) atIndex:0];
                        [enc setBuffer:evenTasksBuf offset:0 atIndex:1];
                        [enc setBuffer:rankBuf offset:0 atIndex:2];
                        [enc setBuffer:evenTableBuf offset:0 atIndex:3];
                        NSUInteger tg = min((NSUInteger)256, pso.maxTotalThreadsPerThreadgroup);
                        [enc dispatchThreads:MTLSizeMake(evenTasks.size(), 1, 1)
                       threadsPerThreadgroup:MTLSizeMake(tg, 1, 1)];
                        [enc endEncoding];
                    }
                    {
                        id<MTLComputeCommandEncoder> enc = [cbEven computeCommandEncoder];
                        [enc setComputePipelineState:ctx.psoCompact];
                        [enc setBuffer:evenTableBuf offset:0 atIndex:0];
                        [enc setBuffer:evenTable16Buf offset:0 atIndex:1];
                        [enc setBuffer:evenTable8Buf offset:0 atIndex:2];
                        [enc setBuffer:maxValBuf offset:0 atIndex:3];
                        [enc setBytes:&totalTblElems length:sizeof(uint32_t) atIndex:4];
                        NSUInteger tg = min((NSUInteger)256, ctx.psoCompact.maxTotalThreadsPerThreadgroup);
                        [enc dispatchThreads:MTLSizeMake(totalTblElems, 1, 1)
                       threadsPerThreadgroup:MTLSizeMake(tg, 1, 1)];
                        [enc endEncoding];
                    }
                    [cbEven commit];

                    // OVERLAP: Generate shallow CPU tasks (<= 4 levels!) on 10 CPU threads WHILE GPU builds Even!
                    vector<FC4Task> fc4Tasks;
                    vector<FC6Task> fc6Tasks;
                    vector<Task8> stage8Tasks;
                    vector<Task10> stage10Tasks;
                    vector<Task12> stage12Tasks;

                    if (k >= 4) {
                        atomic<size_t> nextA{0};
                        auto runParallel = [&](auto fn) {
                            vector<thread> threads;
                            for (int t = 0; t < numThreads; t++) {
                                threads.emplace_back([&, t]() {
                                    int eList[20]; uint32_t av[20];
                                    while (true) {
                                        size_t ai = nextA.fetch_add(1, memory_order_relaxed);
                                        if (ai >= activeMasks.size()) break;
                                        uint32_t maskTE = fullMask ^ activeMasks[ai];
                                        int p = 0; uint32_t tmp = maskTE;
                                        while (tmp) { eList[p] = __builtin_ctz(tmp); av[p] = fullMask; p++; tmp &= tmp - 1; }
                                        fn(t, eList, av, (uint32_t)(ai * (size_t)C[r]));
                                    }
                                });
                            }
                            for (auto& th : threads) th.join();
                        };

                        if (k <= 8) {
                            vector<vector<FC4Task>> perThread(numThreads);
                            runParallel([&](int t, int* eList, uint32_t* av, uint32_t rowOff) {
                                genFC4Tasks(k, eList, av, fullMask, rowOff, perThread[t]);
                            });
                            size_t tot = 0; for (auto& v : perThread) tot += v.size();
                            fc4Tasks.reserve(tot);
                            for (auto& v : perThread) fc4Tasks.insert(fc4Tasks.end(), v.begin(), v.end());
                        } else if (k == 9) {
                            vector<vector<FC6Task>> perThread(numThreads);
                            runParallel([&](int t, int* eList, uint32_t* av, uint32_t rowOff) {
                                genFC6Tasks(k, eList, av, fullMask, rowOff, perThread[t]);
                            });
                            size_t tot = 0; for (auto& v : perThread) tot += v.size();
                            fc6Tasks.reserve(tot);
                            for (auto& v : perThread) fc6Tasks.insert(fc6Tasks.end(), v.begin(), v.end());
                        } else if (k <= 12) {
                            vector<vector<Task8>> perThread(numThreads);
                            runParallel([&](int t, int* eList, uint32_t* av, uint32_t rowOff) {
                                genStageTasks<8, Task8>(k, eList, av, fullMask, rowOff, perThread[t]);
                            });
                            size_t tot = 0; for (auto& v : perThread) tot += v.size();
                            stage8Tasks.reserve(tot);
                            for (auto& v : perThread) stage8Tasks.insert(stage8Tasks.end(), v.begin(), v.end());
                        } else if (k == 13) {
                            vector<vector<Task10>> perThread(numThreads);
                            runParallel([&](int t, int* eList, uint32_t* av, uint32_t rowOff) {
                                genStageTasks<10, Task10>(k, eList, av, fullMask, rowOff, perThread[t]);
                            });
                            size_t tot = 0; for (auto& v : perThread) tot += v.size();
                            stage10Tasks.reserve(tot);
                            for (auto& v : perThread) stage10Tasks.insert(stage10Tasks.end(), v.begin(), v.end());
                        } else {
                            vector<vector<Task12>> perThread(numThreads);
                            runParallel([&](int t, int* eList, uint32_t* av, uint32_t rowOff) {
                                genStageTasks<12, Task12>(k, eList, av, fullMask, rowOff, perThread[t]);
                            });
                            size_t tot = 0; for (auto& v : perThread) tot += v.size();
                            stage12Tasks.reserve(tot);
                            for (auto& v : perThread) stage12Tasks.insert(stage12Tasks.end(), v.begin(), v.end());
                        }
                    }

                    [cbEven waitUntilCompleted];
                    uint32_t partMax = *mvPtr;
                    if (partMax > globalMaxVal) globalMaxVal = partMax;
                    int tblMode = (partMax <= 255u) ? 0 : (partMax <= 65535u) ? 1 : 2;
                    id<MTLBuffer> evenTbl = (tblMode == 0) ? evenTable8Buf : (tblMode == 1) ? evenTable16Buf : evenTableBuf;
                    auto t1 = chrono::high_resolution_clock::now();

                    uint64_t batchTotal = 0;
                    *(uint64_t*)batchTotalBuf.contents = 0ULL;
                    *(uint32_t*)overflowBuf.contents = 0u;

                    if (k < 4) {
                        for (size_t ai = 0; ai < activeMasks.size(); ai++) {
                            uint32_t maskTE = fullMask ^ activeMasks[ai];
                            int eList[4]; uint32_t av[4]; int p = 0; uint32_t tmp = maskTE;
                            while (tmp) { eList[p] = __builtin_ctz(tmp); av[p] = fullMask; p++; tmp &= tmp - 1; }
                            evalSmallKCPU(k, eList, av, fullMask, tblPtr + ai * (size_t)C[r], batchTotal);
                        }
                    } else if (k <= 8 && !fc4Tasks.empty()) {
                        const size_t CHUNK = 2000000;
                        for (size_t off = 0; off < fc4Tasks.size(); off += CHUNK) {
                            size_t cnt = min(CHUNK, fc4Tasks.size() - off);
                            size_t numGroups = (cnt + 255) / 256;
                            uint32_t uCnt = (uint32_t)cnt;
                            ensureBuf(fcTasksBuf, fcTasksCap, cnt * sizeof(FC4Task));
                            ensureBuf(resultsBuf, resultsCap, numGroups * sizeof(uint64_t));
                            memcpy(fcTasksBuf.contents, fc4Tasks.data() + off, cnt * sizeof(FC4Task));

                            id<MTLCommandBuffer> cb = [ctx.queue commandBuffer];
                            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                            [enc setComputePipelineState:ctx.psoFC4[tblMode][rankMode]];
                            [enc setBytes:&uCnt length:sizeof(uint32_t) atIndex:0];
                            [enc setBuffer:fcTasksBuf offset:0 atIndex:1];
                            [enc setBuffer:pairCompatBuf offset:0 atIndex:2];
                            [enc setBuffer:rankBuf offset:0 atIndex:3];
                            [enc setBuffer:evenTbl offset:0 atIndex:4];
                            [enc setBuffer:resultsBuf offset:0 atIndex:5];
                            [enc dispatchThreadgroups:MTLSizeMake(numGroups, 1, 1)
                                threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                            [enc endEncoding];
                            [cb commit];
                            [cb waitUntilCompleted];

                            const uint64_t* res = (const uint64_t*)resultsBuf.contents;
                            for (size_t i = 0; i < numGroups; i++) batchTotal += res[i];
                        }
                    } else if (k == 9 && !fc6Tasks.empty()) {
                        const size_t CHUNK = 2000000;
                        for (size_t off = 0; off < fc6Tasks.size(); off += CHUNK) {
                            size_t cnt = min(CHUNK, fc6Tasks.size() - off);
                            size_t numGroups = (cnt + 255) / 256;
                            *(uint32_t*)countBuf.contents = (uint32_t)cnt;
                            ensureBuf(fcTasksBuf, fcTasksCap, cnt * sizeof(FC6Task));
                            ensureBuf(resultsBuf, resultsCap, numGroups * sizeof(uint64_t));
                            memcpy(fcTasksBuf.contents, fc6Tasks.data() + off, cnt * sizeof(FC6Task));

                            id<MTLCommandBuffer> cb = [ctx.queue commandBuffer];
                            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                            [enc setComputePipelineState:ctx.psoFC6[tblMode][rankMode]];
                            [enc setBuffer:countBuf offset:0 atIndex:0];
                            [enc setBuffer:fcTasksBuf offset:0 atIndex:1];
                            [enc setBuffer:pairCompatBuf offset:0 atIndex:2];
                            [enc setBuffer:rankBuf offset:0 atIndex:3];
                            [enc setBuffer:evenTbl offset:0 atIndex:4];
                            [enc setBuffer:resultsBuf offset:0 atIndex:5];
                            [enc dispatchThreadgroups:MTLSizeMake(numGroups, 1, 1)
                                threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                            [enc endEncoding];
                            [cb commit];
                            [cb waitUntilCompleted];

                            const uint64_t* res = (const uint64_t*)resultsBuf.contents;
                            for (size_t i = 0; i < numGroups; i++) batchTotal += res[i];
                        }
                    } else if (k >= 10 && k <= 12 && !stage8Tasks.empty()) {
                        ensureBuf(task8Buf, task8Cap, stage8Tasks.size() * sizeof(Task8));
                        memcpy(task8Buf.contents, stage8Tasks.data(), stage8Tasks.size() * sizeof(Task8));
                        evalTask8OnGPU((uint32_t)stage8Tasks.size(), tblMode, rankMode, rankBuf, evenTbl);
                        batchTotal = *(uint64_t*)batchTotalBuf.contents;
                    } else if (k == 13 && !stage10Tasks.empty()) {
                        ensureBuf(task10Buf, task10Cap, stage10Tasks.size() * sizeof(Task10));
                        memcpy(task10Buf.contents, stage10Tasks.data(), stage10Tasks.size() * sizeof(Task10));
                        evalTask10OnGPU((uint32_t)stage10Tasks.size(), tblMode, rankMode, rankBuf, evenTbl);
                        batchTotal = *(uint64_t*)batchTotalBuf.contents;
                    } else if (k >= 14 && !stage12Tasks.empty()) {
                        ensureBuf(task12Buf, task12Cap, stage12Tasks.size() * sizeof(Task12));
                        memcpy(task12Buf.contents, stage12Tasks.data(), stage12Tasks.size() * sizeof(Task12));
                        evalTask12OnGPU((uint32_t)stage12Tasks.size(), tblMode, rankMode, rankBuf, evenTbl);
                        batchTotal = *(uint64_t*)batchTotalBuf.contents;
                    }

                    auto t2 = chrono::high_resolution_clock::now();
                    rEven += chrono::duration<double>(t1 - t0).count();
                    rOdd += chrono::duration<double>(t2 - t1).count();
                    grandTotal += batchTotal;

                    if (verbose && totalBatches >= 200 && (batchNum % (totalBatches / 8) == 0)) {
                        cout << "    [r=" << r << " batch " << batchNum << "/" << totalBatches
                             << "] rEven=" << fixed << setprecision(1) << rEven
                             << "s rOdd=" << rOdd << "s maxV=" << globalMaxVal
                             << " partial=" << grandTotal << flush << endl;
                    }
                }
            }
            sEven += rEven;
            sOdd += rOdd;
            if (verbose) {
                auto tr1 = chrono::high_resolution_clock::now();
                cout << "  [r=" << r << " k=" << k << " " << modeName
                     << " C=" << C[r] << " batches=" << totalBatches
                     << "] even=" << fixed << setprecision(2) << rEven << "s odd=" << rOdd
                     << "s wall=" << chrono::duration<double>(tr1 - tr0).count()
                     << "s maxV=" << globalMaxVal << " partial=" << grandTotal << flush << endl;
            }
        }
        return grandTotal;
    }
};

int main(int argc, char** argv) {
    int numThreads = thread::hardware_concurrency();
    int minM = 15, maxM = 17;
    bool verbose = false;
    if (argc > 1) minM = atoi(argv[1]);
    if (argc > 2) maxM = atoi(argv[2]);
    if (argc > 3) verbose = (atoi(argv[3]) != 0);

    @autoreleasepool {
        MetalContext ctx;
        cout << "RowStream-v3 Metal GPU on " << [[ctx.dev name] UTF8String]
             << " (" << numThreads << " CPU helper threads), m=" << minM << ".." << maxM << endl;

        vector<pair<int, uint64_t>> known = {
            {11, 876579ULL},
            {12, 8551800ULL},
            {13, 79595269ULL},
            {14, 764804085ULL},
            {15, 8905825760ULL},
            {16, 112166089619ULL},
            {17, 1423772212734ULL},
            {18, 18899139965067ULL},
            {19, 0ULL}
        };

        for (auto& kv : known) {
            int m = kv.first;
            if (m < minM || m > maxM) continue;
            auto t0 = chrono::high_resolution_clock::now();
            RowStreamMetalV3 solver(ctx, m, numThreads);
            double sEven = 0, sOdd = 0;
            uint32_t maxV = 0;
            size_t peakBytes = 0;
            uint64_t ans = solver.solve(sEven, sOdd, maxV, peakBytes, verbose);
            auto t1 = chrono::high_resolution_clock::now();
            double sTot = chrono::duration<double>(t1 - t0).count();

            __uint128_t a033148 = ((__uint128_t)ans) << m;

            cout << "n=" << setw(2) << (4*m+1) << " (m=" << setw(2) << m
                 << "): A260189=" << ans;
            if (kv.second) {
                cout << (ans == kv.second ? " [OK]" : " [FAIL exp=" + to_string(kv.second) + "]");
            }
            cout << " | A033148=" << u128ToString(a033148)
                 << " | peakTbl16=" << fixed << setprecision(2) << (peakBytes / (1024.0 * 1024.0)) << "MB"
                 << " | maxV>255:" << maxV
                 << " | even=" << setprecision(3) << sEven << "s"
                 << " | odd=" << sOdd << "s"
                 << " | total=" << sTot << "s" << endl;
        }
    }
    return 0;
}
