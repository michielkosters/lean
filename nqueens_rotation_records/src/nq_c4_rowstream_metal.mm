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

using namespace std;

// RowStream-FC4/FC6 Metal GPU Solver for A260189(4m+1)
// - Row-Streaming Fixed-T_E: streams batches of ~3.8 MB (100% L2/SLC resident, < 20 MB total RAM even at n=73!)
// - Adaptive uint8_t / uint16_t hot table (zero overflow branches, exact maxVal < 65535 verified)
// - Pure 32-bit register GPU kernels:
//   * dfsOddFC4 (for 4 <= k <= 8): 4-level unrolled pairCompat forward-checking
//   * dfsOddFC6 (for k >= 9):      6-level unrolled pairCompat forward-checking
// - Zero 64-bit math in odd kernels, 32 KB pairCompat in GPU constant cache, 256-wide threadgroup reduction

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

kernel void dfsEvenOKernel(
    constant EvenParams& P [[buffer(0)]],
    device const EvenTask* tasks [[buffer(1)]],
    device const ushort* rankOfMask [[buffer(2)]],
    device atomic_uint* evenTable [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= P.numTasks) return;
    EvenTask tk = tasks[tid];
    uint fullMask = P.fullMask;
    uint baseRow = tk.baseRowOffset;

    if (tk.pairsLeft == 1u) {
        uint availA = (~tk.maskO) & fullMask & (~((1u << tk.minA) - 1u));
        int cntA = popcount(availA);
        while (cntA >= 2) {
            uint a = ctz(availA);
            availA &= availA - 1u;
            cntA--;
            uint conf = (uint)(tk.dmask >> (a + 1u)) | (uint)(tk.dmask << a);
            uint availB = availA & ~conf;
            uint bm = tk.maskO | (1u << a);
            while (availB != 0u) {
                uint b = ctz(availB);
                availB &= availB - 1u;
                uint col = rankOfMask[bm | (1u << b)];
                atomic_fetch_add_explicit(&evenTable[baseRow + col], 1u, memory_order_relaxed);
            }
        }
        return;
    }

    uint s_availA[8];
    uint s_availB[8];
    uint s_baseMask[8];
    ulong s_dmask[8];
    uchar s_a[8];
    uchar s_pairs[8];
    int s_cntA[8];

    int sp = 0;
    {
        uint avA = (~tk.maskO) & fullMask & (~((1u << tk.minA) - 1u));
        int cntA = popcount(avA);
        if (cntA < (int)(tk.pairsLeft << 1)) return;
        s_availA[0] = avA;
        s_availB[0] = 0u;
        s_baseMask[0] = tk.maskO;
        s_dmask[0] = tk.dmask;
        s_a[0] = 0;
        s_pairs[0] = (uchar)tk.pairsLeft;
        s_cntA[0] = cntA;
    }

    while (sp >= 0) {
        if (s_availB[sp] == 0u) {
            int need = (int)(s_pairs[sp] << 1);
            if (s_cntA[sp] < need) { sp--; continue; }
            uint avA = s_availA[sp];
            uint a = ctz(avA);
            avA &= avA - 1u;
            s_availA[sp] = avA;
            s_cntA[sp]--;
            ulong dm = s_dmask[sp];
            uint conf = (uint)(dm >> (a + 1u)) | (uint)(dm << a);
            s_availB[sp] = avA & ~conf;
            s_a[sp] = (uchar)a;
            continue;
        }
        uint avB = s_availB[sp];
        uint b = ctz(avB);
        avB &= avB - 1u;
        s_availB[sp] = avB;

        uint a = s_a[sp];
        uint nextMaskO = s_baseMask[sp] | (1u << a) | (1u << b);
        ulong nextD = s_dmask[sp] | (1UL << (a + b + 1u)) | (1UL << (b - a));
        uint nextPairs = s_pairs[sp] - 1u;
        uint nextMinA = a + 1u;

        if (nextPairs == 1u) {
            uint availA = (~nextMaskO) & fullMask & (~((1u << nextMinA) - 1u));
            int cntA = popcount(availA);
            while (cntA >= 2) {
                uint a2 = ctz(availA);
                availA &= availA - 1u;
                cntA--;
                uint conf = (uint)(nextD >> (a2 + 1u)) | (uint)(nextD << a2);
                uint availB2 = availA & ~conf;
                uint bm2 = nextMaskO | (1u << a2);
                while (availB2 != 0u) {
                    uint b2 = ctz(availB2);
                    availB2 &= availB2 - 1u;
                    uint col = rankOfMask[bm2 | (1u << b2)];
                    atomic_fetch_add_explicit(&evenTable[baseRow + col], 1u, memory_order_relaxed);
                }
            }
        } else {
            uint availA = (~nextMaskO) & fullMask & (~((1u << nextMinA) - 1u));
            int cntA = popcount(availA);
            if (cntA >= (int)(nextPairs << 1)) {
                sp++;
                s_availA[sp] = availA;
                s_availB[sp] = 0u;
                s_baseMask[sp] = nextMaskO;
                s_dmask[sp] = nextD;
                s_a[sp] = 0;
                s_pairs[sp] = (uchar)nextPairs;
                s_cntA[sp] = cntA;
            }
        }
    }
}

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

template <typename T>
inline void dfsOddFC4Impl(
    constant uint& numTasks,
    device const FC4Task* tasks,
    constant uint* pairCompat,
    device const ushort* rankOfMask,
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

        while (a0 != 0u) {
            uint o0 = ctz(a0); a0 &= a0 - 1u;
            uint p0 = e0 * 400u + o0 * 20u;
            uint b1 = a1 & pairCompat[p0 + e1]; if (b1 == 0u) continue;
            uint b2 = a2 & pairCompat[p0 + e2]; if (b2 == 0u) continue;
            uint b3 = a3 & pairCompat[p0 + e3]; if (b3 == 0u) continue;
            uint c0 = baseCompO ^ (1u << o0);

            while (b1 != 0u) {
                uint o1 = ctz(b1); b1 &= b1 - 1u;
                uint p1 = e1 * 400u + o1 * 20u;
                uint d2 = b2 & pairCompat[p1 + e2]; if (d2 == 0u) continue;
                uint d3 = b3 & pairCompat[p1 + e3]; if (d3 == 0u) continue;
                uint c1 = c0 ^ (1u << o1);

                while (d2 != 0u) {
                    uint o2 = ctz(d2); d2 &= d2 - 1u;
                    uint f3 = d3 & pairCompat[e2 * 400u + o2 * 20u + e3];
                    if (f3 != 0u) {
                        uint c2 = c1 ^ (1u << o2);
                        while (f3 != 0u) {
                            uint o3 = ctz(f3); f3 &= f3 - 1u;
                            total += (uint)rowPtr[rankOfMask[c2 ^ (1u << o3)]];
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

template <typename T>
inline void dfsOddFC6Impl(
    constant uint& numTasks,
    device const FC6Task* tasks,
    constant uint* pairCompat,
    device const ushort* rankOfMask,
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

        while (a0 != 0u) {
            uint o0 = ctz(a0); a0 &= a0 - 1u;
            uint p0 = e0 * 400u + o0 * 20u;
            uint b1 = a1 & pairCompat[p0 + e1]; if (b1 == 0u) continue;
            uint b2 = a2 & pairCompat[p0 + e2]; if (b2 == 0u) continue;
            uint b3 = a3 & pairCompat[p0 + e3]; if (b3 == 0u) continue;
            uint b4 = a4 & pairCompat[p0 + e4]; if (b4 == 0u) continue;
            uint b5 = a5 & pairCompat[p0 + e5]; if (b5 == 0u) continue;
            uint c0 = baseCompO ^ (1u << o0);

            while (b1 != 0u) {
                uint o1 = ctz(b1); b1 &= b1 - 1u;
                uint p1 = e1 * 400u + o1 * 20u;
                uint d2 = b2 & pairCompat[p1 + e2]; if (d2 == 0u) continue;
                uint d3 = b3 & pairCompat[p1 + e3]; if (d3 == 0u) continue;
                uint d4 = b4 & pairCompat[p1 + e4]; if (d4 == 0u) continue;
                uint d5 = b5 & pairCompat[p1 + e5]; if (d5 == 0u) continue;
                uint c1 = c0 ^ (1u << o1);

                uint sub = 0u;
                while (d2 != 0u) {
                    uint o2 = ctz(d2); d2 &= d2 - 1u;
                    uint p2 = e2 * 400u + o2 * 20u;
                    uint f3 = d3 & pairCompat[p2 + e3]; if (f3 == 0u) continue;
                    uint f4 = d4 & pairCompat[p2 + e4]; if (f4 == 0u) continue;
                    uint f5 = d5 & pairCompat[p2 + e5]; if (f5 == 0u) continue;
                    uint c2 = c1 ^ (1u << o2);

                    while (f3 != 0u) {
                        uint o3 = ctz(f3); f3 &= f3 - 1u;
                        uint p3 = e3 * 400u + o3 * 20u;
                        uint g4 = f4 & pairCompat[p3 + e4]; if (g4 == 0u) continue;
                        uint g5 = f5 & pairCompat[p3 + e5]; if (g5 == 0u) continue;
                        uint c3 = c2 ^ (1u << o3);

                        while (g4 != 0u) {
                            uint o4 = ctz(g4); g4 &= g4 - 1u;
                            uint h5 = g5 & pairCompat[e4 * 400u + o4 * 20u + e5];
                            if (h5 != 0u) {
                                uint c4 = c3 ^ (1u << o4);
                                while (h5 != 0u) {
                                    uint o5 = ctz(h5); h5 &= h5 - 1u;
                                    sub += (uint)rowPtr[rankOfMask[c4 ^ (1u << o5)]];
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

kernel void dfsOddFC4_u8(
    constant uint& numTasks [[buffer(0)]],
    device const FC4Task* tasks [[buffer(1)]],
    constant uint* pairCompat [[buffer(2)]],
    device const ushort* rankOfMask [[buffer(3)]],
    device const uchar* evenTable [[buffer(4)]],
    device ulong* groupResults [[buffer(5)]],
    uint tid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]],
    uint gid [[threadgroup_position_in_grid]])
{
    threadgroup ulong tgSum[256];
    dfsOddFC4Impl<uchar>(numTasks, tasks, pairCompat, rankOfMask, evenTable, groupResults, tid, lid, gid, tgSum);
}

kernel void dfsOddFC4_u16(
    constant uint& numTasks [[buffer(0)]],
    device const FC4Task* tasks [[buffer(1)]],
    constant uint* pairCompat [[buffer(2)]],
    device const ushort* rankOfMask [[buffer(3)]],
    device const ushort* evenTable [[buffer(4)]],
    device ulong* groupResults [[buffer(5)]],
    uint tid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]],
    uint gid [[threadgroup_position_in_grid]])
{
    threadgroup ulong tgSum[256];
    dfsOddFC4Impl<ushort>(numTasks, tasks, pairCompat, rankOfMask, evenTable, groupResults, tid, lid, gid, tgSum);
}

kernel void dfsOddFC6_u8(
    constant uint& numTasks [[buffer(0)]],
    device const FC6Task* tasks [[buffer(1)]],
    constant uint* pairCompat [[buffer(2)]],
    device const ushort* rankOfMask [[buffer(3)]],
    device const uchar* evenTable [[buffer(4)]],
    device ulong* groupResults [[buffer(5)]],
    uint tid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]],
    uint gid [[threadgroup_position_in_grid]])
{
    threadgroup ulong tgSum[256];
    dfsOddFC6Impl<uchar>(numTasks, tasks, pairCompat, rankOfMask, evenTable, groupResults, tid, lid, gid, tgSum);
}

kernel void dfsOddFC6_u16(
    constant uint& numTasks [[buffer(0)]],
    device const FC6Task* tasks [[buffer(1)]],
    constant uint* pairCompat [[buffer(2)]],
    device const ushort* rankOfMask [[buffer(3)]],
    device const ushort* evenTable [[buffer(4)]],
    device ulong* groupResults [[buffer(5)]],
    uint tid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]],
    uint gid [[threadgroup_position_in_grid]])
{
    threadgroup ulong tgSum[256];
    dfsOddFC6Impl<ushort>(numTasks, tasks, pairCompat, rankOfMask, evenTable, groupResults, tid, lid, gid, tgSum);
}
)METAL";

struct MetalContext {
    id<MTLDevice> dev;
    id<MTLCommandQueue> queue;
    id<MTLComputePipelineState> psoEven;
    id<MTLComputePipelineState> psoCompact;
    id<MTLComputePipelineState> psoFC4u8, psoFC4u16;
    id<MTLComputePipelineState> psoFC6u8, psoFC6u16;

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
        psoEven = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"dfsEvenOKernel"] error:&err];
        psoCompact = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"compactAndMax"] error:&err];
        psoFC4u8 = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"dfsOddFC4_u8"] error:&err];
        psoFC4u16 = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"dfsOddFC4_u16"] error:&err];
        psoFC6u8 = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"dfsOddFC6_u8"] error:&err];
        psoFC6u16 = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"dfsOddFC6_u16"] error:&err];
        if (!psoEven || !psoCompact || !psoFC4u8 || !psoFC4u16 || !psoFC6u8 || !psoFC6u16) {
            cerr << "PSO error\n"; exit(1);
        }
    }
};

struct RowStreamMetal {
    MetalContext& ctx;
    int M, numThreads;
    int rMin, rMax, kMin, kMax;
    uint32_t fullMask;

    vector<int> C;
    vector<uint16_t> rankOfMask;
    uint64_t oddDiagMask[20][20];
    uint32_t pairCompat[20 * 20 * 20];

    id<MTLBuffer> rankOfMaskBuf;
    id<MTLBuffer> pairCompatBuf;
    id<MTLBuffer> maxValBuf;
    id<MTLBuffer> evenTableBuf = nil; size_t evenTableCap = 0;
    id<MTLBuffer> evenTable16Buf = nil; size_t evenTable16Cap = 0;
    id<MTLBuffer> evenTable8Buf = nil; size_t evenTable8Cap = 0;
    id<MTLBuffer> evenTasksBuf = nil; size_t evenTasksCap = 0;
    id<MTLBuffer> fcTasksBuf = nil; size_t fcTasksCap = 0;
    id<MTLBuffer> resultsBuf = nil; size_t resultsCap = 0;

    RowStreamMetal(MetalContext& c, int m, int threads) : ctx(c), M(m), numThreads(threads) {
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
                if (r >= rMin && r <= rMax) rankOfMask[mask] = (uint16_t)(C[r]++);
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

        rankOfMaskBuf = [ctx.dev newBufferWithBytes:rankOfMask.data()
                                             length:rankOfMask.size() * sizeof(uint16_t)
                                            options:MTLResourceStorageModeShared];
        pairCompatBuf = [ctx.dev newBufferWithBytes:pairCompat
                                             length:sizeof(pairCompat)
                                            options:MTLResourceStorageModeShared];
        maxValBuf = [ctx.dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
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
        uint32_t conf = (uint32_t)(dmask >> (a + 2)) | (uint32_t)(dmask << a);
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
        int nextE[18]; uint32_t remAv[18]; int p = 0;
        for (int i = 0; i < rem; i++) if (i != best) { nextE[p] = eList[i]; remAv[p] = av[i]; p++; }
        int nrem = rem - 1;
        uint32_t nextAv[18];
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
        int nextE[18]; uint32_t remAv[18]; int p = 0;
        for (int i = 0; i < rem; i++) if (i != best) { nextE[p] = eList[i]; remAv[p] = av[i]; p++; }
        int nrem = rem - 1;
        uint32_t nextAv[18];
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

    uint64_t solve(double& sEven, double& sOdd, uint32_t& globalMaxVal, size_t& peakTableBytes, bool verbose = false) {
        sEven = 0; sOdd = 0; globalMaxVal = 0; peakTableBytes = 0;
        uint64_t grandTotal = 0;

        for (int r = rMin; r <= rMax; r++) {
            int k = M - 2 * r;
            bool useFC6 = (k >= 9);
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
                    bool expandOne = (totalDmasks < 40000);
                    for (size_t ai = 0; ai < activeMasks.size(); ai++) {
                        uint32_t baseRow = (uint32_t)(ai * (size_t)C[r]);
                        const auto& dms = batchDmasks[activeIdx[ai]];
                        if (r == 0) {
                            tblPtr[baseRow] += (uint32_t)dms.size();
                        } else if (!expandOne || r == 1) {
                            for (uint64_t dm : dms) evenTasks.push_back({dm, baseRow, 0u, 0, (uint16_t)r});
                        } else {
                            for (uint64_t dm : dms) {
                                uint32_t availA = fullMask;
                                int cntA = M, need = r << 1;
                                while (cntA >= need) {
                                    int a = __builtin_ctz(availA); availA &= availA - 1; cntA--;
                                    uint32_t conf = (uint32_t)(dm >> (a + 1)) | (uint32_t)(dm << a);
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

                    // Launch GPU Even + CompactAndMax
                    id<MTLCommandBuffer> cbEven = [ctx.queue commandBuffer];
                    if (!evenTasks.empty()) {
                        EvenParams ep{fullMask, (uint32_t)evenTasks.size()};
                        ensureBuf(evenTasksBuf, evenTasksCap, evenTasks.size() * sizeof(EvenTask));
                        memcpy(evenTasksBuf.contents, evenTasks.data(), evenTasks.size() * sizeof(EvenTask));
                        id<MTLComputeCommandEncoder> enc = [cbEven computeCommandEncoder];
                        [enc setComputePipelineState:ctx.psoEven];
                        [enc setBytes:&ep length:sizeof(ep) atIndex:0];
                        [enc setBuffer:evenTasksBuf offset:0 atIndex:1];
                        [enc setBuffer:rankOfMaskBuf offset:0 atIndex:2];
                        [enc setBuffer:evenTableBuf offset:0 atIndex:3];
                        NSUInteger tg = min((NSUInteger)256, ctx.psoEven.maxTotalThreadsPerThreadgroup);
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

                    // OVERLAP: Generate FC4 or FC6 tasks on 10 CPU threads WHILE GPU builds Even!
                    vector<FC4Task> fc4Tasks;
                    vector<FC6Task> fc6Tasks;
                    if (k >= 4) {
                        atomic<size_t> nextA{0};
                        if (useFC6) {
                            vector<vector<FC6Task>> perThread(numThreads);
                            vector<thread> threads;
                            for (int t = 0; t < numThreads; t++) {
                                threads.emplace_back([&, t]() {
                                    auto& buf = perThread[t];
                                    int eList[18]; uint32_t av[18];
                                    while (true) {
                                        size_t ai = nextA.fetch_add(1, memory_order_relaxed);
                                        if (ai >= activeMasks.size()) break;
                                        uint32_t maskTE = fullMask ^ activeMasks[ai];
                                        int p = 0; uint32_t tmp = maskTE;
                                        while (tmp) { eList[p] = __builtin_ctz(tmp); av[p] = fullMask; p++; tmp &= tmp - 1; }
                                        genFC6Tasks(k, eList, av, fullMask, (uint32_t)(ai * (size_t)C[r]), buf);
                                    }
                                });
                            }
                            for (auto& th : threads) th.join();
                            size_t tot = 0; for (auto& v : perThread) tot += v.size();
                            fc6Tasks.reserve(tot);
                            for (auto& v : perThread) fc6Tasks.insert(fc6Tasks.end(), v.begin(), v.end());
                        } else {
                            vector<vector<FC4Task>> perThread(numThreads);
                            vector<thread> threads;
                            for (int t = 0; t < numThreads; t++) {
                                threads.emplace_back([&, t]() {
                                    auto& buf = perThread[t];
                                    int eList[18]; uint32_t av[18];
                                    while (true) {
                                        size_t ai = nextA.fetch_add(1, memory_order_relaxed);
                                        if (ai >= activeMasks.size()) break;
                                        uint32_t maskTE = fullMask ^ activeMasks[ai];
                                        int p = 0; uint32_t tmp = maskTE;
                                        while (tmp) { eList[p] = __builtin_ctz(tmp); av[p] = fullMask; p++; tmp &= tmp - 1; }
                                        genFC4Tasks(k, eList, av, fullMask, (uint32_t)(ai * (size_t)C[r]), buf);
                                    }
                                });
                            }
                            for (auto& th : threads) th.join();
                            size_t tot = 0; for (auto& v : perThread) tot += v.size();
                            fc4Tasks.reserve(tot);
                            for (auto& v : perThread) fc4Tasks.insert(fc4Tasks.end(), v.begin(), v.end());
                        }
                    }

                    [cbEven waitUntilCompleted];
                    uint32_t partMax = *mvPtr;
                    if (partMax > globalMaxVal) globalMaxVal = partMax;
                    if (partMax >= 65535u) { cerr << "FATAL: uint16 overflow! maxVal=" << partMax << "\n"; exit(1); }
                    bool useU8 = (partMax <= 255u);
                    auto t1 = chrono::high_resolution_clock::now();

                    uint64_t batchTotal = 0;
                    if (k < 4) {
                        for (size_t ai = 0; ai < activeMasks.size(); ai++) {
                            uint32_t maskTE = fullMask ^ activeMasks[ai];
                            int eList[4]; uint32_t av[4]; int p = 0; uint32_t tmp = maskTE;
                            while (tmp) { eList[p] = __builtin_ctz(tmp); av[p] = fullMask; p++; tmp &= tmp - 1; }
                            evalSmallKCPU(k, eList, av, fullMask, tblPtr + ai * (size_t)C[r], batchTotal);
                        }
                    } else if (useFC6 && !fc6Tasks.empty()) {
                        const size_t CHUNK = 1500000;
                        for (size_t off = 0; off < fc6Tasks.size(); off += CHUNK) {
                            size_t cnt = min(CHUNK, fc6Tasks.size() - off);
                            size_t numGroups = (cnt + 255) / 256;
                            uint32_t uCnt = (uint32_t)cnt;
                            ensureBuf(fcTasksBuf, fcTasksCap, cnt * sizeof(FC6Task));
                            ensureBuf(resultsBuf, resultsCap, numGroups * sizeof(uint64_t));
                            memcpy(fcTasksBuf.contents, fc6Tasks.data() + off, cnt * sizeof(FC6Task));

                            id<MTLCommandBuffer> cb = [ctx.queue commandBuffer];
                            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                            [enc setComputePipelineState:(useU8 ? ctx.psoFC6u8 : ctx.psoFC6u16)];
                            [enc setBytes:&uCnt length:sizeof(uint32_t) atIndex:0];
                            [enc setBuffer:fcTasksBuf offset:0 atIndex:1];
                            [enc setBuffer:pairCompatBuf offset:0 atIndex:2];
                            [enc setBuffer:rankOfMaskBuf offset:0 atIndex:3];
                            [enc setBuffer:(useU8 ? evenTable8Buf : evenTable16Buf) offset:0 atIndex:4];
                            [enc setBuffer:resultsBuf offset:0 atIndex:5];
                            [enc dispatchThreadgroups:MTLSizeMake(numGroups, 1, 1)
                                threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                            [enc endEncoding];
                            [cb commit];
                            [cb waitUntilCompleted];

                            const uint64_t* res = (const uint64_t*)resultsBuf.contents;
                            for (size_t i = 0; i < numGroups; i++) batchTotal += res[i];
                        }
                    } else if (!useFC6 && !fc4Tasks.empty()) {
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
                            [enc setComputePipelineState:(useU8 ? ctx.psoFC4u8 : ctx.psoFC4u16)];
                            [enc setBytes:&uCnt length:sizeof(uint32_t) atIndex:0];
                            [enc setBuffer:fcTasksBuf offset:0 atIndex:1];
                            [enc setBuffer:pairCompatBuf offset:0 atIndex:2];
                            [enc setBuffer:rankOfMaskBuf offset:0 atIndex:3];
                            [enc setBuffer:(useU8 ? evenTable8Buf : evenTable16Buf) offset:0 atIndex:4];
                            [enc setBuffer:resultsBuf offset:0 atIndex:5];
                            [enc dispatchThreadgroups:MTLSizeMake(numGroups, 1, 1)
                                threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
                            [enc endEncoding];
                            [cb commit];
                            [cb waitUntilCompleted];

                            const uint64_t* res = (const uint64_t*)resultsBuf.contents;
                            for (size_t i = 0; i < numGroups; i++) batchTotal += res[i];
                        }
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
                cout << "  [r=" << r << " k=" << k << (useFC6 ? " FC6" : " FC4")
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
    int minM = 13, maxM = 16;
    bool verbose = false;
    if (argc > 1) minM = atoi(argv[1]);
    if (argc > 2) maxM = atoi(argv[2]);
    if (argc > 3) verbose = (atoi(argv[3]) != 0);

    @autoreleasepool {
        MetalContext ctx;
        cout << "RowStream-FC4/FC6 Metal GPU on " << [[ctx.dev name] UTF8String]
             << " (" << numThreads << " CPU helper threads), m=" << minM << ".." << maxM << endl;

        vector<pair<int, uint64_t>> known = {
            {11, 876579ULL},
            {12, 8551800ULL},
            {13, 79595269ULL},
            {14, 764804085ULL},
            {15, 8905825760ULL},
            {16, 112166089619ULL},
            {17, 1423772212734ULL},
            {18, 0ULL}
        };

        for (auto& kv : known) {
            int m = kv.first;
            if (m < minM || m > maxM) continue;
            auto t0 = chrono::high_resolution_clock::now();
            RowStreamMetal solver(ctx, m, numThreads);
            double sEven = 0, sOdd = 0;
            uint32_t maxV = 0;
            size_t peakBytes = 0;
            uint64_t ans = solver.solve(sEven, sOdd, maxV, peakBytes, verbose);
            auto t1 = chrono::high_resolution_clock::now();
            double sTot = chrono::duration<double>(t1 - t0).count();

            cout << "n=" << setw(2) << (4*m+1) << " (m=" << setw(2) << m
                 << "): ans=" << ans;
            if (kv.second) {
                cout << (ans == kv.second ? " [OK]" : " [FAIL exp=" + to_string(kv.second) + "]");
            }
            cout << " | peakTbl16=" << fixed << setprecision(2) << (peakBytes / (1024.0 * 1024.0)) << "MB"
                 << " | maxV>255:" << maxV
                 << " | even=" << setprecision(3) << sEven << "s"
                 << " | odd=" << sOdd << "s"
                 << " | total=" << sTot << "s" << endl;
        }
    }
    return 0;
}
