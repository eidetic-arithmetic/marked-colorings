#!/usr/bin/env python3
"""
Campaign 2 (Front A): Bridge Theorem B (Delta_4^T Delta_4 = 110 * Pi_{G_12^perp})
and Complete F_2^5 Walsh Duality on 12-Point Stahl & Marked Coloring Deficits.

Authors: Jason Gray and Nick Etz (with Gemini Neon Lead assistance, 2026-12-27)
Target walls:
  - research/marked-coloring-costs/stahl-next/Twelve-At-57.md (57 -> 58, m=13, k<=9, P<=81)
  - research/marked-coloring-costs/stahl-next/Eighty-Two.md, Pair-Graph-322.md,
    Opposite-Swaps.md (82 -> 90, surviving 421/331 nonsingleton & 511 classes)

Run:
    python3 -B stahl_delta4_attack.py
"""

from __future__ import annotations

from fractions import Fraction as Q
from itertools import combinations, product
import numpy as np


def banner(title: str) -> None:
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)


# =============================================================================
# PART 1: EXACT BRIDGE THEOREM B AT n=12 (c_12 = 110) & n=6 (c_6 = 20)
# =============================================================================
def build_delta4(n: int) -> tuple[list[tuple[int, int]], dict[tuple[int, int], int], np.ndarray, np.ndarray, np.ndarray]:
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    edge_idx = {e: k for k, e in enumerate(edges)}
    m = len(edges)

    Phi = np.zeros((m, n), dtype=float)
    for k, (i, j) in enumerate(edges):
        Phi[k, i] = 1.0
        Phi[k, j] = 1.0
    P_G = Phi @ np.linalg.inv(Phi.T @ Phi) @ Phi.T
    P_perp = np.eye(m) - P_G

    rows = []
    for a, b, c, d in combinations(range(n), 4):
        for p1, p2, m1, m2 in (
            ((a, b), (c, d), (a, c), (b, d)),
            ((a, b), (c, d), (a, d), (b, c)),
            ((a, c), (b, d), (a, d), (b, c)),
        ):
            r = np.zeros(m, dtype=float)
            r[edge_idx[p1]] += 1.0
            r[edge_idx[p2]] += 1.0
            r[edge_idx[m1]] -= 1.0
            r[edge_idx[m2]] -= 1.0
            rows.append(r)
    D4 = np.array(rows, dtype=float)

    c_n = (n - 1) * (n - 2)
    assert np.allclose(D4 @ Phi, 0.0, atol=1e-12)
    assert np.allclose(D4.T @ D4, c_n * P_perp, atol=1e-10)
    return edges, edge_idx, Phi, P_perp, D4


def gen_perfect_matchings(pts: tuple[int, ...]) -> list[tuple[tuple[int, int], ...]]:
    if not pts:
        return [()]
    a = pts[0]
    out = []
    for i in range(1, len(pts)):
        b = pts[i]
        rest = pts[1:i] + pts[i + 1:]
        for sub in gen_perfect_matchings(rest):
            out.append(((a, b),) + sub)
    return out


def verify_global_delta4_variance_theorem() -> None:
    banner("PART 1: Global Delta_4-Parseval & Johnson-Scheme Variance Theorem on KG(12,5)")

    edges12, eidx12, _, P_perp12, D4_12 = build_delta4(12)
    _, _, _, _, _ = build_delta4(6)
    print(f"  [OK] Verified Delta_4^T Delta_4 = 110 * Pi_(G_12^perp) (dim G_12 = 12, dim V_(10,2) = 54).")
    print(f"  [OK] Verified Delta_4^T Delta_4 =  20 * Pi_(G_6^perp)  (dim G_6  =  6, dim V_(4,2)  =  9).")

    matchings = gen_perfect_matchings(tuple(range(12)))
    assert len(matchings) == 10395
    m_masks = [[(1 << a) | (1 << b) for a, b in m] for m in matchings]
    all_5sets = list(combinations(range(12), 5))
    assert len(all_5sets) == 792

    def multiset_stats(mset: list[tuple[int, ...]]):
        L = len(mset)
        d = np.zeros(12, dtype=float)
        C = np.zeros(66, dtype=float)
        for s in mset:
            for x in s:
                d[x] += 1.0
            for a, b in combinations(s, 2):
                C[eidx12[(a, b)]] += 1.0
        T = np.array([L + 2.0 * (d[i] + d[j]) - 5.0 * C[k] for k, (i, j) in enumerate(edges12)])

        # Exact gauge cancellation: Delta_4(T) == -5 * Delta_4(C)
        assert np.allclose(D4_12 @ T, -5.0 * (D4_12 @ C), atol=1e-9)
        assert np.allclose(P_perp12 @ T, -5.0 * (P_perp12 @ C), atol=1e-9)

        # Verify B_{ab,cd} - B_{ac,bd} == (Delta_4 T) == -5 (Delta_4 C) on sample 4-sets
        s_sets = [frozenset(s) for s in mset]
        for U in ((0, 1, 2, 3), (0, 2, 5, 11), (1, 4, 7, 10)):
            def calc_B(e1, e2):
                e1s, e2s, Us = set(e1), set(e2), set(U)
                val = 0
                for st in s_sets:
                    if not (e1s <= st) and not (e2s <= st):
                        q = len(st & Us)
                        if q == 1:
                            val += 2
                        elif q == 2:
                            val += 5
                return val
            a, b, c, dd = U
            b1 = calc_B((a, b), (c, dd))
            b2 = calc_B((a, c), (b, dd))
            b3 = calc_B((a, dd), (b, c))
            t_diff_12 = (T[eidx12[(a, b)]] + T[eidx12[(c, dd)]]) - (T[eidx12[(a, c)]] + T[eidx12[(b, dd)]])
            t_diff_13 = (T[eidx12[(a, b)]] + T[eidx12[(c, dd)]]) - (T[eidx12[(a, dd)]] + T[eidx12[(b, c)]])
            assert abs((b1 - b2) - t_diff_12) < 1e-9
            assert abs((b1 - b3) - t_diff_13) < 1e-9

        # Exact matching retention vector R(M)
        s_masks = [sum(1 << x for x in s) for s in mset]
        R = np.zeros(len(matchings), dtype=float)
        for idx, mm in enumerate(m_masks):
            cnt = 0
            for sm in s_masks:
                if not any((sm & em) == em for em in mm):
                    cnt += 1
            R[idx] = cnt

        C_perp = P_perp12 @ C
        T_perp = P_perp12 @ T
        d4C_sq = float(np.sum((D4_12 @ C) ** 2))
        d4T_sq = float(np.sum((D4_12 @ T) ** 2))
        assert abs(d4T_sq - 25.0 * d4C_sq) < 1e-6
        assert abs(d4C_sq - 110.0 * float(np.sum(C_perp ** 2))) < 1e-6

        meanR = 8.0 * L / 33.0
        R102 = np.array([-(4.0 / 7.0) * sum(C_perp[eidx12[e]] for e in m) for m in matchings])
        R102_from_T = np.array([(4.0 / 35.0) * sum(T_perp[eidx12[e]] for e in m) for m in matchings])
        assert np.allclose(R102, R102_from_T, atol=1e-10)
        R84 = R - meanR - R102

        # Exact S_12-orthogonality of V_(12), V_(10,2), V_(8,4)
        assert abs(float(np.mean(R102))) < 1e-11
        assert abs(float(np.mean(R84))) < 1e-11
        assert abs(float(np.mean(R102 * R84))) < 1e-10

        var_tot = float(np.var(R))
        var_102 = float(np.var(R102))
        var_84 = float(np.var(R84))
        exact_102 = (16.0 / 53361.0) * d4C_sq
        assert abs(var_102 - exact_102) < 1e-9
        assert abs(var_tot - (var_102 + var_84)) < 1e-9

        return {
            "L": L,
            "minR": int(R.min()),
            "maxR": int(R.max()),
            "meanR": meanR,
            "d4C_sq": d4C_sq,
            "C_perp_norm": float(np.linalg.norm(C_perp)),
            "var_tot": var_tot,
            "var_102": var_102,
            "var_84": var_84,
            "frac_102": (var_102 / var_tot) if var_tot > 0 else 0.0,
        }

    # Universal single-5-set Delta_4 norm (exact rational check)
    single_stats = multiset_stats([(0, 1, 2, 3, 4)])
    # For 1 five-set: ||C_perp||^2 = 10 - (exact projection onto G_12)
    # Exact calculation: c_ij = 1 on K_5 (10 edges), 0 elsewhere.
    # For phi_i = a on S (5 pts), b off S (7 pts):
    #   deg_S = 4 -> 4*(2a) + 7*(a+b) = 4*10? Better: exact (Phi^T Phi)^{-1} Phi^T c:
    #   (Phi^T Phi) = 10 I + J -> inverse = (1/10)(I - J/22).
    #   Phi^T c has 4 on S, 0 off S (sum = 20).
    #   phi_S = (1/10)(4 - 20/22) = 34/110 = 17/55, phi_off = (1/10)(-20/22) = -1/11.
    #   ||Pi_G C||^2 = <phi, Phi^T c> = 5 * (17/55) * 4 = 68/11.
    #   ||C_perp||^2 = 10 - 68/11 = 42/11!
    #   ||Delta_4 C||^2 = 110 * (42/11) = 420!
    assert abs(single_stats["d4C_sq"] - 420.0) < 1e-9
    assert abs(single_stats["C_perp_norm"] ** 2 - 42.0 / 11.0) < 1e-9
    print(f"  [OK] Universal single 5-set norm: ||C_perp||^2 = 42/11, ||Delta_4 C||^2 = 420, "
          f"Var_102 = {16*420/53361:.6f} (exact 16*420/53361 = 160/1270.5 = {Q(16*420, 53361)}).")

    # Construct canonical families:
    # (1) Small Witt design on 11 points + 1 spare (Witt-Period.md, L=66)
    witt_base = [(0, 1, 2, 3, 5), (0, 1, 2, 6, 9), (0, 1, 2, 7, 8),
                 (0, 1, 3, 4, 7), (0, 1, 3, 6, 8), (0, 1, 5, 7, 9)]
    witt66 = [tuple(sorted((x + t) % 11 for x in b)) for b in witt_base for t in range(11)]

    # (2) Sharp 12-fold Cycle Cover (Cycle-Cover.md, L=52)
    k5_edges = list(combinations(range(5), 2))
    cycle52 = []
    for s in all_5sets:
        deg = [0] * 5
        for pt in s:
            if pt < 10:
                u, v = k5_edges[pt]
                deg[u] ^= 1
                deg[v] ^= 1
        if all(x == 0 for x in deg):
            cycle52.append(s)

    # (3) Sharp 90-miss ordinary 3-coloring (Odd-Split.md: 5+3+3+1)
    odd90 = [s for s in all_5sets
             if 11 in s and len(set(s) & {0, 1, 2, 3, 4}) == 2
             and len(set(s) & {5, 6, 7}) == 1 and len(set(s) & {8, 9, 10}) == 1]

    # (4) Four surviving nonsingleton active-swap cores (Opposite-Swaps.md) + isolated 511
    TOP = (1 << 12) - 1

    def bits(m: int) -> list[int]:
        return [1 << i for i in range(12) if (m >> i) & 1]

    def forced_core_misses(H, J, length: int) -> tuple[list[tuple[int, ...]], int]:
        U = (1 << length) - 1
        first = {h << length for h in H}
        offset = max(first).bit_length()
        second = {j << offset for j in J}
        blocks = (first, second, set(bits(U)))
        fixed = {}
        for h, j, u in product(*blocks):
            V = h | j | u
            C_site = TOP ^ V
            fixed[C_site] = 0
            for T in product(bits(h), bits(j), bits(u)):
                B = V ^ sum(T)
                for col_i, z in enumerate(T, 1):
                    fixed[B | z] = col_i
                for x in bits(C_site):
                    k = next((a + 1 for a in range(3) if ((h, j, u)[a] ^ T[a] ^ x) in blocks[a]), 0)
                    fixed[B | x] = k
        misses = [tuple(i for i in range(12) if (z >> i) & 1) for z, k in fixed.items() if k == 0]
        n_colored = sum(1 for k in fixed.values() if k != 0)
        return misses, n_colored

    families = [
        ("Witt-66 (16-cover)", witt66),
        ("Cycle-52 (12-cover)", cycle52),
        ("OddSplit-90 (sharp 3-col)", odd90),
    ]
    core_specs = [
        ("421 shape 7 (H=15,23; J=3)", (15, 23), (3,), 1),
        ("421 shape 8 (H=15; J=3,5)", (15,), (3, 5), 1),
        ("421 shape 9 (H=15; J=3,6,12)", (15,), (3, 6, 12), 1),
        ("331 shape 10 (H=13,14; J=7)", (13, 14), (7,), 1),
        ("511 isolated core", (31,), (1,), 1),
    ]
    for name, H, J, length in core_specs:
        misses, _ = forced_core_misses(H, J, length)
        families.append((name, misses))

    print("\n  Exact S_12 Spectral Decomposition of Matching Retention R(M) across 10,395 Matchings:")
    print(f"  {'Family':30s} {'L':>3s} {'[min,max]':>10s} {'||D4 C||^2':>10s} "
          f"{'Var(R)':>8s} {'Var_102':>8s} {'Var_84':>8s} {'%V102':>7s}")
    print("  " + "-" * 90)
    results = {}
    for name, mset in families:
        st = multiset_stats(mset)
        results[name] = st
        rng_str = f"[{st['minR']},{st['maxR']}]"
        print(f"  {name:30s} {st['L']:3d} {rng_str:>10s} {st['d4C_sq']:10.1f} "
              f"{st['var_tot']:8.4f} {st['var_102']:8.4f} {st['var_84']:8.4f} {100*st['frac_102']:6.1f}%")

    # Triangle-inequality bound: adding at most r = 89 - L_forced extra misses
    # can reduce ||C_perp|| by at most r * sqrt(42/11)!
    unit_perp = np.sqrt(42.0 / 11.0)
    print("\n  Triangle-Inequality Residual ||C_perp|| Lower Bound for ANY Completion with L <= 89:")
    for name, _, _, _ in core_specs[:4]:
        st = results[name]
        r_max = 89 - st["L"]
        rem_norm = max(0.0, st["C_perp_norm"] - r_max * unit_perp)
        # Note: ||C_perp||_forced ~ 22.9..25.3 while r_max * sqrt(42/11) ~ 41..68,
        # so global triangle inequality alone cannot forbid canceling ||C_perp||!
        # What IS strictly nonzero is the forced-core Delta_4 energy itself:
        # 78.3% - 95.9% of OddSplit-90's entire Delta_4 energy!
        ratio = st["d4C_sq"] / results["OddSplit-90 (sharp 3-col)"]["d4C_sq"]
        print(f"    {name:30s}: L_forced={st['L']}, r_max={r_max}, "
              f"||C_perp||={st['C_perp_norm']:.3f} vs r_max*sqrt(42/11)={r_max*unit_perp:.3f} "
              f"(||D4 C||^2 = {100*ratio:.1f}% of OddSplit-90)")

    # Check Thirteen-Cover.md L=56 surviving table T_ij = 106 + 10*[ij in P]:
    P_match = {(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11)}
    T56 = np.array([116.0 if e in P_match else 106.0 for e in edges12])
    d4T56_sq = float(np.sum((D4_12 @ T56) ** 2))
    # Exact check: 15 four-sets have 2 P-edges (each contributes (20^2 + 20^2 + 0) = 800 -> 12000),
    # 6 * C(10,2)? No, 6 edges * (C(10,2) - 5) = 6 * 40 = 240 four-sets have 1 P-edge
    # (each contributes (10^2 + 10^2 + 0) = 200 -> 48000). Total = 60,000!
    assert abs(d4T56_sq - 60000.0) < 1e-8
    var102_56 = (16.0 / 1334025.0) * d4T56_sq
    print(f"\n  [OK] Thirteen-Cover.md L=56 table T_ij = 106 + 10*[ij in P]: "
          f"||Delta_4 T||^2 = {d4T56_sq:.1f}, Var_102(R) = {var102_56:.6f} (exact {Q(16*60000, 1334025)}).")


# =============================================================================
# PART 2: COMPLETE F_2^5 WALSH DUALITY, PARSEVAL COLLISION LAW & BLUEPRINT 9 KILL-TEST
# =============================================================================
def verify_walsh_collision_theorem_and_blueprint9_killtest() -> None:
    banner("PART 2: Complete F_2^5 Walsh Duality, Collision Law & Blueprint 9 Kill-Test (57 -> 58)")

    PAIRS = [m for m in range(64) if m.bit_count() == 2]
    BLOCKS = [(i, j, k) for i, j, k in combinations(range(15), 3)
              if PAIRS[i] | PAIRS[j] | PAIRS[k] == 63]
    CUBE = [(e, x) for e in range(6) for x in range(64) if not (x >> e & 1)]
    B_I = np.array([i for i, j, k in BLOCKS])
    B_J = np.array([j for i, j, k in BLOCKS])
    B_K = np.array([k for i, j, k in BLOCKS])

    def site_sig(e: int, x: int) -> np.ndarray:
        def sign(m: int) -> int:
            return -1 if ((x & m).bit_count() & 1) else 1
        return np.array(
            [0 if (p >> e) & 1 else sign(p) for p in PAIRS]
            + [sign(63 ^ p) if (p >> e) & 1 else 0 for p in PAIRS],
            dtype=np.int32,
        )

    # 1. Exact F_2^5 = F_2^6 / {1} Walsh transform verification for ALL 192 sites
    M_val = np.zeros((32, 30), dtype=np.int32)
    for y in range(32):
        for j, p in enumerate(PAIRS):
            M_val[y, j] = -1 if ((y & p).bit_count() & 1) else 1
            M_val[y, 15 + j] = -1 if ((y & (63 ^ p)).bit_count() & 1) else 1

    for e, x in CUBE:
        y1 = min(x, x ^ 63)
        y2 = min(x ^ (1 << e), (x ^ (1 << e)) ^ 63)
        assert np.array_equal((M_val[y1] + M_val[y2]) // 2, site_sig(e, x))
    print("  [OK] Verified exact F_2^5 complete Walsh identity for all 192 sites on Q_6:")
    print("       (hat{a}(0), hat{a}_2, hat{a}_4, hat{a}(63)) = (2m, 2w, 2q, 0).")

    # 2. Verify exact Bridge Theorem B (n=12, c_12=110) link to w_ij on the 15 pair-blocks U_ij
    _, eidx12, _, P_perp12, D4_12 = build_delta4(12)
    _, _, _, P_perp6, D4_6 = build_delta4(6)

    def check_delta4_to_w_link(sites: list[tuple[int, int]]) -> tuple[float, float, float]:
        m = len(sites)
        k_counts = [sum(1 for e, _ in sites if e == i) for i in range(6)]
        # Map each (e, x) to 5-set on 12 points: coord i has ends (2i, 2i+1)
        C12 = np.zeros(66, dtype=float)
        for e, x in sites:
            pts = [2 * i + ((x >> i) & 1) for i in range(6) if i != e]
            for a, b in combinations(pts, 2):
                C12[eidx12[(a, b)]] += 1.0
        sig = sum(site_sig(e, x) for e, x in sites)
        w = sig[:15].astype(float)
        # Check the 15 coordinate-pair 4-sets U_ij = {2i, 2i+1, 2j, 2j+1}
        pair_block_energy = 0.0
        for p_idx, pmask in enumerate(PAIRS):
            i, j = [b for b in range(6) if (pmask >> b) & 1]
            # s1 = c_{2i,2i+1} + c_{2j,2j+1} = 0
            # s2 = c_{2i,2j} + c_{2i+1,2j+1}
            # s3 = c_{2i,2j+1} + c_{2i+1,2j}
            s1 = C12[eidx12[(2 * i, 2 * i + 1)]] + C12[eidx12[(2 * j, 2 * j + 1)]]
            s2 = C12[eidx12[(2 * i, 2 * j)]] + C12[eidx12[(2 * i + 1, 2 * j + 1)]]
            s3 = C12[eidx12[(2 * i, 2 * j + 1)]] + C12[eidx12[(2 * i + 1, 2 * j)]]
            assert s1 == 0.0
            assert abs((s2 - s3) - w[p_idx]) < 1e-9
            assert abs((s2 + s3) - (m - k_counts[i] - k_counts[j])) < 1e-9
            e_ij = (s2 - s3) ** 2 + (s2 - s1) ** 2 + (s3 - s1) ** 2
            formula_ij = 1.5 * w[p_idx] ** 2 + 0.5 * (m - k_counts[i] - k_counts[j]) ** 2
            assert abs(e_ij - formula_ij) < 1e-9
            pair_block_energy += e_ij
        total_d4_12 = float(np.sum((D4_12 @ C12) ** 2))
        assert total_d4_12 >= pair_block_energy - 1e-9
        # Also n=6 Delta_4 on w_ij
        w6 = np.zeros(15, dtype=float)
        edges6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
        eidx6 = {e: k for k, e in enumerate(edges6)}
        for p_idx, pmask in enumerate(PAIRS):
            i, j = [b for b in range(6) if (pmask >> b) & 1]
            w6[eidx6[(i, j)]] = w[p_idx]
        d4_6_sq = float(np.sum((D4_6 @ w6) ** 2))
        assert abs(d4_6_sq - 20.0 * float(np.sum((P_perp6 @ w6) ** 2))) < 1e-8
        return total_d4_12, pair_block_energy, d4_6_sq

    # 3. Exhaustive classification of ALL 58,800 kappa=0 balanced 6-hole configurations at m=13
    evens = [y for y in range(32) if (y.bit_count() & 1) == 0]
    odds = [y for y in range(32) if (y.bit_count() & 1) == 1]
    even_pairs = list(combinations(evens[1:], 2))  # 105 (with 0 fixed in U)
    odd_triples = list(combinations(odds, 3))      # 560
    assert len(even_pairs) * len(odd_triples) == 58800

    E_sums = np.array([M_val[0] + M_val[a] + M_val[b] for a, b in even_pairs], dtype=np.int32)
    O_sums = np.array([M_val[a] + M_val[b] + M_val[c] for a, b, c in odd_triples], dtype=np.int32)

    hist_P: dict[int, int] = {}
    min_P, max_P = 10**9, -1
    min_W, min_S = 10**9, 10**9
    u_minP = None
    u_minW = None
    u_maxP = None

    for ei in range(len(even_pairs)):
        V = -(E_sums[ei][None, :] + O_sums) // 2  # 560 x 30
        assert np.all((V ** 2).sum(axis=1) == 39)
        W = np.abs(V[:, :15]).sum(axis=1)
        Q_mat = V[:, 15:]
        S = np.maximum(np.abs(Q_mat[:, B_J] + Q_mat[:, B_K]) - Q_mat[:, B_I],
                       np.abs(Q_mat[:, B_J] - Q_mat[:, B_K]) + Q_mat[:, B_I]).sum(axis=1)
        # Verify universal inequality S >= ||q||_1 on all 58,800
        assert np.all(S >= np.abs(Q_mat).sum(axis=1))
        P = 3 * W + S
        for oi in range(len(odd_triples)):
            p, w_val, s_val = int(P[oi]), int(W[oi]), int(S[oi])
            hist_P[p] = hist_P.get(p, 0) + 1
            if p < min_P:
                min_P = p
                u_minP = ((0,) + even_pairs[ei] + odd_triples[oi], p, w_val, s_val, V[oi].copy())
            if p > max_P:
                max_P = p
                u_maxP = ((0,) + even_pairs[ei] + odd_triples[oi], p, w_val, s_val, V[oi].copy())
            if w_val < min_W or (w_val == min_W and p < u_minW[1]):
                min_W = w_val
                u_minW = ((0,) + even_pairs[ei] + odd_triples[oi], p, w_val, s_val, V[oi].copy())
            if s_val < min_S:
                min_S = s_val

    assert min_P == 51 and max_P == 81 and min_W == 6 and min_S == 15
    assert sum(hist_P.values()) == 58800
    assert all(p <= 81 for p in hist_P)
    print(f"\n  [OK] Exhaustive check of ALL 58,800 collision-free (kappa=0) 6-hole configurations at m=13:")
    print(f"       Exact Parseval energy: ||w||^2 + ||q||^2 == 39 for all 58,800.")
    print(f"       Global range of P = 3W + S: [{min_P}, {max_P}]  (100.0% satisfy P <= 81!!).")
    print(f"       Global min W = {min_W}, global min S = {min_S}.")
    print(f"       Complete P histogram: {sorted(hist_P.items())}")

    # 4. Verify EVERY single one of the 58,800 balanced 6-hole sets admits a 13-edge matching in folded Q_6!
    adj_full = {}
    for u in evens:
        adj_full[u] = [(e, u ^ (1 << e)) for e in range(5)] + [(5, u ^ 31)]

    def find_13_matching(U_set: set[int]) -> list[tuple[int, int]] | None:
        E_rem = [u for u in evens if u not in U_set]
        O_set = {v for v in odds if v not in U_set}
        match_o: dict[int, tuple[int, int]] = {}

        def dfs(u: int, vis: set[int]) -> bool:
            for e, v in adj_full[u]:
                if v not in O_set or v in vis:
                    continue
                vis.add(v)
                if v not in match_o or dfs(match_o[v][0], vis):
                    match_o[v] = (u, e)
                    return True
            return False

        for u in E_rem:
            if not dfs(u, set()):
                return None
        sites = []
        for v, (u, e) in match_o.items():
            x = (u & ~(1 << e)) if e < 5 else u
            sites.append((e, x))
        return sites

    # Verify Hall-realizability across all 58,800 balanced 6-sets!
    realizable_cnt = 0
    for ep in even_pairs:
        for ot in odd_triples:
            U_set = {0, ep[0], ep[1], ot[0], ot[1], ot[2]}
            if find_13_matching(U_set) is not None:
                realizable_cnt += 1
    assert realizable_cnt == 58800
    print(f"  [OK] ALL 58,800 / 58,800 balanced 6-hole configurations are REALIZABLE as 13-edge matchings in folded Q_6!")

    # 5. Construct explicit counterexamples to Blueprint 9's local P>81 claim (with k <= 9 AND even k <= 3!)
    def show_realization(label: str, U_tuple: tuple[int, ...], exp_p: int, exp_w: int, exp_s: int, exp_v: np.ndarray) -> None:
        sites = find_13_matching(set(U_tuple))
        assert sites is not None and len(sites) == 13
        sig = sum(site_sig(e, x) for e, x in sites)
        assert np.array_equal(sig, exp_v)
        om = [sum(1 for e, _ in sites if e == i) for i in range(6)]
        assert max(om) <= 9
        d4_12, pair_e, d4_6 = check_delta4_to_w_link(sites)
        print(f"\n  Explicit realization [{label}]:")
        print(f"    U = {U_tuple}, omission counts = {om} (max k = {max(om)} <= 9)")
        print(f"    (P, W, S) = ({exp_p}, {exp_w}, {exp_s}) <= 81; ||w||^2 + ||q||^2 = {int(np.sum(sig**2))}")
        print(f"    Delta_4 energies: ||D4_12 C||^2 = {d4_12:.1f} (15 pair-blocks = {pair_e:.1f}), ||D4_6 w||^2 = {d4_6:.1f}")

    show_realization("Global min P=51", *u_minP)
    show_realization("Global min W=6, P=59", *u_minW)
    show_realization("Boundary kappa=0, P=81", *u_maxP)

    # Also construct a balanced-omission (k <= 3) realization of the SAME P=51 6-hole set U51
    # by switching an alternating cycle / choosing a matching minimizing max omission!
    U51 = set(u_minP[0])
    E_rem = [u for u in evens if u not in U51]
    O_set = {v for v in odds if v not in U51}
    # Greedy matching preferring least-used direction e
    best_balanced = None
    for shift in range(6):
        match_o: dict[int, tuple[int, int]] = {}
        dir_cnt = [0] * 6
        order_e = [(shift + i) % 6 for i in range(6)]
        ok = True
        for u in E_rem:
            # try edges in order of fewest uses
            def dfs_bal(cur: int, vis: set[int]) -> bool:
                cands = sorted(
                    [(dir_cnt[e], order_e.index(e), e, v) for e, v in adj_full[cur] if v in O_set and v not in vis]
                )
                for _, _, e, v in cands:
                    vis.add(v)
                    if v not in match_o:
                        match_o[v] = (cur, e)
                        dir_cnt[e] += 1
                        return True
                    prev_u, prev_e = match_o[v]
                    dir_cnt[prev_e] -= 1
                    if dfs_bal(prev_u, vis):
                        match_o[v] = (cur, e)
                        dir_cnt[e] += 1
                        return True
                    dir_cnt[prev_e] += 1
                return False
            if not dfs_bal(u, set()):
                ok = False
                break
        if ok:
            sites_bal = [((e, (u & ~(1 << e)) if e < 5 else u)) for v, (u, e) in match_o.items()]
            om_bal = [sum(1 for e, _ in sites_bal if e == i) for i in range(6)]
            if best_balanced is None or max(om_bal) < max(best_balanced[1]):
                best_balanced = (sites_bal, om_bal)
    assert best_balanced is not None and max(best_balanced[1]) <= 3
    sig_bal = sum(site_sig(e, x) for e, x in best_balanced[0])
    assert np.array_equal(sig_bal, u_minP[4])
    d4_12_b, pair_e_b, d4_6_b = check_delta4_to_w_link(best_balanced[0])
    print(f"\n  [OK] Same P=51 6-hole set U51 re-matched with max k = {max(best_balanced[1])} (omissions = {best_balanced[1]}):")
    print(f"       IDENTICAL (w, q) and P=51, while ||D4_12 C||^2 changes from {check_delta4_to_w_link(find_13_matching(U51))[0]:.1f} to {d4_12_b:.1f}!")

    # 6. Check collision excess kappa(F) on Fifty-Seven.md's 20 rigid mixed lists (m=12, P=60)
    LAYER = [(5, x) for x in range(32) if x.bit_count() == 2]
    mixed_example = LAYER + [(0, 0), (0, 30)]
    a_mix = np.zeros(32, dtype=int)
    for e, x in mixed_example:
        y1 = min(x, x ^ 63)
        y2 = min(x ^ (1 << e), (x ^ (1 << e)) ^ 63)
        a_mix[y1] += 1
        a_mix[y2] += 1
    kappa_mix = int(sum(v * (v - 1) // 2 for v in a_mix))
    sig_mix = sum(site_sig(e, x) for e, x in mixed_example)
    norm_sq_mix = int(np.sum(sig_mix ** 2))
    assert norm_sq_mix == 12 * (16 - 12) + 16 * kappa_mix
    print(f"\n  [OK] Fifty-Seven.md rigid mixed list (m=12, P=60, W=8, S=36):")
    print(f"       Folded vertex degrees a(y) histogram: {dict(zip(*np.unique(a_mix, return_counts=True)))}")
    print(f"       Collision excess kappa = {kappa_mix}, exact Parseval ||w||^2+||q||^2 = {norm_sq_mix} == 48 + 16*{kappa_mix}!")

    # 7. Exact sharp upper bound on collision excess kappa(F) for ANY 13-multiset with P <= 81 and k <= 9:
    # From P = 3W + S <= 81, S >= ||q||_1, S >= 15, W >= 6:
    #   W <= 22, ||q||_1 <= 81 - 3W.
    # Also |w_ij| <= 13 - k_i - k_j <= 13, and since W has at least 6 odd entries (each >= 1),
    #   ||w||_2^2 <= (W - 5)^2 + 5 (when 5 entries are 1 and 1 entry is W-5, clipped by 13!).
    # More tightly, each |w_ij| <= 13 and |q_ij| <= 13 (actually sum_{i<j}(k_i+k_j) = 65):
    #   maximize ||w||_2^2 + ||q||_2^2 subject to:
    #     W in {6,8,...,22}, S_1 = ||q||_1 <= 81 - 3W,
    #     |w_e| <= 13 (with >= 6 odd), |q_e| <= 13 (and sum |q_e| <= 65).
    max_norm_sq = 0
    best_cap_state = None
    for W_val in range(6, 23, 2):
        # Max sum w_i^2 for 15 integers with sum |w_i| = W_val, >= 6 odd, each <= 13:
        rem = W_val - 6
        ws = [1] * 6 + [0] * 9
        for i in range(6):
            add = min(12, rem)
            ws[i] += add
            rem -= add
        w_sq_max = sum(x * x for x in ws)
        Q1_max = min(65, 81 - 3 * W_val)
        # Max sum q_i^2 for 15 integers with sum |q_i| <= Q1_max, each <= 13:
        # Also note: at k <= 9, max possible k_i + k_j is 9 + 4 = 13 (at most one pair can have 13!).
        # Even using the completely relaxed uniform box |q_i| <= 13:
        rem_q = Q1_max
        qs = [0] * 15
        for i in range(15):
            add = min(13, rem_q)
            qs[i] = add
            rem_q -= add
        q_sq_max = sum(x * x for x in qs)
        if w_sq_max + q_sq_max > max_norm_sq:
            max_norm_sq = w_sq_max + q_sq_max
            best_cap_state = (W_val, Q1_max, w_sq_max, q_sq_max)
    kappa_cap = (max_norm_sq - 39) // 16
    print(f"\n  [OK] Analytic Parseval-Clipping Collision Cap for ANY m=13 multiset with P <= 81:")
    print(f"       Max ||w||^2 + ||q||^2 <= {max_norm_sq} (at W={best_cap_state[0]}, ||q||_1<={best_cap_state[1]}),")
    print(f"       forcing folded-cube collision excess kappa(F) <= {kappa_cap}!")


def main() -> None:
    verify_global_delta4_variance_theorem()
    verify_walsh_collision_theorem_and_blueprint9_killtest()
    print("\nALL FRONT A (12-POINT STAHL & DELTA_4 / F_2^5 WALSH) CHECKS PASSED WITH ZERO ERRORS.")


if __name__ == "__main__":
    main()
