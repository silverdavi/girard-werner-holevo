"""Explicit zero-float schedule generator and verifier for ALL odd d >= 15 (tested d = 15..1001),
plus full exact cyclotomic matrix materialization for representatives of all four odd classes mod 8 (d = 15, 17, 19, 21).
"""
from collections import defaultdict
from itertools import combinations_with_replacement
from verify_blocks_and_tiles import (
    require, block_size, block_pairs, block_entry, ZERO,
    load_base_tiles, verify_tile, grow_cycle_tile, concat_tiles,
)

# ==============================================================================
# PART 1: Elementary closed-form graceful paths and zigzags
# ==============================================================================

def walecki_path(a, length):
    """Standard graceful path on {a, ..., a+length} starting at a with diffs {1..length}."""
    res = []
    lo, hi = a, a + length
    for k in range(length + 1):
        if k % 2 == 0:
            res.append(lo)
            lo += 1
        else:
            res.append(hi)
            hi -= 1
    return res

def path_P(q):
    """Exact recursive graceful path on {0} U {2..q} starting at 0 with diffs {1..q-1} (q >= 3)."""
    if q == 3:
        return [0, 2, 3]
    if q == 4:
        return [0, 3, 4, 2]
    if q == 5:
        return [0, 4, 3, 5, 2]
    return [0, q - 1, 2] + [q - x for x in path_P(q - 3)]

def path_Q(q):
    """Exact recursive graceful path on {0, 1} U {3..q} starting at 0 with diffs {1..q-1} (q >= 5)."""
    if q == 5:
        return [0, 3, 1, 5, 4]
    if q == 6:
        return [0, 4, 1, 6, 5, 3]
    if q == 7:
        return [0, 6, 1, 5, 7, 4, 3]
    return [0, q - 2, 1] + [q - x for x in path_Q(q - 3)]

def zigzag_equal(n):
    """Path from (n-1, 0) to (n-1, 1) visiting {0..n-1}x{0,1}, cross diffs {-(n-1)..+(n-1)}."""
    seq = []
    for k in range(n):
        seq.append((n - 1 - k, 0))
        seq.append((k, 1))
    return seq

def zigzag_unequal(t):
    """Path from (t-1, 0) to (0, 0) visiting {0..t-1}x{0} and {0..t-2}x{1}, cross diffs {-(t-1)..+(t-2)}."""
    seq = []
    for k in range(t - 1):
        seq.append((t - 1 - k, 0))
        seq.append((k, 1))
    seq.append((0, 0))
    return seq

# ==============================================================================
# PART 2: Explicit d-vertex round schedule + exact (a, b) labels for EVERY odd d >= 15
# ==============================================================================

def blowup_b3(inf_v, v):
    return ['B3', [inf_v, 2 * v, 2 * v + 1]]

def blowup_b4(u, v):
    return ['B4', [2 * u, 2 * v, 2 * u + 1, 2 * v + 1]]

def blowup_b5(inf_v, u, v):
    return ['B5', [inf_v, 2 * u, 2 * u + 1, 2 * v, 2 * v + 1]]

def blowup_cycle(cyc):
    verts = []
    for v in cyc:
        verts.append(2 * v)
        verts.append(2 * v + 1)
    return [f'C{len(cyc)}', verts]

def build_schedule(d, base_tiles):
    """Return list of rounds for any odd d >= 15.
    Each round is a list of (kind, vertex_ids, a_labels, b_labels).
    """
    require(d >= 15 and d % 2 == 1, 'odd d >= 15')
    inf_v = d - 1

    # --- Explicit finite schedules: d = 15, 19, 21, 23, 35 ---
    if d == 15:
        # Explicit 4-round schedule on 15 vertices using B3C3C3 and B4B5C3 tiles.
        def p(i, j):
            return 3 * i + (j % 3)
        r0_blocks = [
            ['B3', [12, 13, 14]],
            ['C3', [p(0, 0), p(1, 0), p(0, 1), p(1, 1), p(0, 2), p(1, 2)]],
            ['C3', [p(2, 0), p(3, 0), p(2, 1), p(3, 1), p(2, 2), p(3, 2)]],
        ]
        t0 = base_tiles['B3C3C3']
        t1 = base_tiles['B4B5C3']
        rounds = [[(k, vs, a, b) for (k, vs), (tk, a, b) in zip(r0_blocks, t0)]]
        for s in range(3):
            def v(i, t):
                return p(i, s + (t if i < 2 else -t))
            rb = [
                ['B4', [v(0, 2), v(2, 2), v(1, 2), v(3, 2)]],
                ['B5', [12, v(0, 0), v(1, 0), v(2, 0), v(3, 0)]],
                ['C3', [13, 14, v(0, 1), v(1, 1), v(2, 1), v(3, 1)]],
            ]
            rounds.append([(k, vs, a, b) for (k, vs), (tk, a, b) in zip(rb, t1)])
        return rounds

    if d == 21:
        tile = base_tiles['B5C4C4']
        c1_base = [1, 7, 4, 3]
        c2_base = [6, 2, 9, 8]
        rounds = []
        for j in range(5):
            rb = [
                blowup_b5(inf_v, j, j + 5),
                blowup_cycle([(x + j) % 10 for x in c1_base]),
                blowup_cycle([(x + j) % 10 for x in c2_base]),
            ]
            rounds.append([(k, vs, a, b) for (k, vs), (tk, a, b) in zip(rb, tile)])
        return rounds

    if d in (19, 35):
        m = (d - 3) // 4
        q = m // 2
        STAR = 0
        def L0(x): return 1 + (x % m)
        def L1(x): return 1 + m + (x % m)
        if d == 19:
            s0, b4_0, b5_0 = 0, (3, 0), (2, 1)
            base_path = [(1, 0), (0, 0), (2, 1), (3, 1)]
        else:
            s0, b4_0, b5_0 = 2, (0, 0), (1, 2)
            base_path = [(2, 0), (5, 0), (7, 0), (6, 0), (3, 1), (4, 0), (7, 1), (3, 0), (1, 1), (4, 1), (6, 1), (5, 1)]
        r0_blocks = [blowup_b3(inf_v, STAR)]
        for x in range(q):
            r0_blocks.append(blowup_cycle([L0(x), L0(x + q), L1((x + q + s0) % m), L1((x + s0) % m)]))
        t0 = concat_tiles([base_tiles['B3C4C4']] + [base_tiles['T_8']] * (q - 2))
        rounds = [[(k, vs, a, b) for (k, vs), (tk, a, b) in zip(r0_blocks, t0)]]
        t_cyc = grow_cycle_tile(base_tiles['B4B5C3'], 2, 2 * m - 3, has_splice2_at=0)
        for j in range(m):
            b4 = blowup_b4(L0(b4_0[0] + j), L1(b4_0[1] + j))
            b5 = blowup_b5(inf_v, L0(b5_0[0] + j), L1(b5_0[1] + j))
            cyc = [STAR] + [L0(x + j) if lay == 0 else L1(x + j) for x, lay in base_path]
            rb = [b4, b5, blowup_cycle(cyc)]
            rounds.append([(k, vs, a, b) for (k, vs), (tk, a, b) in zip(rb, t_cyc)])
        return rounds

    if d == 23:
        m, q = 5, 2
        STAR = 0
        def L0(x): return 1 + (x % m)
        def L1(x): return 1 + m + (x % m)
        c0 = [L0((i * q) % m) for i in range(m)]
        c1 = [L1((i * q) % m) for i in range(m)]
        r0_blocks = [blowup_b3(inf_v, STAR), blowup_cycle(c0), blowup_cycle(c1)]
        t0 = base_tiles['B3C5C5']
        rounds = [[(k, vs, a, b) for (k, vs), (tk, a, b) in zip(r0_blocks, t0)]]
        t_cyc = grow_cycle_tile(base_tiles['B4B5C3'], 2, 7, has_splice2_at=0)
        base_path = [(2, 0), (3, 0), (1, 1), (4, 0), (3, 1), (4, 1)]
        for j in range(m):
            b4 = blowup_b4(L0(j), L1(j))
            b5 = blowup_b5(inf_v, L0(1 + j), L1(2 + j))
            cyc = [STAR] + [L0(x + j) if lay == 0 else L1(x + j) for x, lay in base_path]
            rb = [b4, b5, blowup_cycle(cyc)]
            rounds.append([(k, vs, a, b) for (k, vs), (tk, a, b) in zip(rb, t_cyc)])
        return rounds

    # --- FOUR INFINITE CLOSED-FORM FAMILIES ---
    rem = d % 8

    # CLASS 1: d = 8q + 7, q >= 3 (d = 31, 39, 47, ...)
    if rem == 7:
        q = (d - 7) // 8
        require(q >= 3, 'class 1 bound')
        m = 2 * q + 1
        STAR = 0
        def L0(x): return 1 + (x % m)
        def L1(x): return 1 + m + (x % m)
        c0 = [L0((i * q) % m) for i in range(m)]
        c1 = [L1((i * q) % m) for i in range(m)]
        r0_blocks = [blowup_b3(inf_v, STAR), blowup_cycle(c0), blowup_cycle(c1)]
        t0 = grow_cycle_tile(base_tiles['B3C3C3'], 1, m, splice4_at=0)
        t0 = grow_cycle_tile(t0, 2, m, splice4_at=0)
        rounds = [[(k, vs, a, b) for (k, vs), (tk, a, b) in zip(r0_blocks, t0)]]
        t_cyc = grow_cycle_tile(base_tiles['B4B5C3'], 2, 4 * q - 1, has_splice2_at=0)
        w = [q - 1 + x for x in path_P(q)]
        zz = zigzag_equal(q)
        base_path = [(x, 0) for x in reversed(w[1:])] + zz + [(x, 1) for x in w[1:]]
        for j in range(m):
            b4 = blowup_b4(L0(q + j), L1(2 * q + j))
            b5 = blowup_b5(inf_v, L0(2 * q + j), L1(q + j))
            cyc = [STAR] + [L0(x + j) if lay == 0 else L1(x + j) for x, lay in base_path]
            rb = [b4, b5, blowup_cycle(cyc)]
            rounds.append([(k, vs, a, b) for (k, vs), (tk, a, b) in zip(rb, t_cyc)])
        return rounds

    # CLASS 2: d = 8q + 3, q = 3 (d = 27) and all q >= 5 (d = 43, 51, 59, ...)
    if rem == 3:
        q = (d - 3) // 8
        require(q == 3 or q >= 5, 'class 2 bound')
        m = 2 * q
        STAR = 0
        def L0(x): return 1 + (x % m)
        def L1(x): return 1 + m + (x % m)
        r0_blocks = [blowup_b3(inf_v, STAR)]
        for x in range(q):
            r0_blocks.append(blowup_cycle([L0(x), L0(x + q), L1((x + 2 * q - 1) % m), L1((x + q - 1) % m)]))
        t0 = concat_tiles([base_tiles['B3C4C4']] + [base_tiles['T_8']] * (q - 2))
        rounds = [[(k, vs, a, b) for (k, vs), (tk, a, b) in zip(r0_blocks, t0)]]
        t_cyc = grow_cycle_tile(base_tiles['B4B5C3'], 2, 4 * q - 3, has_splice2_at=0)
        w0 = [q - 1 + x for x in path_P(q)]
        w1 = [2, 3, 5] if q == 3 else [q - 1 + x for x in path_Q(q)]
        zz = [(x + 1, lay) for x, lay in zigzag_equal(q - 1)]
        base_path = [(x, 0) for x in reversed(w0[1:])] + zz + [(x, 1) for x in w1[1:]]
        for j in range(m):
            b4 = blowup_b4(L0(q + j), L1(j))
            b5 = blowup_b5(inf_v, L0(j), L1(q + 1 + j))
            cyc = [STAR] + [L0(x + j) if lay == 0 else L1(x + j) for x, lay in base_path]
            rb = [b4, b5, blowup_cycle(cyc)]
            rounds.append([(k, vs, a, b) for (k, vs), (tk, a, b) in zip(rb, t_cyc)])
        return rounds

    # CLASS 3: d = 8t + 9, ALL t >= 1 (d = 17, 25, 33, 41, ...)
    if rem == 1:
        t = (d - 9) // 8
        require(t >= 1, 'class 3 bound')
        m = 2 * t + 1
        INF0, INF1 = 0, 1
        def L0(x): return 2 + (x % m)
        def L1(x): return 2 + m + (x % m)
        tile = grow_cycle_tile(base_tiles['B5C6'], 1, 4 * t + 2, splice4_at=0)
        c_inf = []
        x = 0
        for _ in range(m):
            c_inf.append(L0(x))
            c_inf.append(L1((x + t - 1) % m))
            x = (x - 2) % m
        r_inf = [blowup_b5(inf_v, INF0, INF1), blowup_cycle(c_inf)]
        rounds = [[(k, vs, a, b) for (k, vs), (tk, a, b) in zip(r_inf, tile)]]
        w0 = walecki_path(t - 1, t)
        w1 = walecki_path(t, t)
        zz = zigzag_unequal(t)
        base_cyc = [('I0', 0)] + [('L0', x) for x in reversed(w0[1:])] + [('L0' if lay == 0 else 'L1', x) for x, lay in zz] + [('I1', 0)] + [('L1', x) for x in reversed(w1)]
        for j in range(m):
            b5 = blowup_b5(inf_v, L0(2 * t + j), L1(t - 1 + j))
            cyc = [INF0 if tag == 'I0' else (INF1 if tag == 'I1' else (L0(x + j) if tag == 'L0' else L1(x + j))) for tag, x in base_cyc]
            rb = [b5, blowup_cycle(cyc)]
            rounds.append([(k, vs, a, b) for (k, vs), (tk, a, b) in zip(rb, tile)])
        return rounds

    # CLASS 4: d = 8t + 5, ALL t >= 3 (d = 29, 37, 45, 53, ...)
    if rem == 5:
        t = (d - 5) // 8
        require(t >= 3, 'class 4 bound')
        m = 2 * t
        INF0, INF1 = 0, 1
        def L0(x): return 2 + (x % m)
        def L1(x): return 2 + m + (x % m)
        r_inf = [blowup_b5(inf_v, INF0, INF1)]
        for x in range(t):
            r_inf.append(blowup_cycle([L0(x), L0(x + t), L1((x + 2 * t - 1) % m), L1((x + t - 1) % m)]))
        t_inf = concat_tiles([base_tiles['B5C4C4']] + [base_tiles['T_8']] * (t - 2))
        rounds = [[(k, vs, a, b) for (k, vs), (tk, a, b) in zip(r_inf, t_inf)]]
        t_cyc = grow_cycle_tile(base_tiles['B5C6'], 1, 4 * t, splice4_at=0)
        w0 = walecki_path(t - 1, t - 1)
        w1 = walecki_path(t, t - 1)
        zz = zigzag_unequal(t)
        base_cyc = [('I0', 0)] + [('L0', x) for x in reversed(w0[1:])] + [('L0' if lay == 0 else 'L1', x) for x, lay in zz] + [('I1', 0)] + [('L1', x) for x in reversed(w1)]
        for j in range(m):
            b5 = blowup_b5(inf_v, L0(2 * t - 1 + j), L1(t - 1 + j))
            cyc = [INF0 if tag == 'I0' else (INF1 if tag == 'I1' else (L0(x + j) if tag == 'L0' else L1(x + j))) for tag, x in base_cyc]
            rb = [b5, blowup_cycle(cyc)]
            rounds.append([(k, vs, a, b) for (k, vs), (tk, a, b) in zip(rb, t_cyc)])
        return rounds

    raise ValueError('unreachable')

def verify_full_vertex_schedule(d, rounds, check_labels=True):
    """Directly verify at the d-vertex level that:
    1) Every round partitions {0..d-1} into valid blocks,
    2) Every unordered edge of K_d (and every loop iff d%4==3) is covered EXACTLY ONCE,
    3) Every round's (a, b) labels cover frequencies 0..d-1 twice each with opposite b-sums mod 4.
    """
    r_expected = (d + 1) // 4
    require(len(rounds) == r_expected, 'round count')
    want_loops = (d % 4 == 3)
    seen_edges = bytearray(d * d)
    edge_count = 0
    loop_count = 0
    verified_tile_ids = set()

    for rnd in rounds:
        seen_v = bytearray(d)
        v_count = 0
        if check_labels:
            sig = tuple((k, tuple(a), tuple(b)) for k, _, a, b in rnd)
            if sig not in verified_tile_ids:
                verify_tile([(k, a, b) for k, _, a, b in rnd], expected_size=d)
                verified_tile_ids.add(sig)
        for kind, vs, a, b in rnd:
            sz = block_size(kind)
            require(len(vs) == sz, 'block vertex count')
            for x in vs:
                require(0 <= x < d and not seen_v[x], 'vertex partition')
                seen_v[x] = 1
                v_count += 1
            for i, j in block_pairs(kind):
                u, v = vs[i], vs[j]
                if u > v:
                    u, v = v, u
                if u == v:
                    require(want_loops, 'unexpected loop')
                    loop_count += 1
                else:
                    edge_count += 1
                pos = u * d + v
                require(not seen_edges[pos], 'duplicate edge')
                seen_edges[pos] = 1
        require(v_count == d, 'spanning round')

    require(edge_count == d * (d - 1) // 2, 'edge total')
    require(loop_count == (d if want_loops else 0), 'loop total')

# ==============================================================================
# PART 3: Full exact cyclotomic matrix materialization for d in {15, 17, 19, 21}
# ==============================================================================

PHI_POLY = {
    15: [1, -1, 0, 1, -1, 1, 0, -1, 1],
    17: [1] * 17,
    19: [1] * 19,
    21: [1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1],
}

def block_entry_cyclotomic(d, kind, i, j):
    x = block_entry(kind, i, j)
    if x == ZERO:
        return []
    if kind == 'B5':
        if i == 0 or j == 0:
            return [(2, 0, 0, 0, 0)]
        c = (i - 1) ^ (j - 1)
        if c == 1:
            return [(2, 0, 0, 0, 0)]
        w_exp = 1 if c == 2 else 2
        if d % 3 == 0:
            return [(2, (w_exp * (d // 3)) % d, 0, 0, 0)]
        return [(2, 0, 0, w_exp, 0)]
    out = []
    for mask, coeff in enumerate(x):
        if coeff:
            y_pow = 1 if (mask & 8) else 0
            r_mask = (mask & 1) | ((mask & 4) >> 1)
            out.append((coeff, 0, y_pow, 0, r_mask))
    return out

def check_cyclotomic_inner(d, A, B, want):
    phi = PHI_POLY[d]
    deg = len(phi) - 1
    div3 = (d % 3 == 0)
    poly = defaultdict(int)
    for pos, u_list in A.items():
        v_list = B.get(pos)
        if not v_list:
            continue
        for c1, x1, y1, w1, r1 in u_list:
            for c2, x2, y2, w2, r2 in v_list:
                prod = c1 * c2
                if r1 & 2:
                    prod = -prod
                if r1 & r2 & 1:
                    prod *= 2
                if r1 & r2 & 2:
                    prod *= -7
                dy = (y2 - y1) & 3
                if dy >= 2:
                    prod = -prod
                    dy -= 2
                dx = (x2 - x1) % d
                r_out = r1 ^ r2
                if div3:
                    poly[(dy, 0, r_out, dx)] += prod
                else:
                    dw = (w2 - w1) % 3
                    if dw == 2:
                        poly[(dy, 0, r_out, dx)] -= prod
                        poly[(dy, 1, r_out, dx)] -= prod
                    else:
                        poly[(dy, dw, r_out, dx)] += prod
    poly[(0, 0, 0, 0)] -= want

    buckets = defaultdict(lambda: [0] * d)
    for (dy, dw, r_out, dx), coeff in poly.items():
        if coeff:
            buckets[(dy, dw, r_out)][dx] += coeff
    for coeffs in buckets.values():
        for k in range(d - 1, deg - 1, -1):
            a = coeffs[k]
            if a:
                for j, pj in enumerate(phi):
                    coeffs[k - deg + j] -= a * pj
        require(not any(coeffs[:deg]), 'exact cyclotomic inner product')

def verify_full_matrices(d, rounds):
    mats = []
    if d % 4 == 1:
        for t in range(d):
            M = {}
            for j in range(d):
                M[(j, j)] = [(4, (t * j) % d, 0, 0, 0)]
            mats.append(M)
    for rnd in rounds:
        base = {}
        for kind, vs, a, b in rnd:
            sz = block_size(kind)
            for i in range(sz):
                for j in range(sz):
                    u = block_entry_cyclotomic(d, kind, i, j)
                    if u:
                        f = (a[i] + a[j]) // 2
                        h = (b[i] + b[j]) % 4
                        base[(vs[i], vs[j])] = (u, f, h)
        for t in range(d):
            for s in (0, 1):
                M = {}
                for pos, (u, f, h) in base.items():
                    M[pos] = [(c, (xp + t * f) % d, (yp + s * h) & 3, wp, rm) for c, xp, yp, wp, rm in u]
                mats.append(M)
    expected_n = d * (d + 1) // 2
    require(len(mats) == expected_n, 'basis cardinality')
    for M in mats:
        for (x, y), val in M.items():
            require(M.get((y, x)) == val, 'matrix symmetry')
        rows = [{} for _ in range(d)]
        for (x, y), val in M.items():
            rows[x][y] = val
        for i, j in combinations_with_replacement(range(d), 2):
            check_cyclotomic_inner(d, rows[i], rows[j], 16 if i == j else 0)
    want_diag = 16 * d
    for i, j in combinations_with_replacement(range(expected_n), 2):
        check_cyclotomic_inner(d, mats[i], mats[j], want_diag if i == j else 0)
    print(f'Full matrix materialization OK for d={d}: {expected_n} symmetric unitaries, '
          f'{expected_n * d * (d + 1) // 2} row pairs, {expected_n * (expected_n + 1) // 2} matrix pairs.')

def main():
    base_tiles = load_base_tiles()
    count = 0
    for d in range(15, 1002, 2):
        rounds = build_schedule(d, base_tiles)
        verify_full_vertex_schedule(d, rounds, check_labels=True)
        count += 1
    print(f'Explicit schedules OK: all {count} odd dimensions d = 15..1001 verified at full vertex & label level.')

    for d in (15, 17, 19, 21):
        rounds = build_schedule(d, base_tiles)
        verify_full_matrices(d, rounds)

if __name__ == '__main__':
    main()
