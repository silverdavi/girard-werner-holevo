"""Exact zero-float verification of symmetric unitary blocks, base tiles, and cycle splicing."""
from collections import defaultdict
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent.parent
BASE_TILES_PATH = ROOT.joinpath('data', 'base_tiles.json')

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

# Exact arithmetic in Z[sqrt(2), sqrt(-3), sqrt(-7), sqrt(-1)].
# Matrix entries are stored scaled by 4 (representing 4*U) so all coefficients are integers.
RAD = (2, -3, -7, -1)

def term(coeff, mask=0):
    return tuple(coeff if j == mask else 0 for j in range(16))

ZERO = term(0)

def add_elem(a, b):
    return tuple(x + y for x, y in zip(a, b))

def conj_elem(a):
    # Bits 1, 2, 3 correspond to sqrt(-3), sqrt(-7), sqrt(-1); negate when odd count of these bits is set.
    return tuple(-x if (j & 14).bit_count() % 2 else x for j, x in enumerate(a))

def mul_elem(a, b):
    c = [0] * 16
    for j, x in enumerate(a):
        if x:
            for k, y in enumerate(b):
                if y:
                    v = x * y
                    common = j & k
                    for r, rad_val in enumerate(RAD):
                        if common & (1 << r):
                            v *= rad_val
                    c[j ^ k] += v
    return tuple(c)

def block_size(kind):
    if kind == 'B3':
        return 3
    if kind == 'B4':
        return 4
    if kind == 'B5':
        return 5
    if kind.startswith('C'):
        m = int(kind[1:])
        require(m >= 3, 'cycle length')
        return 2 * m
    raise ValueError('unknown block')

def block_entry(kind, i, j):
    if i > j:
        return block_entry(kind, j, i)
    if kind == 'B3':
        # diag: (-1 + sqrt(-7))/4 -> scaled by 4: -1 + sqrt(-7); off-diag: 1/2 -> 2
        return add_elem(term(-1), term(1, 4)) if i == j else term(2)
    if kind == 'B4':
        # (sqrt(2)*I + i*S)/2 -> scaled by 4: 2*sqrt(2) on diag, +/-2i on C4 edges (0-1-2-3-0, edge 03 negated)
        if i == j:
            return term(2, 1)
        if j - i == 2:
            return ZERO
        return term(-2 if (i, j) == (0, 3) else 2, 8)
    if kind == 'B5':
        if i == j:
            return ZERO
        if i == 0:
            return term(2)
        c = (i - 1) ^ (j - 1)
        if c == 1:
            return term(2)
        # 2*omega = -1 + sqrt(-3), 2*omega^2 = -1 - sqrt(-3)
        return add_elem(term(-1), term(1 if c == 2 else -1, 2))
    if kind.startswith('C'):
        m = int(kind[1:])
        require(m >= 3, 'cycle length')
        if i == j:
            return ZERO
        x, y = i // 2, j // 2
        if x == y:
            return ZERO
        # Directed cyclic link from part p to part (p+1)%m uses u*v^T / 2 with u=(1,1), v=(1,-1).
        # Scaled by 4: +2 if v_idx == 0 else -2, where v_idx is the local index in the target part.
        if y == (x + 1) % m:
            return term(-2 if (j % 2) else 2)
        if x == (y + 1) % m:
            return term(-2 if (i % 2) else 2)
        return ZERO
    raise ValueError('unknown block')

def block_pairs(kind):
    if kind == 'B3':
        return [(i, j) for i in range(3) for j in range(i, 3)]
    if kind == 'B4':
        return [(i, i) for i in range(4)] + [(0, 1), (1, 2), (2, 3), (0, 3)]
    if kind == 'B5':
        return [(i, j) for i in range(5) for j in range(i + 1, 5)]
    if kind.startswith('C'):
        m = int(kind[1:])
        require(m >= 3, 'cycle length')
        pairs = []
        for p in range(m):
            q = (p + 1) % m
            for u in (2 * p, 2 * p + 1):
                for v in (2 * q, 2 * q + 1):
                    pairs.append((min(u, v), max(u, v)))
        return pairs
    raise ValueError('unknown block')

def verify_block(kind):
    k = block_size(kind)
    M = [[block_entry(kind, i, j) for j in range(k)] for i in range(k)]
    has_loops = kind in ('B3', 'B4')
    for i in range(k):
        require((M[i][i] != ZERO) == has_loops, 'loops')
        deg = sum(x != ZERO for x in M[i]) + (1 if M[i][i] != ZERO else 0)
        require(deg == 4, 'weighted degree')
        for j in range(k):
            require(M[i][j] == M[j][i], 'symmetry')
            g = ZERO
            for x, y in zip(M[i], M[j]):
                g = add_elem(g, mul_elem(x, conj_elem(y)))
            require(g == term(16 if i == j else 0), 'unitarity')
            x = M[i][j]
            if x != ZERO:
                require(mul_elem(x, conj_elem(x)) == term(8 if i == j else 4), 'coordinate weight')
    return M

def verify_tile(parts, expected_size=None):
    s = sum(block_size(kind) for kind, _, _ in parts)
    if expected_size is not None:
        require(s == expected_size, 'tile size')
    bins = defaultdict(list)
    for kind, a, b in parts:
        sz = block_size(kind)
        require(len(a) == sz and len(b) == sz, 'label length')
        require(all(type(x) is int for x in a) and all(type(x) is int and 0 <= x < 4 for x in b), 'label types')
        for i, j in block_pairs(kind):
            t, r = divmod(a[i] + a[j], 2)
            require(r == 0 and 0 <= t < s, 'frequency')
            bins[t].append((b[i] + b[j]) % 4)
    require(set(bins.keys()) == set(range(s)), 'missing label')
    for f in range(s):
        vals = bins[f]
        require(len(vals) == 2 and (vals[0] - vals[1]) % 4 == 2, 'phase pair')
    return s

def splice_plus2(parts, block_idx, edge_part_idx):
    """Apply Lemma A (+2-part cycle splicing) at edge (P, Q) where P = edge_part_idx, Q = (P+1)%m.
    Requires a(P) = [y, y], (b(P)[1] - b(P)[0]) % 4 == 2, and |a(Q)[1] - a(Q)[0]| in {2, 4}.
    """
    s = sum(block_size(k) for k, _, _ in parts)
    kind, a, b = parts[block_idx]
    require(kind.startswith('C'), 'not cycle block')
    m = int(kind[1:])
    p = edge_part_idx % m
    q = (p + 1) % m
    require(a[2 * p] == a[2 * p + 1] and (b[2 * p + 1] - b[2 * p]) % 4 == 2, 'splice2 P condition')
    qa0, qa1 = a[2 * q], a[2 * q + 1]
    qb0, qb1 = b[2 * q], b[2 * q + 1]
    diff = abs(qa1 - qa0)
    require(diff in (2, 4), 'splice2 Q diff')
    qmin = min(qa0, qa1)
    q1_a = [qa0, qa1]
    q1_b = [(qb0 + 2) % 4, (qb1 + 2) % 4]
    if diff == 2:
        q2_a = [2 * s - qmin, 2 * s + 4 - qmin]
    else:
        q2_a = [2 * s - qmin, 2 * s + 2 - qmin]
    q2_b = [0, 0]
    ins = 2 * (p + 1)
    new_a = a[:ins] + q1_a + q2_a + a[ins:]
    new_b = b[:ins] + q1_b + q2_b + b[ins:]
    out = [list(item) for item in parts]
    out[block_idx] = [f'C{m + 2}', new_a, new_b]
    return out, p

def splice_plus4(parts, block_idx, part_idx):
    """Apply Lemma B (+4-part unconditional cycle splicing) at part Q = part_idx.
    Requires ONLY |a(Q)[1] - a(Q)[0]| in {2, 4}. Returns (new_parts, new_splice2_P_idx).
    """
    s = sum(block_size(k) for k, _, _ in parts)
    kind, a, b = parts[block_idx]
    require(kind.startswith('C'), 'not cycle block')
    m = int(kind[1:])
    q = part_idx % m
    qa0, qa1 = a[2 * q], a[2 * q + 1]
    qb0, qb1 = b[2 * q], b[2 * q + 1]
    diff = abs(qa1 - qa0)
    require(diff in (2, 4), 'splice4 Q diff')
    qmin = min(qa0, qa1)
    q1_a = [qa0, qa1]
    q1_b = [qb0, qb1]
    q2_a = [2 * s - qmin, 2 * s - qmin]
    q2_b = [0, 2]
    if diff == 2:
        q3_a = [qmin + 8, qmin + 10]
        q4_a = [2 * s + 4 - qmin, 2 * s + 4 - qmin]
    else:
        q3_a = [qmin + 8, qmin + 12]
        q4_a = [2 * s + 2 - qmin, 2 * s + 2 - qmin]
    q3_b = [0, 0]
    q4_b = [0, 2]
    ins = 2 * q
    new_a = a[:ins] + q1_a + q2_a + q3_a + q4_a + a[ins:]
    new_b = b[:ins] + q1_b + q2_b + q3_b + q4_b + b[ins:]
    out = [list(item) for item in parts]
    out[block_idx] = [f'C{m + 4}', new_a, new_b]
    return out, q + 1

def concat_tiles(tile_list):
    """Concatenate independent tiles by shifting each subsequent tile's a-values by the preceding vertex count."""
    out = []
    offset = 0
    for parts in tile_list:
        for kind, a, b in parts:
            out.append([kind, [x + offset for x in a], list(b)])
        offset += sum(block_size(k) for k, _, _ in parts)
    return out

def grow_cycle_tile(base_parts, block_idx, target_m, has_splice2_at=None, splice4_at=0):
    """Grow block_idx (currently C_{m0}) to C_{target_m} using exact splicing lemmas."""
    parts = [[k, list(a), list(b)] for k, a, b in base_parts]
    m0 = int(parts[block_idx][0][1:])
    require(target_m >= m0 and (target_m - m0) % 2 == 0, 'target_m parity')
    if target_m == m0:
        return parts
    if has_splice2_at is not None:
        p_idx = has_splice2_at
        cur = m0
        while cur < target_m:
            parts, p_idx = splice_plus2(parts, block_idx, p_idx)
            cur += 2
        return parts
    require(target_m >= m0 + 4, 'need +4 splice')
    parts, p_idx = splice_plus4(parts, block_idx, splice4_at)
    cur = m0 + 4
    while cur < target_m:
        parts, p_idx = splice_plus2(parts, block_idx, p_idx)
        cur += 2
    return parts

def load_base_tiles():
    return json.loads(BASE_TILES_PATH.read_text())

def main():
    # 1. Verify B3, B4, B5 and C_m[2K1] for m = 3..20
    for kind in ['B3', 'B4', 'B5'] + [f'C{m}' for m in range(3, 21)]:
        verify_block(kind)
    print('Blocks OK: B3, B4, B5 and C_3..C_20 verified over Z[sqrt(2),sqrt(-3),sqrt(-7),sqrt(-1)].')

    # 2. Verify all 7 base tiles
    tiles = load_base_tiles()
    expected_sizes = {
        'T_8': 8, 'B4B5C3': 15, 'B3C4C4': 19, 'B3C3C3': 15,
        'B3C5C5': 23, 'B5C6': 17, 'B5C4C4': 21,
    }
    require(set(tiles.keys()) == set(expected_sizes.keys()), 'tile keys')
    for name, sz in expected_sizes.items():
        verify_tile(tiles[name], sz)
    print('Base tiles OK: all 7 tiles verified:', sorted(expected_sizes.keys()))

    # 3. Verify splicing lemmas across concrete ranges
    for m in range(3, 52, 2):
        t = grow_cycle_tile(tiles['B4B5C3'], 2, m, has_splice2_at=0)
        verify_tile(t, 4 + 5 + 2 * m)
    for m in [6] + list(range(10, 52, 2)):
        t = grow_cycle_tile(tiles['B5C6'], 1, m, splice4_at=0)
        verify_tile(t, 5 + 2 * m)
    for m in [3] + list(range(7, 32, 2)):
        t = grow_cycle_tile(tiles['B3C3C3'], 1, m, splice4_at=0)
        t = grow_cycle_tile(t, 2, m, splice4_at=0)
        verify_tile(t, 3 + 4 * m)
    for k in range(1, 8):
        verify_tile(concat_tiles([tiles['B3C4C4']] + [tiles['T_8']] * k), 19 + 8 * k)
        verify_tile(concat_tiles([tiles['B5C4C4']] + [tiles['T_8']] * k), 21 + 8 * k)
    print('Splicing and concatenation OK across all families.')

if __name__ == '__main__':
    main()
