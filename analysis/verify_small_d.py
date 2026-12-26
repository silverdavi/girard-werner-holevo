"""Exact zero-float verification of small odd dimensions d in {3, 5, 7, 9, 11, 13}.

- d = 3: Exact closed-form algebraic basis of 6 symmetric unitaries over Z[omega, sqrt(2), sqrt(3), sqrt(-5)].
- d in {5, 7, 9, 11, 13}: Exact zero-float root isolation of zeta_d via minimal polynomial P_d(2 cos(2 pi/d))
  followed by exact integer Banach/Krawczyk fixed-point contraction of the chirped-circulant quadratic system.
"""
from pathlib import Path
import json
from verify_blocks_and_tiles import require

ROOT = Path(__file__).resolve().parent.parent
CHIRPED_CERTS_PATH = ROOT.joinpath('data', 'chirped_certs.json')

# ==============================================================================
# PART 1: Exact algebraic verification of d = 3 (6 symmetric unitaries)
# ==============================================================================
# Ring: Z[omega, sqrt(2), sqrt(3), sqrt(-5)] with basis index 0..15:
#   idx = (w_pow) + 2 * (mask_235) where w_pow in {0, 1} (omega^2 = -1 - omega),
#   mask_235 bit 0 = sqrt(2), bit 1 = sqrt(3), bit 2 = sqrt(-5).
# Entries are scaled by 4*sqrt(2) = sqrt(32) so all entries are algebraic integers in this ring.

def d3_zero():
    return (0,) * 16

def d3_term(c, w_pow=0, m2=0, m3=0, m5=0):
    idx = w_pow + 2 * (m2 + 2 * m3 + 4 * m5)
    return tuple(c if i == idx else 0 for i in range(16))

def d3_add(a, b):
    return tuple(x + y for x, y in zip(a, b))

def d3_neg(a):
    return tuple(-x for x in a)

def d3_conj(a):
    out = [0] * 16
    for idx, c in enumerate(a):
        if not c:
            continue
        w_pow = idx & 1
        mask = idx >> 1
        sgn = -1 if (mask & 4) else 1
        if w_pow == 0:
            out[2 * mask] += sgn * c
        else:
            out[2 * mask] -= sgn * c
            out[2 * mask + 1] -= sgn * c
    return tuple(out)

def d3_mul(a, b):
    rads = (2, 3, -5)
    out = [0] * 16
    for i, x in enumerate(a):
        if not x:
            continue
        wi, mi = i & 1, i >> 1
        for j, y in enumerate(b):
            if not y:
                continue
            wj, mj = j & 1, j >> 1
            v = x * y
            common = mi & mj
            for bit, rad in enumerate(rads):
                if common & (1 << bit):
                    v *= rad
            m_res = mi ^ mj
            w_sum = wi + wj
            if w_sum == 0:
                out[2 * m_res] += v
            elif w_sum == 1:
                out[2 * m_res + 1] += v
            else:
                out[2 * m_res] -= v
                out[2 * m_res + 1] -= v
    return tuple(out)

def build_d3_basis():
    Z = d3_zero()
    s2_4 = d3_term(4, m2=1)
    s2_4_w = d3_term(4, w_pow=1, m2=1)
    s2_4_w2 = d3_add(d3_neg(s2_4), d3_neg(s2_4_w))
    D1 = [[s2_4, Z, Z], [Z, s2_4_w, Z], [Z, Z, s2_4_w2]]
    D2 = [[s2_4, Z, Z], [Z, s2_4_w2, Z], [Z, Z, s2_4_w]]
    a_sc = d3_add(d3_term(-1, m3=1), d3_term(1, m5=1))
    b_sc = d3_term(2, m3=1)
    signs_list = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    mats = [D1, D2]
    for sg in signs_list:
        M = []
        for i in range(3):
            row = []
            for j in range(3):
                if i == j:
                    row.append(a_sc)
                else:
                    row.append(b_sc if sg[i] * sg[j] == 1 else d3_neg(b_sc))
            M.append(row)
        mats.append(M)
    return mats

def verify_d3(mats=None):
    if mats is None:
        mats = build_d3_basis()
    require(len(mats) == 6, 'd3 count')
    t32 = d3_term(32)
    t96 = d3_term(96)
    Z = d3_zero()
    for M in mats:
        for i in range(3):
            for j in range(3):
                require(M[i][j] == M[j][i], 'd3 symmetry')
                g = Z
                for k in range(3):
                    g = d3_add(g, d3_mul(M[i][k], d3_conj(M[j][k])))
                require(g == (t32 if i == j else Z), 'd3 unitarity')
    for p in range(6):
        for q in range(p, 6):
            ip = Z
            for i in range(3):
                for j in range(3):
                    ip = d3_add(ip, d3_mul(d3_conj(mats[p][i][j]), mats[q][i][j]))
            require(ip == (t96 if p == q else Z), 'd3 orthogonality')
    print('Dimension 3 OK: 6 exact symmetric unitaries verified over Z[omega,sqrt(2),sqrt(3),sqrt(-5)].')

# ==============================================================================
# PART 2: Exact zero-float root isolation + integer Banach contraction for d in {5, 7, 9, 11, 13}
# ==============================================================================
S0 = 1 << 80
S = 1 << 50
R = 1 << 20

CYCLOTOMIC_POLYS = {
    5:  [1, 1, 1, 1, 1],
    7:  [1, 1, 1, 1, 1, 1, 1],
    9:  [1, 0, 0, 1, 0, 0, 1],
    11: [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    13: [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
}

def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out

def check_min_poly_identity(d, min_poly):
    """Verify z^deg * P_d(z + z^-1) == Phi_d(z) as exact integer polynomials."""
    deg = len(min_poly) - 1
    lhs = [0] * (2 * deg + 1)
    pw = [1]
    for k, ck in enumerate(min_poly):
        shift = deg - k
        for j, coeff in enumerate(pw):
            lhs[shift + j] += ck * coeff
        pw = poly_mul(pw, [1, 0, 1])
    require(lhs == CYCLOTOMIC_POLYS[d], 'cyclotomic identity')

def eval_poly_scaled(poly, num, den):
    """Compute den^deg * poly(num / den) exactly in integers."""
    deg = len(poly) - 1
    total = 0
    num_pow = 1
    den_pow = 1
    for _ in range(deg):
        den_pow *= den
    for k, ck in enumerate(poly):
        total += ck * num_pow * den_pow
        num_pow *= num
        if k < deg:
            den_pow //= den
    return total

def enclose_zeta_powers(d, cert):
    """Certify cos(2*pi/d) in [C1, C1+1]/S0 and sin(2*pi/d) in [S1, S1+delta]/S0 using ZERO floats,
    then propagate exact integer enclosures (c_t +/- ec_t, s_t +/- es_t)/S0 for zeta_d^t, t=0..d-1.
    """
    poly = cert['min_poly']
    C1 = cert['C1']
    S1 = cert['S1']
    delta = cert['delta']
    brackets = cert['lower_brackets_1000']
    require(type(C1) is int and type(S1) is int and type(delta) is int and delta >= 1, 'root types')
    require(0 < C1 < S0 and 0 < S1 < S0, 'first quadrant')

    check_min_poly_identity(d, poly)
    deg = len(poly) - 1
    require(len(brackets) == deg - 1, 'bracket count')

    prev_hi = None
    for lo, hi in brackets:
        require(type(lo) is int and type(hi) is int and lo < hi, 'bracket order')
        if prev_hi is not None:
            require(prev_hi < lo, 'disjoint brackets')
        v_lo = eval_poly_scaled(poly, lo, 1000)
        v_hi = eval_poly_scaled(poly, hi, 1000)
        require(v_lo * v_hi < 0, 'lower root sign change')
        prev_hi = hi
    require(prev_hi * S0 < 2 * C1 * 1000, 'top bracket disjoint')
    v_top_lo = eval_poly_scaled(poly, 2 * C1, S0)
    v_top_hi = eval_poly_scaled(poly, 2 * (C1 + 1), S0)
    require(v_top_lo * v_top_hi < 0, 'top root sign change')

    require(S1 * S1 + (C1 + 1) * (C1 + 1) <= S0 * S0, 'sin lower bound')
    require((S1 + delta) * (S1 + delta) + C1 * C1 >= S0 * S0, 'sin upper bound')

    powers = [(S0, 0, 0, 0)]
    c1, ec1, s1, es1 = C1, 1, S1, delta
    for _ in range(1, d):
        ct, ect, st, est = powers[-1]
        re_num = ct * c1 - st * s1
        im_num = ct * s1 + st * c1
        re_c = re_num // S0
        im_c = im_num // S0
        re_err_num = (abs(ct) * ec1 + abs(c1) * ect + ect * ec1) + (abs(st) * es1 + abs(s1) * est + est * es1)
        im_err_num = (abs(ct) * es1 + abs(s1) * ect + ect * es1) + (abs(st) * ec1 + abs(c1) * est + est * ec1)
        re_e = 1 + (re_err_num + S0 - 1) // S0
        im_e = 1 + (im_err_num + S0 - 1) // S0
        powers.append((re_c, re_e, im_c, im_e))
    return powers

def exact_coeff_table(d):
    m = (d + 1) // 2
    inv2 = (d + 1) // 2
    table = {}
    for r in range(m):
        for s in range(r + 1, m):
            dc = ((s - r) * inv2) % d
            mat = {}
            for a in range(m):
                As = [0] if a == 0 else [a, d - a]
                for b in range(m):
                    Bs = [0] if b == 0 else [b, d - b]
                    counts = [0] * d
                    for A in As:
                        for B in Bs:
                            for k in range(d):
                                t = (dc * k * k + (B - A) * k) % d
                                counts[t] += 1
                    mat[(a, b)] = counts
            table[(r, s)] = mat
    return table

def verify_chirped_cert(d, cert):
    require(cert['d'] == d and d % 2 == 1 and d >= 5, 'dimension')
    m = (d + 1) // 2
    N = 2 * m * (m - 1)
    X = cert['X']
    B = cert['B']
    require(len(X) == N and len(B) == N and all(len(row) == N for row in B), 'dimensions')
    require(all(type(v) is int for v in X) and all(type(v) is int for row in B for v in row), 'integers')

    powers = enclose_zeta_powers(d, cert)
    table = exact_coeff_table(d)

    C_re, E_re, C_im, E_im = {}, {}, {}, {}
    for (r, s), mat in table.items():
        cr = [[0] * m for _ in range(m)]
        er = [[0] * m for _ in range(m)]
        ci = [[0] * m for _ in range(m)]
        ei = [[0] * m for _ in range(m)]
        for (a, b), counts in mat.items():
            vr = vr_e = vi = vi_e = 0
            for t, cnt in enumerate(counts):
                if cnt:
                    rc, re, ic, ie = powers[t]
                    vr += cnt * rc
                    vr_e += cnt * re
                    vi += cnt * ic
                    vi_e += cnt * ie
            cr[a][b], er[a][b] = vr, vr_e
            ci[a][b], ei[a][b] = vi, vi_e
        C_re[(r, s)], E_re[(r, s)] = cr, er
        C_im[(r, s)], E_im[(r, s)] = ci, ei

    def idx_u(r, j):
        return 2 * (r * (m - 1) + (j - 1))

    def idx_v(r, j):
        return 2 * (r * (m - 1) + (j - 1)) + 1

    U = [[S] + [X[idx_u(r, j)] for j in range(1, m)] for r in range(m)]
    V = [[0] + [X[idx_v(r, j)] for j in range(1, m)] for r in range(m)]

    # F_hat[i], dF[i] at scale S0 * S^2
    # J_hat[i][k], dJ[i][k] at scale S0 * S
    # L_bound[i] at scale S0: ||DF_i(x) - DF_i(X/S)||_1 <= (R/S) * (L_bound[i] / S0)
    F_hat = [0] * N
    dF = [0] * N
    J_hat = [[0] * N for _ in range(N)]
    dJ = [[0] * N for _ in range(N)]
    L_bound = [0] * N

    row = 0
    for r in range(m):
        for j in range(1, m):
            iu, iv = idx_u(r, j), idx_v(r, j)
            F_hat[row] = S0 * (U[r][j] * U[r][j] + V[r][j] * V[r][j] - S * S)
            dF[row] = 0
            J_hat[row][iu] = S0 * 2 * U[r][j]
            J_hat[row][iv] = S0 * 2 * V[r][j]
            L_bound[row] = 4 * S0
            row += 1

    for r in range(m):
        for s in range(r + 1, m):
            crM, erM = C_re[(r, s)], E_re[(r, s)]
            ciM, eiM = C_im[(r, s)], E_im[(r, s)]
            re_c = re_e = im_c = im_e = 0
            lip = 0
            for a in range(m):
                for b in range(m):
                    cr, er = crM[a][b], erM[a][b]
                    ci, ei = ciM[a][b], eiM[a][b]
                    ur, vr = U[r][a], V[r][a]
                    us, vs = U[s][b], V[s][b]
                    p_re = ur * us + vr * vs
                    p_im = ur * vs - vr * us
                    re_c += cr * p_re - ci * p_im
                    re_e += er * abs(p_re) + ei * abs(p_im)
                    im_c += ci * p_re + cr * p_im
                    im_e += ei * abs(p_re) + er * abs(p_im)
                    if a > 0:
                        iu, iv = idx_u(r, a), idx_v(r, a)
                        J_hat[row][iu] += cr * us - ci * vs
                        dJ[row][iu] += er * abs(us) + ei * abs(vs)
                        J_hat[row][iv] += cr * vs + ci * us
                        dJ[row][iv] += er * abs(vs) + ei * abs(us)
                        J_hat[row + 1][iu] += ci * us + cr * vs
                        dJ[row + 1][iu] += ei * abs(us) + er * abs(vs)
                        J_hat[row + 1][iv] += ci * vs - cr * us
                        dJ[row + 1][iv] += ei * abs(vs) + er * abs(us)
                    if b > 0:
                        iu, iv = idx_u(s, b), idx_v(s, b)
                        J_hat[row][iu] += cr * ur + ci * vr
                        dJ[row][iu] += er * abs(ur) + ei * abs(vr)
                        J_hat[row][iv] += cr * vr - ci * ur
                        dJ[row][iv] += er * abs(vr) + ei * abs(ur)
                        J_hat[row + 1][iu] += ci * ur - cr * vr
                        dJ[row + 1][iu] += ei * abs(ur) + er * abs(vr)
                        J_hat[row + 1][iv] += ci * vr + cr * ur
                        dJ[row + 1][iv] += ei * abs(vr) + er * abs(ur)
                    if a > 0 and b > 0:
                        lip += 4 * ((abs(cr) + er) + (abs(ci) + ei))
            F_hat[row], dF[row] = re_c, re_e
            F_hat[row + 1], dF[row + 1] = im_c, im_e
            L_bound[row] = lip
            L_bound[row + 1] = lip
            row += 2
    require(row == N, 'row count')

    dJ_rowsum = [sum(dJ[j]) for j in range(N)]
    J_cols = list(zip(*J_hat))

    eta_num = 0
    kappa_num = 0
    S0_S2 = S0 * S * S
    S0_S3 = S0 * S * S * S
    for i, brow in enumerate(B):
        # |(B/S)*F(X/S)|_i <= eta_i / (S0 * S^3)
        bf_center = sum(bij * fj for bij, fj in zip(brow, F_hat))
        bf_err = sum(abs(bij) * dfj for bij, dfj in zip(brow, dF))
        eta_i = abs(bf_center) + bf_err
        if eta_i > eta_num:
            eta_num = eta_i

        # ||I - (B/S)*DF(x)||_inf <= kappa_i / (S0 * S^3)
        # B has scale S, L_bound has scale S0, so err_lip has scale S * S0.
        # Multiplying by r = R / S gives R * err_lip / (S0 * S^2) = (S * R * err_lip) / (S0 * S^3).
        res_id = 0
        for k in range(N):
            prod = sum(bij * jcol for bij, jcol in zip(brow, J_cols[k]))
            target = S0_S2 if i == k else 0
            res_id += abs(target - prod)
        err_j = sum(abs(bij) * dj for bij, dj in zip(brow, dJ_rowsum))
        err_lip = sum(abs(bij) * lj for bij, lj in zip(brow, L_bound))
        kappa_i = S * (res_id + err_j) + S * R * err_lip
        if kappa_i > kappa_num:
            kappa_num = kappa_i

    require(100 * kappa_num < S0_S3, 'contraction')
    require(100 * (S * eta_num + R * kappa_num) < R * S0_S3, 'inclusion')
    return eta_num, kappa_num

def cert_integer_bounds(eta_num, kappa_num):
    """Exact integer bounds derived solely from (eta_num, kappa_num) without floating point."""
    S0_S3 = S0 * S * S * S
    inv_kappa_floor = S0_S3 // kappa_num
    margin_floor = (R * S0_S3) // (S * eta_num + R * kappa_num)
    kappa_neg_exp = 0
    while (kappa_num << (kappa_neg_exp + 1)) <= S0_S3:
        kappa_neg_exp += 1
    eta_neg_exp = 0
    while eta_num > 0 and (eta_num << (eta_neg_exp + 1)) <= S0_S3:
        eta_neg_exp += 1
    return inv_kappa_floor, margin_floor, kappa_neg_exp, eta_neg_exp

def main():
    verify_d3()
    certs = json.loads(CHIRPED_CERTS_PATH.read_text())
    require(set(certs.keys()) == {'5', '7', '9', '11', '13'}, 'chirped keys')
    for d in (5, 7, 9, 11, 13):
        eta_n, kap_n = verify_chirped_cert(d, certs[str(d)])
        inv_k, margin, k_exp, e_exp = cert_integer_bounds(eta_n, kap_n)
        print(
            f'Dimension {d:2d} OK (chirped circulant contraction): '
            f'eta <= 2^-{e_exp}, kappa <= 2^-{k_exp} (1/kappa >= {inv_k}), '
            f'inclusion margin >= {margin}.'
        )

if __name__ == '__main__':
    main()
