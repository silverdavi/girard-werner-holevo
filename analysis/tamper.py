"""Negative tamper tests: verify that corrupted certificates, blocks, schedules, radii, and contractions fail."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
from pathlib import Path
import json
import verify_blocks_and_tiles as vbt
import verify_small_d as vsd
import verify_schedules as vsc

ROOT = Path(__file__).resolve().parent.parent
BASE_TILES_PATH = ROOT.joinpath('data', 'base_tiles.json')
CHIRPED_CERTS_PATH = ROOT.joinpath('data', 'chirped_certs.json')

def expect_fail(fn, expected_msg):
    try:
        with redirect_stdout(StringIO()):
            fn()
    except ValueError as e:
        if str(e) != expected_msg:
            raise RuntimeError(f'expected {expected_msg!r}, got {str(e)!r}')
        return
    raise RuntimeError(f'accepted tampered input (expected {expected_msg!r})')

def main():
    count = 0

    # 1. Tamper every one of the 7 base tiles (a-tag edit and b-tag edit -> 14 rejections)
    tiles = json.loads(BASE_TILES_PATH.read_text())
    for name, parts in tiles.items():
        bad_a = deepcopy(parts)
        bad_a[0][1][0] += 1
        expect_fail(lambda ba=bad_a: vbt.verify_tile(ba), 'frequency')
        count += 1
        bad_b = deepcopy(parts)
        bad_b[0][2][0] = (bad_b[0][2][0] + 1) % 4
        expect_fail(lambda bb=bad_b: vbt.verify_tile(bb), 'phase pair')
        count += 1

    # 2. Tamper block unitary entries (B3, B5, C5 -> 3 rejections)
    orig_entry = vbt.block_entry
    def bad_b3(kind, i, j):
        if kind == 'B3' and {i, j} == {0, 1}:
            return vbt.term(-2)
        return orig_entry(kind, i, j)
    def bad_b5(kind, i, j):
        if kind == 'B5' and {i, j} == {0, 1}:
            return vbt.term(-2)
        return orig_entry(kind, i, j)
    def bad_c5(kind, i, j):
        if kind == 'C5' and {i, j} == {0, 2}:
            return vbt.term(-2)
        return orig_entry(kind, i, j)
    try:
        vbt.block_entry = bad_b3
        expect_fail(lambda: vbt.verify_block('B3'), 'unitarity')
        count += 1
        vbt.block_entry = bad_b5
        expect_fail(lambda: vbt.verify_block('B5'), 'unitarity')
        count += 1
        vbt.block_entry = bad_c5
        expect_fail(lambda: vbt.verify_block('C5'), 'unitarity')
        count += 1
    finally:
        vbt.block_entry = orig_entry

    # 3. Tamper d = 3 exact matrix (sign flip -> unitarity failure, 1 rejection)
    mats3 = vsd.build_d3_basis()
    mats3[2][0][1] = vsd.d3_neg(mats3[2][0][1])
    mats3[2][1][0] = vsd.d3_neg(mats3[2][1][0])
    expect_fail(lambda: vsd.verify_d3(mats3), 'd3 unitarity')
    count += 1

    # 4. Tamper chirped contraction certificates for d = 5, 7, 9, 11, 13 (15 rejections)
    certs = json.loads(CHIRPED_CERTS_PATH.read_text())
    for d in (5, 7, 9, 11, 13):
        c1 = deepcopy(certs[str(d)])
        c1['X'][0] += 10 * vsd.R
        expect_fail(lambda dd=d, cc=c1: vsd.verify_chirped_cert(dd, cc), 'inclusion')
        count += 1

        c2 = deepcopy(certs[str(d)])
        c2['B'][0] = [0] * len(c2['X'])
        expect_fail(lambda dd=d, cc=c2: vsd.verify_chirped_cert(dd, cc), 'contraction')
        count += 1

        c3 = deepcopy(certs[str(d)])
        c3['C1'] += 100
        expect_fail(lambda dd=d, cc=c3: vsd.verify_chirped_cert(dd, cc), 'top root sign change')
        count += 1

    # 5. Radius-inflation tamper test: r = 2^-5 (R = 2^45) at d = 5 must fail contraction (1 rejection)
    orig_R = vsd.R
    try:
        vsd.R = 1 << 45
        expect_fail(lambda: vsd.verify_chirped_cert(5, certs['5']), 'contraction')
        count += 1
    finally:
        vsd.R = orig_R

    # 6. Tamper explicit vertex schedule at d = 17 and d = 31 (swap two vertices -> duplicate edge, 2 rejections)
    for d in (17, 31):
        rnds = vsc.build_schedule(d, tiles)
        bad_rnds = deepcopy(rnds)
        vs0 = bad_rnds[1][0][1]
        vs1 = bad_rnds[1][1][1]
        vs0[0], vs1[0] = vs1[0], vs0[0]
        expect_fail(lambda dd=d, br=bad_rnds: vsc.verify_full_vertex_schedule(dd, br), 'duplicate edge')
        count += 1

    print(f'Tamper checks OK: rejected all {count} corrupted certificates, blocks, radii, contractions, and schedules.')

if __name__ == '__main__':
    main()
