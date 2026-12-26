"""Static AST audit of all verification scripts, certificate integrity checks, and Lean 4 axiom audit."""
import ast
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
ANALYSIS_DIR = ROOT.joinpath('analysis')
DATA_DIR = ROOT.joinpath('data')
FORMAL_DIR = ROOT.joinpath('formal')

SOURCES = [
    'verify_blocks_and_tiles.py',
    'verify_small_d.py',
    'verify_schedules.py',
    'tamper.py',
    'audit.py',
]
APPROVED_IMPORTS = {
    'ast',
    'collections',
    'contextlib',
    'copy',
    'io',
    'itertools',
    'json',
    'pathlib',
    're',
    'sys',
    'verify_blocks_and_tiles',
    'verify_small_d',
    'verify_schedules',
}

def ensure(ok, reason):
    if not ok:
        raise RuntimeError(reason)

def scan_ast(code, name):
    tree = ast.parse(code, name)
    for node in ast.walk(tree):
        msg = f'{name} line {getattr(node, "lineno", 0)}'
        if isinstance(node, ast.Constant):
            ensure(type(node.value) in (int, str, bool, type(None)), msg + ' non-integer literal')
        if isinstance(node, ast.Name):
            ensure(node.id not in ('float', 'complex', 'eval', 'exec', 'compile', '__import__', 'pow'), msg + ' banned name')
        if isinstance(node, ast.Attribute):
            ensure(node.attr not in ('float', 'complex', '__truediv__', '__rtruediv__', '__pow__', 'truediv'), msg + ' banned attribute')
        if isinstance(node, ast.Import):
            ensure(all(alias.name in APPROVED_IMPORTS for alias in node.names), msg + ' unapproved import')
        if isinstance(node, ast.ImportFrom):
            ensure(node.level == 0 and node.module in APPROVED_IMPORTS, msg + ' unapproved from-import')
        ensure(not isinstance(node, ast.Div), msg + ' true division')
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            ensure(isinstance(node.right, ast.Constant) and type(node.right.value) is int and node.right.value >= 0, msg + ' bad exponent')
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Pow):
            ensure(isinstance(node.value, ast.Constant) and type(node.value.value) is int and node.value.value >= 0, msg + ' bad augmented exponent')

def lean_decls():
    src = FORMAL_DIR.joinpath('GirardAllOdd.lean').read_text()
    banned = re.search(
        r'\b(axiom|sorry|admit|native_decide|unsafe|partial|import|Rat|implemented_by|extern|opaque|constant|Float|macro|elab|syntax|meta)\b',
        src,
    )
    ensure(banned is None, f'Lean banned token: {banned.group(0) if banned else ""}')
    decls = re.findall(r'^theorem\s+(\w+)', src, re.M)
    ensure(len(decls) == len(set(decls)) and len(decls) == 66, f'Lean theorem count: {len(decls)}')
    return ['GirardAllOdd.' + name for name in decls]

def check_data_and_crossrefs():
    def reject_nonint(token):
        raise ValueError('non-integer JSON token ' + token)

    def read_int_json(path_obj):
        return json.loads(path_obj.read_text(), parse_float=reject_nonint, parse_constant=reject_nonint)

    tiles = read_int_json(DATA_DIR.joinpath('base_tiles.json'))
    certs = read_int_json(DATA_DIR.joinpath('chirped_certs.json'))

    # Cross-check every base tile (tile grouping, block kind, cycle length m, a-labels, b-labels)
    lean_src = FORMAL_DIR.joinpath('GirardAllOdd.lean').read_text()
    tile_order = ['T_8', 'B4B5C3', 'B3C4C4', 'B3C3C3', 'B3C5C5', 'B5C6', 'B5C4C4']
    lean_theorem_names = {
        'T_8': 'tile_T8',
        'B4B5C3': 'tile_B4B5C3',
        'B3C4C4': 'tile_B3C4C4',
        'B3C3C3': 'tile_B3C3C3',
        'B3C5C5': 'tile_B3C5C5',
        'B5C6': 'tile_B5C6',
        'B5C4C4': 'tile_B5C4C4',
    }
    ensure(set(tiles.keys()) == set(tile_order), 'base_tiles keys')

    block_re = re.compile(r'blockTags(B3|B4|B5|Cm\s+(\d+))\s+(\[[0-9, -]+\])\s+(\[[0-9, ]+\])')
    total_blocks = 0
    for name in tile_order:
        thm_name = lean_theorem_names[name]
        m_thm = re.search(r'theorem\s+' + thm_name + r'\b.*?by\s+decide', lean_src, re.S)
        ensure(m_thm is not None, f'missing Lean tile theorem {thm_name}')
        lean_blocks = []
        for g_kind, g_m, la, lb in block_re.findall(m_thm.group(0)):
            kind = f'C{g_m}' if g_m else g_kind
            lean_blocks.append([kind, json.loads(la), json.loads(lb)])
        ensure(lean_blocks == tiles[name], f'Lean tile mismatch on {name}')
        total_blocks += len(lean_blocks)

    all_lean_blocks = block_re.findall(lean_src)
    ensure(len(all_lean_blocks) == total_blocks, f'unexpected extra blockTags in Lean: {len(all_lean_blocks)} vs {total_blocks}')

    # Check chirped_certs keys
    ensure(set(certs.keys()) == {'5', '7', '9', '11', '13'}, 'chirped_certs keys')

    # Check CheckAxioms.lean covers all 66 theorems in exact order
    decls = lean_decls()
    check_axioms_src = FORMAL_DIR.joinpath('CheckAxioms.lean').read_text()
    printed = re.findall(r'^#print axioms (\S+)$', check_axioms_src, re.M)
    ensure(printed == decls, f'CheckAxioms.lean mismatch: {len(printed)} vs {len(decls)}')

    print(f'Data, Lean tile cross-checks ({total_blocks} blocks across 7 tiles), and Lean token audit OK ({len(decls)} theorems).')

def main():
    if len(sys.argv) == 1:
        for src_name in SOURCES:
            scan_ast(ANALYSIS_DIR.joinpath(src_name).read_text(), src_name)
        controls = [
            'x = 1.5',
            'x = 3j',
            'x = float(1)',
            'x = complex(1)',
            'a = 1 / 2',
            'a /= 2',
            'x = 2 ** -1',
            'x **= -1',
            'import numpy',
            'from scipy import optimize',
            'x = pow(2, -1)',
        ]
        for snippet in controls:
            try:
                scan_ast(snippet, 'control')
            except RuntimeError:
                continue
            raise RuntimeError('AST missed negative control: ' + snippet)
        check_data_and_crossrefs()
        print(f'AST OK: {len(SOURCES)} verification scripts clean, {len(controls)} negative controls rejected.')
    elif sys.argv[1] == 'axioms':
        log_path = Path(sys.argv[2]) if len(sys.argv) > 2 else FORMAL_DIR.joinpath('axioms.log')
        lines = [ln for ln in log_path.read_text().splitlines() if ln.strip()]
        decls = lean_decls()
        ensure(len(lines) == len(decls), f'axiom line count {len(lines)} != {len(decls)}')
        used = set()
        zero_axiom = 0
        for decl, line in zip(decls, lines):
            if line == f"'{decl}' does not depend on any axioms":
                zero_axiom += 1
                continue
            m = re.fullmatch("'" + re.escape(decl) + r"' depends on axioms: \[([^\]]+)\]", line)
            ensure(m is not None, 'unexpected axiom line: ' + line)
            used.update(m[1].split(', '))
        ensure(used <= {'propext', 'Classical.choice', 'Quot.sound'}, f'disallowed axioms: {sorted(used)}')
        print(f'Lean axiom audit OK: {len(decls)} theorems ({zero_axiom} axiom-free), axioms used = {sorted(used)}.')
    else:
        raise RuntimeError('unknown mode')

if __name__ == '__main__':
    main()
