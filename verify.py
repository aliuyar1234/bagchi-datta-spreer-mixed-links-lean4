"""Rebuild the example and check all inclusion kernels over F_2, without Lean."""

from ast import literal_eval
from collections import Counter
from itertools import combinations
from pathlib import Path


CORE = """
-0123 +0127 -0136 -0145 +0146 -0157 +0235 -0246 +0247 +0256
+0345 -0347 +0367 -0567 -1234 -1245 -1256 -1267 +1347 +1356
-1357 +1467 -2346 +2357 -2367 -2457 +3456 +4567
"""


def boundary(chain):
    out = Counter()
    for simplex, a in chain.items():
        a *= (-1) ** sum(x > y for x, y in combinations(simplex, 2))
        t = tuple(sorted(simplex))
        for j in range(len(t)):
            out[t[:j] + t[j + 1:]] += (-1) ** j * a
    return {t: a for t, a in out.items() if a}


def construct():
    core = {tuple(map(int, s[1:])): int(s[0] + '1') for s in CORE.split()}
    assert len(core) == 28 and not boundary(core)
    four = {(8, 9, 10, 11, 12): 1}
    for i in range(4):
        old = (i, 4 + i, 4 + (i ^ 2), i ^ 1)
        new = (8 + i, 8 + (i ^ 3), 12, 8 + (i ^ 2), 8 + (i ^ 1))
        for j in range(1, 5):
            four[old[j - 1:] + new[:j]] = (-1) ** j
    z = Counter(core)
    z.update(boundary(four))
    z = {t: a for t, a in z.items() if a}
    assert len(z) == 73 and all(abs(a) == 1 for a in z.values()) and not boundary(z)
    data = Path(__file__).with_name('Bagchi').joinpath('Example.lean').read_text()
    literal = data.split('def Z : Signed := ', 1)[1].split('\n\n', 1)[0]
    assert literal_eval(literal) == [(list(t), z[t]) for t in sorted(z)]
    return z


def check_links(faces):
    vertices, edges, triangles, facets = faces
    # Every edge link must be a single cycle. This checks the surface condition.
    for e in edges:
        graph = [set(t).difference(e) for t in facets if set(e) <= set(t)]
        deg = Counter(v for pair in graph for v in pair)
        assert set(deg.values()) == {2}, e
        seen = {min(deg)}
        while True:
            larger = seen.union(*(pair for pair in graph if seen & pair))
            if seen == larger:
                break
            seen = larger
        assert seen == deg.keys(), e

    for (v,) in vertices:
        graph = {tuple(x for x in t if x != v) for t in triangles if v in t}
        nv = set(range(13)) - {v}
        chi = len(nv) - len(graph) + sum(v in t for t in facets)
        assert chi == (0 if v < 8 else 2), v
        for t in combinations(sorted(nv), 3):
            if set(combinations(t, 2)) <= graph:
                assert t in triangles, (v, t)
        # Remove vertices with a clique of remaining neighbours, down to the root.
        while any((x < 8) != (v < 8) for x in nv):
            for x in sorted(nv):
                if (x < 8) == (v < 8):
                    continue
                adjacent = sorted(y for y in nv if tuple(sorted((x, y))) in graph)
                if len(adjacent) == 3 and set(combinations(adjacent, 2)) <= graph:
                    nv.remove(x)
                    break
            else:
                raise AssertionError(('no elimination', v, nv))
        assert set(combinations(sorted(nv), 2)) <= graph


def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def check_inclusions(faces):
    count = 1 << len(faces[0])
    for i in range(3):
        rows = {s: 1 << j for j, s in enumerate(faces[i])}
        row_masks = {sum(1 << v for v in s): r for s, r in rows.items()}
        columns = {sum(1 << v for v in t): sum(rows[s] for s in combinations(t, i + 1))
                   for t in faces[i + 1]}
        full = rank(columns.values())
        for w in range(count):
            outside = sum(r for s, r in row_masks.items() if s & ~w)
            projected = rank(c & outside for c in columns.values())
            induced = rank(c for t, c in columns.items() if not (t & ~w))
            # dim(B_i(X) intersect C_i(X[W])) minus dim B_i(X[W]).
            assert full - projected - induced == 0, (i, w)
        print(f'H_{i}: rank of full boundary = {full}; all {count} kernels zero over F_2')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    z = construct()
    faces = [{s for t in z for s in combinations(t, k)} for k in range(1, 5)]
    assert [len(f) for f in faces] == [13, 78, 146, 73]
    assert faces[0] == {(v,) for v in range(13)}
    print('73 signed tetrahedra agree with Lean; integral boundary zero; f = (13, 78, 146, 73)')
    check_links(faces)
    print('Links: 8 tori, 5 spheres; clique and elimination checks passed')
    check_inclusions(faces)
