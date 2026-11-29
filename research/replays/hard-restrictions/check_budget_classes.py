"""Exercise the class-sensitive interval extension and the Möbius-ladder checkpoint."""

from collections import Counter
from itertools import product
from random import Random


def intervals(cutoffs, classes):
    last = {}
    result = []
    for s, c in zip(cutoffs, classes):
        prev = last.get(c, -1)
        last[c] = max(prev, s)
        result.append((prev+1, last[c]))
    return result


def possible(a, b, delta):
    return a[0] <= a[1] and b[0] <= b[1] and a[0] <= b[1]+delta and b[0] <= a[1]+delta


def endpoint_cases():
    count = 0
    for a,b,c,d in product(range(-1,6), repeat=4):
        for delta in range(4):
            slow = any(abs(x-y) <= delta for x in range(a,b+1) for y in range(c,d+1))
            assert possible((a,b),(c,d),delta) == slow
            count += 1
    return count


def test_colored(seed=20261129):
    rng = Random(seed)
    scenarios = 0
    for class_count in (1,2,3,4):
        for rows in (8,16,32,64):
            for _ in range(64):
                good_row = rng.randrange(rows)
                true_k = (rows-1-good_row, good_row)
                minima = [[rng.randrange(14,20) for _ in range(class_count)] for side in range(2)]
                delta = max(abs(x-y) for x in minima[0] for y in minima[1])
                colors = [[rng.randrange(class_count) for k in range(rows)] for side in range(2)]
                chosen_intervals = []
                for side in range(2):
                    cutoffs = []
                    for k, color in enumerate(colors[side]):
                        size = minima[side][color]
                        cutoffs.append(size+rng.randrange(7) if k >= true_k[side] else rng.randrange(size))
                    chosen_intervals.append(intervals(cutoffs, colors[side]))
                kept = [i for i in range(rows) if possible(chosen_intervals[0][rows-1-i], chosen_intervals[1][i], delta)]
                assert good_row in kept
                pairs = Counter((colors[0][rows-1-i], colors[1][i]) for i in kept)
                assert max(pairs.values()) <= delta+1
                assert len(kept) <= len(set(colors[0])) * len(set(colors[1])) * (delta+1)
                scenarios += 1
    return scenarios


def moebius():
    n=32
    edges = [frozenset((i,(i+1)%n)) for i in range(n)] + [frozenset((i,i+16)) for i in range(16)]
    assert len(set(edges)) == 48
    independent = set(range(0,16,2)) | set(range(17,30,2))
    assert len(independent) == 15 and all(not e <= independent for e in edges)
    for start in (0,1):
        alternating = set(range(start,n,2))
        assert any(e <= alternating for e in edges)

    def table(b,c,i,j):
        if i >= len(edges) or j >= len(edges):
            return False
        equal = i==j
        incident = i!=j and not edges[i].isdisjoint(edges[j])
        return ((not b or c) and equal) or (not c and incident)

    assert table(1,1,0,0)
    for k in range(6):
        assert not table(1,1,1<<k,0) and not table(1,1,0,1<<k)
    assert table(0,0,0,0) and not table(1,0,0,0) and table(1,1,0,0)
    return len(edges)


if __name__=='__main__':
    print(f'{endpoint_cases()} closed integer interval cases agree with explicit witness enumeration.')
    print(f'{test_colored()} two-grid scenarios with class-dependent minima retain the planted unique row and obey each class-pair bound.')
    print(f'{moebius()} Möbius-ladder edges, 15-vertex independent set, both potential 16-sets refuted, and 14 essential input witnesses.')
