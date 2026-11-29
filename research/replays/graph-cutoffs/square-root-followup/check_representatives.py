"""Exercise prefix and saturation algorithms using only the public address for each query."""

from collections import deque
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random
import sys


def atoms(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def prefix(order, address, adjacency=None):
    current = {address(0): 0}
    probes = 1
    for v in order:
        bit = 1 << v
        nxt = current.copy()
        for mask in current.values():
            if adjacency is not None and adjacency[v] & mask:
                continue
            proposal = mask | bit
            a = address(proposal)
            probes += 1
            if a not in nxt or nxt[a].bit_count() < proposal.bit_count():
                nxt[a] = proposal
        current = nxt
    return tuple(current.values()), probes


def saturate(n, address, seeds=(0,)):
    full = (1 << n) - 1
    at_address = {}
    pending = deque()
    probes = 0

    def propose(mask):
        nonlocal probes
        a = address(mask)
        probes += 1
        if a not in at_address or mask.bit_count() > at_address[a].bit_count():
            at_address[a] = mask
            pending.append((a, mask))

    for seed in seeds:
        propose(seed)
    while pending:
        a, mask = pending.popleft()
        if at_address[a] != mask:
            continue
        for bit in atoms(full ^ mask):
            propose(mask | bit)
    return tuple(at_address.values()), probes


def within_cover_budget(mask, edges, budget):
    """Return a largest independent subset of mask if at most budget deletions suffice."""
    if budget < 0:
        return None
    for edge in edges:
        if mask & edge == edge:
            u, v = atoms(edge)
            candidates = (within_cover_budget(mask ^ u, edges, budget - 1),
                          within_cover_budget(mask ^ v, edges, budget - 1))
            return max((x for x in candidates if x is not None), key=int.bit_count, default=None)
    return mask


def independent(mask, edges):
    return all(mask & e != e for e in edges)


def graph_from_pairs(n, edges):
    adjacency = [0] * n
    for edge in edges:
        a, b = atoms(edge)
        adjacency[a.bit_length() - 1] |= b
        adjacency[b.bit_length() - 1] |= a
    return adjacency


def maximum_masks(masks):
    height = max(mask.bit_count() for mask in masks)
    return [mask for mask in masks if mask.bit_count() == height]


def exhaustive_small():
    rng = Random(173648)
    count = or_checks = strict = 0
    for n in (1, 2, 3):
        masks = range(1 << n)
        pairs = [sum(1 << i for i in e) for e in combinations(range(n), 2)]
        for edge_selector in range(1 << len(pairs)):
            graph = [e for i, e in enumerate(pairs) if (edge_selector >> i) & 1]
            adjacency = graph_from_pairs(n, graph)
            for truth in range(0, 1 << len(masks), 2):
                f = [(truth >> x) & 1 for x in masks]
                if not all(f[e] for e in graph):
                    continue
                ignored = sum(1 << j for j in range(n) if all(f[x] == f[x ^ (1 << j)] for x in masks))
                full = (1 << n) - 1
                local_maxima = [x for x in masks if not f[x] and all(f[x | bit] for bit in atoms(full ^ x))]
                all_zero_independent = all(f[x] or independent(x, graph) for x in masks)
                all_independent = [x for x in masks if independent(x, graph)]
                alpha = {x: max(y.bit_count() for y in all_independent if y & x == y) for x in masks}
                b = max(x.bit_count() - alpha[x] for x in local_maxima)
                if not all_zero_independent and b > 0:
                    strict += 1
                for labels in ([value for value in f], [(value, rng.randrange(3)) for value in f]):
                    address = labels.__getitem__
                    maximums, probes = saturate(n, address)
                    assert probes <= 1 + n * len(set(labels)) * (n + 1)
                    false_maximums = maximum_masks([x for x in maximums if not f[x]])
                    for x in false_maximums:
                        assert x & ignored == ignored and x in local_maxima
                    if graph:
                        two_colors, _ = saturate(n, address, (0, graph[0]))
                        opposite = maximum_masks([x for x in two_colors if f[x] != f[full]])
                        for x in opposite:
                            assert x != full and x & ignored == ignored
                            assert all(f[x | bit] != f[x] for bit in atoms(full ^ x))
                    solutions = [within_cover_budget(x, graph, b) for x in maximums]
                    assert max(y.bit_count() for y in solutions if y is not None) >= ignored.bit_count()
                    if all_zero_independent:
                        order = rng.sample(range(n), n)
                        reps, probes = prefix(order, address, adjacency)
                        assert probes <= 1 + n * len(set(labels))
                        assert max(x.bit_count() for x in reps) >= ignored.bit_count()
                    count += 1
            for color_count in range(1, 7):
                labels = [rng.randrange(color_count) for _ in masks]
                reps, _ = prefix(rng.sample(range(n), n), labels.__getitem__)
                compatible = []
                for jmask in masks:
                    values = {}
                    for x in masks:
                        values.setdefault(labels[x], set()).add(bool(x & ~jmask))
                    if all(len(bucket) == 1 for bucket in values.values()):
                        compatible.append(jmask)
                assert set(compatible) <= set(reps) and len(compatible) <= len(set(labels))
                or_checks += 1
    print(f'{count} exhaustive fitting-function/address refinements; {strict} positive-defect function/graph pairs')
    print(f'{or_checks} independent list checks for all compatible disjunction supports')


def stars():
    for leaves in [3, 8, 15, 29]:
        n = 2 + 2 * leaves
        edges = [(1 << center) | (1 << (2 + center * leaves + j)) for center in [0, 1] for j in range(leaves)]
        address = lambda x: ((x & 3).bit_count() % 2, x.bit_count() % 3)
        reps, _ = saturate(n, address)
        solutions = [within_cover_budget(x, edges, 2) for x in reps]
        assert max(x.bit_count() for x in solutions if x is not None) == 2 * leaves
        assert sum(1 for e in edges if e & ((1 << n) - 1) == e) == 2 * leaves
    print('four paired-star instances: exact recovery with defect two and up to 58 edges on a false input')


def static_examples():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'nonlinear-phase2'))
    from check_static_obstruction import Dictionary, Encoder, cycle, overlap_dictionary
    for n, groups, axes in [(99, 5, 4), (1539, 12, 16)]:
        ignored, edges = cycle(n)
        dictionary = Dictionary(overlap_dictionary(n, groups, axes), Fraction(1, 2))
        encoder = Encoder(dictionary, ((1 << n) - 1) ^ ignored, n, 1, 752)
        reps, probes = prefix(range(n), encoder.address, graph_from_pairs(n, edges))
        largest = max(reps, key=int.bit_count)
        assert independent(largest, edges) and largest.bit_count() == n // 2 and ignored in reps
        assert probes <= 1 + n * (2 * n + 3)
        print(f'{n}-cycle: {len(reps)} final addresses, {probes} forward calls, exact cover {(n + 1) // 2}')


if __name__ == '__main__':
    exhaustive_small()
    stars()
    static_examples()
