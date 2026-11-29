"""Public algorithms with no gate-surplus bound.

The evaluator accepts an integer mask and returns a hashable address. The
range bound is an advertised upper bound on the number of possible addresses.
These quasipolynomial searches can be large. All graph outputs are checked
against the supplied edge masks.
"""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import ceil, log

from one_extra import bits, subsets


def address_classes(evaluate, coordinates):
    origin = evaluate(0)
    classes = {}
    for bit in bits(coordinates):
        label = evaluate(bit)
        if label != origin:
            classes[label] = classes.get(label, 0) | bit
    return tuple(classes.values())


class LocalPatterns:
    def __init__(self, evaluate):
        self.evaluate = lru_cache(maxsize=None)(evaluate)
        self.feasible = lru_cache(maxsize=None)(self._feasible)
        self.removal_order = lru_cache(maxsize=None)(self._removal_order)

    def _feasible(self, block):
        points = [(x, self.evaluate(x)) for x in subsets(block)]
        result = set()
        for pattern in subsets(block):
            labels = {}
            for x, address in points:
                hits = (x & pattern).bit_count()
                if hits <= 1 and labels.setdefault(address, hits) != hits:
                    break
            else:
                result.add(pattern)
        return frozenset(result)

    def _removal_order(self, block):
        family = self.feasible(block)
        neighbors = {x: {x ^ b for b in bits(block) if x ^ b in family} for x in family}
        order = {}
        while neighbors:
            vertex = min(neighbors, key=lambda x: (len(neighbors[x]), x))
            order[vertex] = len(order)
            for other in neighbors.pop(vertex):
                neighbors[other].remove(vertex)
        return order

    def classifier(self, training, positive, coordinates):
        predicted = positive
        for unseen in bits(coordinates ^ training):
            order = self.removal_order(training | unseen)
            low, high = positive, positive | unseen
            if high in order and (low not in order or order[high] > order[low]):
                predicted |= unseen
        return predicted


def list_positive_supports(evaluate, coordinates, range_bound):
    """List supports when F(empty)=0 and every essential singleton is positive."""
    if coordinates < 0 or range_bound < 1:
        raise ValueError("expected a nonnegative coordinate mask and a positive range bound")
    local = LocalPatterns(evaluate)
    classes = address_classes(local.evaluate, coordinates)
    reps = []
    possibilities = [0]
    d = range_bound.bit_length() - 1
    for group in classes:
        new_bit = group & -group
        tests = []
        for count in range(min(d, len(reps)) + 1):
            for old in combinations(reps, count):
                block = new_bit | sum(old)
                tests.append((block, local.feasible(block)))
        possibilities = [pattern for old in possibilities for pattern in (old, old | new_bit)
                         if all((pattern & block) in allowed for block, allowed in tests)]
        reps.append(new_bit)
    return [sum(group for rep, group in zip(reps, classes) if mask & rep) for mask in possibilities]


def repair_edges(predicted, edges):
    added = 0
    for edge in edges:
        if not predicted & edge:
            added |= edge
    return predicted | added


def recover_unrestricted_cover(evaluate, coordinates, edges, range_bound):
    """Return a cover no larger than the support of every fitting decoded F.

    At small ranges the direct singleton-label enumeration is quicker. For
    larger ranges the admissible training sets and their majorities give the
    quasipolynomial guarantee. Both branches need only the public evaluator.
    """
    if coordinates < 0 or range_bound < 1:
        raise ValueError("expected a nonnegative coordinate mask and a positive range bound")
    edges = tuple(edges)
    if any(edge.bit_count() != 2 or edge & ~coordinates for edge in edges):
        raise ValueError("an edge must have two endpoints in the supplied universe")
    if not edges:
        return 0
    local = LocalPatterns(evaluate)
    classes = address_classes(local.evaluate, coordinates)
    coords = tuple(bits(coordinates))
    n = len(coords)
    d = range_bound.bit_length() - 1
    training_size = min(n, max(1, 8 * d))
    rounds = 10 * ceil(log(n + 1))
    best = repair_edges(0, edges)

    def consider(predicted):
        nonlocal best
        cover = repair_edges(predicted, edges)
        if cover.bit_count() < best.bit_count():
            best = cover

    if len(classes) <= training_size * rounds * (2 * n + 1).bit_length():
        for flags in range(1 << len(classes)):
            consider(sum(group for i, group in enumerate(classes) if flags & (1 << i)))
    else:
        pool = set()
        for count in range(training_size + 1):
            for sample in combinations(coords, count):
                training = sum(sample)
                for positive in subsets(training):
                    pool.add(local.classifier(training, positive, coordinates))
        for choices in combinations_with_replacement(sorted(pool), rounds):
            majority = sum(bit for bit in coords if 2 * sum(bool(x & bit) for x in choices) > rounds)
            consider(majority)
    assert all(best & edge for edge in edges)
    return best
