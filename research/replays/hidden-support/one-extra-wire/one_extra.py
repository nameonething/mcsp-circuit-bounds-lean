"""Exact support identities and a deterministic extractor for one repeated wire.

Coordinates and support sets are Python integer masks.  The public evaluator
maps such a mask to a hashable address.  The extractor receives no decoder.
All polynomial coefficients below are in the three-element field.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            break
        part = (part - 1) & mask


def combine(left, right, sign=1):
    merged = left.copy()
    for monomial, value in right.items():
        new = (merged.get(monomial, 0) + sign * value) % 3
        if new:
            merged[monomial] = new
        else:
            merged.pop(monomial, None)
    return merged


def multiply(left, right):
    # A product of 0/1 decoder bits is idempotent in each label variable.
    out = defaultdict(int)
    for s, a in left.items():
        for t, b in right.items():
            out[s | t] += a * b
    return {s: v % 3 for s, v in out.items() if v % 3}


def moments(evaluate):
    addresses = {}
    @lru_cache(maxsize=None)
    def m(mask):
        if not mask:
            return {0: 1}
        coefficient = {}
        for point in subsets(mask):
            address = evaluate(point)
            index = addresses.setdefault(address, len(addresses))
            term = 1 << index
            sign = -1 if (mask ^ point).bit_count() % 2 else 1
            coefficient[term] = (coefficient.get(term, 0) + sign) % 3
        return multiply(coefficient, coefficient)
    return m


def corrected_moments(m, anchor, outside):
    """Return the anchor-corrected rows, polynomials of degree at most eight."""
    if not anchor or anchor & (anchor - 1) or not outside or anchor & outside:
        raise ValueError("expected one pivot and a disjoint nonempty witness set")

    def product_series(left, right):
        @lru_cache(maxsize=None)
        def coefficients(mask):
            total = {}
            for side in subsets(mask):
                total = combine(total, multiply(left(side), right(mask ^ side)))
            return total
        return coefficients

    def a(mask, context=0):
        return m(mask | context | anchor)

    def b(mask, context=0):
        return combine(m(mask | context), a(mask, context), -1)

    @lru_cache(maxsize=None)
    def difference_a(mask):
        return combine(a(mask, outside), a(mask), -1)

    @lru_cache(maxsize=None)
    def difference_b(mask):
        return combine(b(mask), b(mask, outside), -1)

    p_squared = product_series(difference_b, difference_b)
    correction = product_series(product_series(b, difference_a), p_squared)

    @lru_cache(maxsize=None)
    def rows(mask):
        if mask & (anchor | outside):
            raise ValueError("corrected rows are on the unanchored coordinates")
        return combine(a(mask), correction(mask), -1)
    return rows


def separating_tests(candidates, coordinates):
    """Downward-closed, field-independent interpolation basis on binary points."""
    tests = set()
    pending = [(set(candidates), coordinates, 0)]
    while pending:
        points, remaining, prefix = pending.pop()
        if not points:
            continue
        if len(points) == 1:
            tests.add(prefix)
            continue
        first = next(iter(points))
        varying = 0
        for point in points:
            varying |= point ^ first
        varying &= remaining
        if not varying:
            raise ValueError("distinct candidates coincide on these coordinates")
        bit = varying & -varying
        low = {x for x in points if not x & bit}
        high = {x ^ bit for x in points if x & bit}
        pending.append((low | high, remaining ^ bit, prefix))
        pending.append((low & high, remaining ^ bit, prefix | bit))
    return tests


def linear_dependencies(rows):
    """Return all row relations needed for membership in the column space."""
    pivots = {}
    dependencies = []
    for i, row in enumerate(rows):
        current = row.copy()
        trace = {i: 1}
        while current:
            pivot = min(current)
            lead = current[pivot]
            if pivot not in pivots:
                if lead == 2:
                    current = {c: 3 - z for c, z in current.items()}
                    trace = {c: 3 - z for c, z in trace.items()}
                pivots[pivot] = current, trace
                break
            basis, identity = pivots[pivot]
            current = combine(current, basis, -lead)
            trace = combine(trace, identity, -lead)
        if not current:
            dependencies.append(trace)
    return dependencies


def list_traces(coordinates, row, log_tests=None):
    """List support traces compatible with the public polynomial-feature rows."""
    coords = tuple(bits(coordinates))
    def visit(items):
        if not items:
            return [0]
        if len(items) == 1:
            return [0, items[0]]
        half = len(items) // 2
        left, right = visit(items[:half]), visit(items[half:])
        candidates = {a | b for a in left for b in right}
        tests = sorted(separating_tests(candidates, sum(items)))
        if log_tests is not None:
            log_tests.update(tests)
        constraints = linear_dependencies([row(test) for test in tests])
        return [candidate for candidate in sorted(candidates)
                if all(sum(weight for i, weight in dependency.items()
                           if tests[i] & candidate == tests[i]) % 3 == 0
                       for dependency in constraints)]
    return visit(coords)


def recover(evaluate, coordinates, edges):
    """Return the smallest verified cover found, or None on arbitrary input.

    Assumes every essential singleton is positive and at most one live wire
    has a second use for the size guarantee.  No assumption is needed to
    check that the returned vertex set actually covers all the input edges.
    """
    edges = tuple(edges)
    m = moments(evaluate)
    log_tests = set()
    best = None

    def consider(candidates, pinned=0):
        nonlocal best
        for s in candidates:
            candidate = s | pinned
            if (best is None or candidate.bit_count() < best.bit_count()) and all(
                    candidate & edge for edge in edges):
                best = candidate

    consider(list_traces(coordinates, m, log_tests))
    attempts = set()
    for test in log_tests:
        for pivot in bits(test):
            for witness in subsets(test ^ pivot):
                if witness:
                    attempts.add((pivot, witness))
    for pivot, witness in sorted(attempts):
        pinned = pivot | witness
        if best is not None and pinned.bit_count() >= best.bit_count():
            continue
        corrected = corrected_moments(m, pivot, witness)
        consider(list_traces(coordinates ^ pinned, corrected), pinned)
    return best


def recover_with_exceptions(evaluate, coordinates, edges, zero_bound):
    """One-extra-wire recovery with up to zero_bound essential zero singletons.

    On an edge instance with g <= tau, maximum degree plus one suffices
    for zero_bound. Coordinates outside a guessed exception set are the
    only bits ever set in a probe to the original public evaluator.
    """
    if zero_bound < 0:
        raise ValueError("zero_bound must be nonnegative")
    edges = tuple(edges)
    indices = tuple(bits(coordinates))
    best = None
    for size in range(min(len(indices), zero_bound) + 1):
        if best is not None and size >= best.bit_count():
            break
        for guess in combinations(indices, size):
            pinned = sum(guess)
            remaining = tuple(edge for edge in edges if not edge & pinned)
            residual = recover(evaluate, coordinates ^ pinned, remaining) if remaining else 0
            if residual is not None:
                cover = residual | pinned
                if best is None or cover.bit_count() < best.bit_count():
                    best = cover
    return best


def evaluate_feature(feature, labels):
    """Specialize a symbolic row at a 0/1 decoder encoded as an integer mask."""
    return sum(v for monomial, v in feature.items() if monomial & labels == monomial) % 3
