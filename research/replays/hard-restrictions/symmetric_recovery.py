"""Forward-only deterministic recovery for unknown symmetric-on-support decoders."""

from collections import defaultdict
from itertools import combinations
from math import comb, isqrt


def prime_above(bound):
    for p in range(bound + 1, 2 * bound + 2):
        if all(p % v for v in range(2, isqrt(p) + 1)):
            return p
    raise AssertionError("No prime found in the Bertrand interval")


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def submasks(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def independent(candidates, width, p):
    """Keep actual (monomial index, binary evaluations) with independent rows."""
    echelon = {}
    kept = []
    for monomial, packed in candidates:
        if not packed:
            continue
        row = [(packed >> j) & 1 for j in range(width)]
        for pivot in sorted(echelon):
            if row[pivot]:
                factor = row[pivot]
                base = echelon[pivot]
                row = [(x - factor * y) % p for x, y in zip(row, base)]
        pivot = next((j for j, x in enumerate(row) if x), None)
        if pivot is not None:
            inv = pow(row[pivot], -1, p)
            echelon[pivot] = [(x * inv) % p for x in row]
            kept.append((monomial, packed))
    return kept


def homogeneous_basis(supports, prefix_len, degree, p):
    width = len(supports)
    levels = [[(0, (1 << width) - 1)]] + [[] for _ in range(degree)]
    for vertex in range(prefix_len):
        bit = 1 << vertex
        column = sum((int(bool(mask & bit)) << j) for j, mask in enumerate(supports))
        for d in range(min(degree, vertex + 1), 0, -1):
            grown = [(mask | bit, values & column) for mask, values in levels[d - 1]]
            levels[d] = independent(levels[d] + grown, width, p)
    return [mask for mask, _ in levels[degree]]


def finite_difference(pattern, d):
    return sum((-1) ** (d - j) * comb(d, j) * pattern[j] for j in range(d + 1))


def support_candidates(n, range_bound, evaluate, stats=None):
    """List all normalized compatible symmetric supports, allowing extra entries."""
    if n == 0:
        return {0}
    if range_bound < 1:
        raise ValueError("Address range must be positive")
    if stats is None:
        stats = defaultdict(int)
    D = range_bound.bit_length()  # ceil(log2(M+1))
    K = min(n, 2 * D)
    p = prime_above(max(2, n, 1 << K))
    known_addresses = {}

    def address(mask):
        if mask not in known_addresses:
            known_addresses[mask] = evaluate(mask)
        return known_addresses[mask]

    def prune(group, prefix_len, h, pattern, d):
        limit = range_bound ** 2 if h <= K else range_bound
        while len(group) > limit:
            basis = homogeneous_basis(group, prefix_len, d, p)
            assert len(basis) > range_bound
            profiles = {}
            eliminated = set()
            for big_mask in basis[:range_bound + 1]:
                for physical in submasks(big_mask):
                    code = address(physical)
                    prediction = sum(pattern[(physical & support).bit_count()] << j
                                     for j, support in enumerate(group))
                    if code in profiles and profiles[code] != prediction:
                        differences = profiles[code] ^ prediction
                        eliminated = {group[j] for j in members(differences)}
                        break
                    profiles[code] = prediction
                if eliminated:
                    break
            assert eliminated, "Independent finite differences force a real collision"
            stats["collisions"] += 1
            stats["removed"] += len(eliminated)
            stats["small_h" if h <= K else "large_h"] += 1
            group = [candidate for candidate in group if candidate not in eliminated]
        return group

    final = set()
    for tail in range(1 << (K - 1)):
        pattern = [0, 1] + [(tail >> (j - 2)) & 1 for j in range(2, K + 1)]
        degrees = [0]
        for s in range(1, K + 1):
            d = s if finite_difference(pattern, s) else degrees[-1]
            assert 2 * d >= s + 1 and finite_difference(pattern, d) % p != 0
            degrees.append(d)
        groups = {0: [0]}
        for vertex in range(n):
            extended = defaultdict(list)
            for h, group in groups.items():
                extended[h].extend(group)
                extended[h + 1].extend(mask | 1 << vertex for mask in group)
            groups = {}
            for h, group in extended.items():
                stats["largest_pool"] = max(stats["largest_pool"], len(group))
                groups[h] = prune(group, vertex + 1, h, pattern, degrees[min(h, K)])
        for group in groups.values():
            final.update(group)
    stats["queries"] += len(known_addresses)
    stats["max_query_weight"] = max((x.bit_count() for x in known_addresses), default=0)
    assert stats["max_query_weight"] <= K
    return final


def recover_cover(n, edge_masks, range_bound, evaluate, stats=None):
    if not edge_masks:
        return 0
    fallback = 0
    for edge in edge_masks:
        fallback |= edge
    options = support_candidates(n, range_bound, evaluate, stats)
    return min((mask for mask in options | {fallback} if all(mask & edge for edge in edge_masks)),
               key=lambda mask: (mask.bit_count(), mask))


def check():
    # Compare the degree-by-degree dynamic program with direct enumeration.
    basis_checks = 0
    for n in range(1, 8):
        for h in range(1, n + 1):
            family = [mask for mask in range(1 << n) if mask.bit_count() == h]
            for d in range(1, h + 1):
                if len(family) < 2:
                    continue
                subfamily = [mask for j, mask in enumerate(family) if j % 3 != 1]
                p = prime_above(max(1 << n, n))
                actual = homogeneous_basis(subfamily, n, d, p)
                rows = []
                for c in combinations(range(n), d):
                    small = sum(1 << v for v in c)
                    row = sum((int(mask & small == small) << j) for j, mask in enumerate(subfamily))
                    rows.append((small, row))
                direct = independent(rows, len(subfamily), p)
                assert len(actual) == len(direct)
                basis_checks += 1
    print(f"Homogeneous monomial rank: {basis_checks} dynamic/direct comparisons.")

    runs = total_lookups = 0
    for n in range(1, 5):
        for S in range(1, 1 << n):
            h = S.bit_count()
            for suffix in range(1 << (h - 1)):
                f = [0, 1] + [(suffix >> (j - 2)) & 1 for j in range(2, h + 1)]
                for mode in (0, 1):
                    M = 2 + mode

                    def evaluate(x):
                        v = f[(x & S).bit_count()]
                        if not mode:
                            return (1, 0)[v]
                        if v:
                            return 1
                        return 2 if (x * 91 + x.bit_count()) % 5 <= 1 else 0

                    stats = defaultdict(int)
                    candidates = support_candidates(n, M, evaluate, stats)
                    assert S in candidates
                    edges = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)
                             if f[(((1 << i) | (1 << j)) & S).bit_count()]]
                    cover = min((m for m in candidates if all(m & e for e in edges)),
                                key=int.bit_count)
                    assert cover.bit_count() <= h
                    runs += 1
                    total_lookups += stats["queries"]
    print(f"Complete positive singleton patterns and supports at 1–4 vertices: "
          f"{runs} function/refinement runs, {total_lookups} distinct forward calls counted by run.")

    n = 12
    S = sum(1 << i for i in (0, 3, 5, 8, 10))
    complement = ((1 << n) - 1) ^ S
    edges = [(1 << i) | (1 << j) for i in members(S) for j in members(complement)]
    for name, f in (("irregular", [0, 1, 1, 0, 1, 0]), ("parity", [0, 1, 0, 1, 0, 1])):
        def evaluate(x):
            if f[(x & S).bit_count()]:
                return 2107
            return (470, 1289)[(7 * x + 3 * x.bit_count()) % 5 <= 1]

        stats = defaultdict(int)
        cover = recover_cover(n, edges, 3, evaluate, stats)
        assert cover == S and stats["small_h"] and stats["large_h"]
        print(f"{name} on {n} vertices: returned unique minimum cover of {S.bit_count()}; "
              f"{stats['small_h']} small-size and {stats['large_h']} large-size collisions; "
              f"{stats['removed']} inconsistent prefixes removed; {stats['queries']} "
              f"distinct forward calls of weight at most {stats['max_query_weight']}.")

    centers = (1, 4, 6, 9, 11)
    leaves = (0, 3, 7, 10, 13)
    links = (2, 5, 8, 12)
    S = sum(1 << i for i in centers)
    edges = [(1 << i) | (1 << j) for i, j in zip(centers, leaves)]
    for index, connector in enumerate(links):
        edges.extend((1 << connector) | (1 << endpoint)
                     for endpoint in centers[index:index + 2])
    f = (0, 1, 1, 0, 1, 0)
    evaluate = lambda x: 199 if f[(x & S).bit_count()] else (401, 19)[x.bit_count() % 3 == 1]
    stats = defaultdict(int)
    cover = recover_cover(14, edges, 3, evaluate, stats)
    assert cover == S and max(sum(e >> i & 1 for e in edges) for i in range(14)) == 3
    print(f"Connected degree-three tree: returned unique five-vertex cover, "
          f"{stats['collisions']} collisions, {stats['queries']} distinct forward calls.")

    six = sum(1 << v for v in (0, 2, 3, 4, 7, 8))
    edges = [(1 << u) | (1 << v) for u in members(six) for v in members(((1 << 14) - 1) ^ six)]
    exceptional = six ^ 1

    def high_weight_asymmetric(x):
        selected = x & six
        if selected == exceptional:
            return 0
        return (0, 1, 1, 0, 1, 1, 0)[selected.bit_count()]

    assert high_weight_asymmetric(exceptional) != high_weight_asymmetric(six ^ (1 << 2))
    evaluate = lambda x: 912 if high_weight_asymmetric(x) else (3, 77)[(x ^ (x >> 3)) & 1]
    stats = defaultdict(int)
    cover = recover_cover(14, edges, 3, evaluate, stats)
    assert cover == six
    print(f"Globally asymmetric six-input support: unique minimum cover returned after "
          f"{stats['queries']} distinct calls of weight at most {stats['max_query_weight']}.")

    f = lambda x: int((x & 7).bit_count() >= 2)
    edges = [3, 5, 6]
    cover = recover_cover(7, edges, 2, f)
    assert all(cover & e for e in edges) and cover.bit_count() <= 3
    print("Zero-singleton fallback: verified cover of size at most three.")


if __name__ == "__main__":
    check()
