"""Finite checks for additive generation of the true addresses of one table."""

from itertools import combinations


def binary_rank(rows):
    basis = {}
    for row in rows:
        while row:
            bit = row.bit_length() - 1
            if bit not in basis:
                basis[bit] = row
                break
            row ^= basis[bit]
    return len(basis)


def relations(points):
    """Use local indices and return each distinct additive triple exactly once."""
    row = sorted(points)
    index = {value: i for i, value in enumerate(row)}
    triples = []
    for j, b in enumerate(row):
        for i in range(j):
            h = index.get(b ^ row[i], -1)
            if h > j:
                triples.append((1 << i) | (1 << j) | (1 << h))
    return triples


def closes(mask, triples, full):
    while True:
        old = mask
        for t in triples:
            missing = t & ~mask
            if missing.bit_count() == 1:
                mask |= missing
        if old == mask or mask == full:
            return mask == full


def minimum_seeds(points):
    n = len(points)
    triples = relations(points)
    lower = n - binary_rank(triples)
    full = (1 << n) - 1
    for count in range(lower, n + 1):
        for seed in combinations(range(n), count):
            if closes(sum(1 << i for i in seed), triples, full):
                return lower, count
    raise AssertionError("All addresses together must generate the support")


def xor_all(words):
    out = 0
    for word in words:
        out ^= word
    return out


def vertex_labels(count):
    """Greedy labels without a nonempty dependency of at most six vertices."""
    labels = []
    for _ in range(count):
        forbidden = {xor_all(s) for r in range(6) for s in combinations(labels, r)}
        candidate = 0
        while candidate in forbidden:
            candidate += 1
        labels.append(candidate)
    return labels


def center_with_isolates(points, dimension):
    """Embed, make the support have odd size, and put its XOR at zero."""
    count = 4 if len(points) % 2 else 5
    tags = [1 << (dimension + j) for j in range(count - 1)]
    extras = tags + [xor_all(tags) ^ xor_all(points)]
    return set(points) | set(extras)


def normalized_minority(points, dimension):
    count = 1 << dimension
    if 2 * len(points) == count:
        raise ValueError("Tied colors")
    minority = points if 2 * len(points) < count else set(range(count)) - points
    if len(minority) % 2 == 0:
        raise ValueError("Even minority size")
    center = xor_all(minority)
    return {a ^ center for a in minority}


def graph_triangles(edges):
    triples = []
    for selected in combinations(range(len(edges)), 3):
        odd = set()
        for i in selected:
            for v in edges[i]:
                odd.symmetric_difference_update([v])
        if not odd:
            triples.append(sum(1 << i for i in selected))
    return triples


def check_graphs():
    labels = vertex_labels(10)
    assert all(xor_all(s) for k in range(1, 7) for s in combinations(labels, k))
    all_edges = list(combinations(range(5), 2))
    for mask in range(1 << len(all_edges)):
        edges = [e for j, e in enumerate(all_edges) if mask & (1 << j)]
        edges.sort(key=lambda pair: labels[pair[0]] ^ labels[pair[1]])
        support = {labels[a] ^ labels[b] for a, b in edges}
        assert len(support) == len(edges) and 0 not in support
        direct = graph_triangles(edges)
        assert set(relations(support)) == set(direct)
        lower, seed = minimum_seeds(support)
        assert lower == len(edges) - binary_rank(direct)
        if len(edges) <= 5:
            augmented = center_with_isolates(support, 5)
            extra = len(augmented) - len(support)
            assert xor_all(augmented) == 0 and len(augmented) % 2
            assert minimum_seeds(augmented) == (lower + extra, seed + extra)
            d = max(augmented).bit_length()
            translated = {x ^ 15 for x in augmented}
            complement = set(range(1 << d)) - translated
            assert normalized_minority(translated, d) == augmented
            assert normalized_minority(complement, d) == augmented
    print("All 1,024 five-vertex graphs preserve every triangle relation.")
    print("The anchored construction preserves excess on graphs with at most five edges.")


def check_rigid_support():
    # All the triples below are recovered independently from these 39 addresses.
    points = [1, 2, 4, 6, 8, 16, 18, 31, 32, 36, 48, 59, 64, 65, 74, 75,
              95, 113, 128, 154, 155, 159, 256, 262, 264, 282, 345, 473,
              475, 512, 520, 587, 1024, 1032, 1178, 1408, 1491, 1995, 2011]
    triples = relations(points)
    assert len(triples) == binary_rank(triples) == 28
    assert min(sum((t >> i) & 1 for t in triples) for i in range(39)) >= 2
    # From 11 seeds a successful run would need all 28 distinct triples.
    # The last added address could occur in only its final triple, a contradiction.
    for exponent in (1, 2, 3):
        counted = {a | xor_all(a << (11 * (j + 1)) for j in range(exponent)
                               if tag & (1 << j))
                   for a in points for tag in range(1 << exponent)}
        lifted = relations(counted)
        assert len(counted) == 39 * (1 << exponent)
        assert len(lifted) == binary_rank(lifted) == 28 * (1 << exponent)
        for t in lifted:
            addresses = [v for i, v in enumerate(sorted(counted)) if t & (1 << i)]
            tags = [tuple((v >> (11 * (j + 1))) & 2047 != 0
                          for j in range(exponent)) for v in addresses]
            assert len(set(tags)) == 1
    print("39-address NO support has 28 independent triples and no final addition.")
    print("Tensor copies at one, two and three tag bits preserve all triple components.")


if __name__ == "__main__":
    check_graphs()
    check_rigid_support()
