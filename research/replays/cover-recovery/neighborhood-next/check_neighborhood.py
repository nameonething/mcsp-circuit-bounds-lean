"""Closed-neighborhood cover extraction. Uses only the Python standard library."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb
from random import Random


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def partition(size, pairs):
    parent = list(range(size))

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in pairs:
        x, y = root(a), root(b)
        if x != y:
            parent[max(x, y)] = min(x, y)
    return tuple(root(x) for x in range(size))


@cache
def join(left, right):
    return partition(len(left), (*enumerate(left), *enumerate(right)))


@cache
def refines(fine, coarse):
    return all(coarse[x] == coarse[block] for x, block in enumerate(fine))


def truth_partitions(table, size):
    n = len(table).bit_length() - 1
    return tuple(
        partition(size, ((table[x], table[x | (1 << v)])
                         for x in range(len(table)) if not x & (1 << v)))
        for v in range(n)
    )


def paired_partitions(layers, output, size, start=0):
    """Each layer consists of a (zero successor, one successor) state table."""
    before = {start}
    relations = []
    for i, layer in enumerate(layers):
        pairs = {layer[state] for state in before}
        for later in layers[i + 1:]:
            pairs = {(later[a][bit], later[b][bit])
                     for a, b in pairs for bit in (0, 1)}
        relations.append(partition(size, ((output[a], output[b]) for a, b in pairs)))
        before = {nxt for state in before for nxt in layer[state]}
    return tuple(relations)


def branching_table(layers, output):
    values = []
    for x in range(1 << len(layers)):
        state = 0
        for v, layer in enumerate(layers):
            state = layer[state][(x >> v) & 1]
        values.append(output[state])
    return tuple(values)


def truth_program(table):
    n = len(table).bit_length() - 1
    return tuple(tuple((state, state | (1 << i)) for state in range(1 << i))
                 for i in range(n))


def invariant(relation, permutation):
    return all((relation[a] == relation[b]) ==
               (relation[permutation[a]] == relation[permutation[b]])
               for a in range(len(relation)) for b in range(a))


@cache
def orbit_bound(size, permutations_):
    orbits = partition(size, ((x, p[x]) for p in permutations_ for x in range(size)))
    sizes = tuple(sorted(Counter(orbits).values()))
    return len(sizes) - 1 + sum(n.bit_length() - 1 for n in sizes), sizes


@cache
def automorphisms_small(relations):
    size = len(relations[0])
    return tuple(p for p in permutations(range(size))
                 if all(invariant(relation, p) for relation in relations))


@cache
def exact_height(relations, state):
    children = {join(state, relation) for relation in relations
                if not refines(relation, state)}
    return max((1 + exact_height(relations, x) for x in children), default=0)


@cache
def forced(relations, state):
    return sum(1 << v for v, relation in enumerate(relations) if refines(relation, state))


def ignored_by_toggles(table, decoder):
    n = len(table).bit_length() - 1
    answer = 0
    for v in range(n):
        if all(((decoder >> table[x]) ^ (decoder >> table[x ^ (1 << v)])) & 1 == 0
               for x in range(len(table))):
            answer |= 1 << v
    return answer


@cache
def graph_data(n, edges):
    closed = [1 << v for v in range(n)]
    for u, v in edges:
        closed[u] |= 1 << v
        closed[v] |= 1 << u
    independent = frozenset(x for x in range(1 << n) if
                            all(not (x & (1 << u) and x & (1 << v)) for u, v in edges))
    alpha = max(x.bit_count() for x in independent)
    return tuple(closed), independent, alpha


def neighborhood(mask, closed):
    result = 0
    for v in members(mask):
        result |= closed[v]
    return result


def search(closed, initial, membership, advance, rank, allowance):
    """The public search gets a graph, the closure operations and two depth bounds."""
    all_v = (1 << len(closed)) - 1
    nodes = 0
    deepest = 0
    best = -1

    def visit(state, skipped, depth):
        nonlocal best, nodes, deepest
        nodes += 1
        deepest = max(deepest, depth + skipped.bit_count())
        chosen = membership(state) | skipped
        if any((closed[v] & chosen) != (1 << v) for v in members(chosen)):
            return
        unavailable = neighborhood(chosen, closed)
        free = all_v ^ unavailable
        greedy = chosen
        while free:
            v = (free & -free).bit_length() - 1
            greedy |= 1 << v
            free &= ~closed[v]
        if best < 0 or greedy.bit_count() > best.bit_count():
            best = greedy
        available = all_v ^ unavailable
        if not available:
            return
        v = (available & -available).bit_length() - 1
        if depth < rank:
            for w in members(closed[v] & available):
                child = advance(state, w)
                assert child != state and membership(child) & (1 << w)
                visit(child, skipped, depth + 1)
        if skipped.bit_count() < allowance:
            visit(state, skipped | (1 << v), depth)

    visit(initial, 0, 0)
    choices = max((x.bit_count() for x in closed), default=1)
    bound = (rank + allowance + 1) * choices ** rank * comb(rank + allowance, rank)
    assert nodes <= bound and deepest <= rank + allowance
    return best


@cache
def partition_search(closed, relations, rank, allowance):
    return search(closed, tuple(range(len(relations[0]))),
                  lambda state: forced(relations, state),
                  lambda state, v: join(state, relations[v]), rank, allowance)


@cache
def xor_search(closed, weights, rank, allowance):
    def vertices(subspace):
        return sum(1 << v for v, w in enumerate(weights) if subspace & (1 << w))

    def enlarge(subspace, v):
        return subspace | sum(1 << (x ^ weights[v]) for x in members(subspace))

    return search(closed, 1, vertices, enlarge, rank, allowance)


def subgraphs(edges):
    return (tuple(edges[i] for i in members(mask)) for mask in range(1, 1 << len(edges)))


def verify(table, relations, generators, stats, graph_choices, xor_weights=None):
    n = len(relations)
    size = len(relations[0])
    assert relations == truth_partitions(table, size)
    assert all(invariant(p, g) for p in relations for g in generators)
    rank, orbit_sizes = orbit_bound(size, generators)
    height = exact_height(relations, tuple(range(size)))
    assert height <= rank
    stats["models"] += 1
    stats["max_height"] = max(stats["max_height"], height)
    nontrivial = 0

    for decoder in range(1 << size):
        if decoder & (1 << table[0]):
            continue
        ignored = ignored_by_toggles(table, decoder)
        decoded_partition = partition(size, ((a, b) for a in range(size) for b in range(a)
                                             if ((decoder >> a) ^ (decoder >> b)) & 1 == 0))
        assert forced(relations, decoded_partition) == ignored
        positive = tuple((u, v) for u, v in combinations(range(n), 2)
                         if (decoder >> table[(1 << u) | (1 << v)]) & 1)
        for edges in graph_choices(positive):
            assert set(edges) <= set(positive)
            closed, independent, alpha = graph_data(n, edges)
            assert ignored in independent
            allowance = alpha - ignored.bit_count()
            candidate = partition_search(closed, relations, rank, allowance)
            assert candidate in independent and candidate.bit_count() >= ignored.bit_count()
            if xor_weights is not None:
                group_rank = len(set(table)).bit_length() - 1
                by_group = xor_search(closed, xor_weights, group_rank, allowance)
                assert by_group in independent and by_group.bit_count() >= ignored.bit_count()
            stats["fits"] += 1
            stats["zero_slack"] += (allowance == 0)
            stats["positive_slack"] += (allowance > 0)
            stats["strict_improvements"] += candidate.bit_count() > ignored.bit_count()
            nontrivial += 1
    return orbit_sizes, rank, height, nontrivial


def show(name, stats):
    print(f"{name}: {stats['models']:,} encoders, {stats['fits']:,} fitted decoder/graphs, "
          f"{stats['zero_slack']:,} zero slack, {stats['positive_slack']:,} positive slack, "
          f"{stats['strict_improvements']:,} covers strictly smaller than the hidden support, "
          f"maximum observed join height {stats['max_height']}.")


def all_small_maps():
    for size in (2, 3):
        stats = Counter()
        for table in product(range(size), repeat=8):
            relations = truth_partitions(table, size)
            assert relations == paired_partitions(truth_program(table), table, size)
            verify(table, relations, automorphisms_small(relations), stats, subgraphs)
        show(f"All three-bit maps to {size} addresses", stats)


def all_small_xor():
    stats = Counter()
    for weights in product(range(4), repeat=3):
        layers = tuple(tuple((a, a ^ w) for a in range(4)) for w in weights)
        table = branching_table(layers, range(4))
        relations = paired_partitions(layers, range(4), 4)
        verify(table, relations, automorphisms_small(relations), stats, subgraphs, weights)
    show("All three-column XOR maps into four addresses", stats)


def simple_graphs(positive):
    # Include the entire allowed graph and two deterministic sparse subgraphs.
    if not positive:
        return ()
    sparse = set()
    for order in (positive, positive[::-1]):
        deg = Counter()
        edges = []
        for u, v in order:
            if deg[u] < 2 and deg[v] < 2:
                deg[u] += 1
                deg[v] += 1
                edges.append((u, v))
        sparse.add(tuple(sorted(edges)))
    sparse.add(positive)
    return tuple(sorted(sparse))


def more_xor():
    rng = Random(480975)
    stats = Counter()
    for _ in range(25):
        weights = tuple(rng.randrange(8) for _ in range(6))
        layers = tuple(tuple((x, x ^ w) for x in range(8)) for w in weights)
        table = branching_table(layers, range(8))
        rel = paired_partitions(layers, range(8), 8)
        # Test on the actual reachable group, including deficient column ranks.
        values = sorted(set(table))
        ids = {value: i for i, value in enumerate(values)}
        adjusted = tuple(ids[x] for x in table)
        adjusted_rel = tuple(partition(len(values), ((j, ids[rel[v][x]])
                                      for j, x in enumerate(values))) for v in range(len(weights)))
        translations = tuple(tuple(ids[x ^ g] for x in values) for g in values)
        verify(adjusted, adjusted_rel, translations, stats, simple_graphs, weights)
    show("Seeded six-column XOR encoders", stats)


def quaternion(a, b):
    # 0,1,2,3 stand for +1,+i,+j,+k and adding 4 negates a value.
    table = ((0, 1, 2, 3), (1, 4, 3, 6), (2, 7, 4, 1), (3, 2, 5, 4))
    return table[a & 3][b & 3] ^ (a & 4) ^ (b & 4)


def named_controls():
    # A genuinely noncommutative ordered subword encoder.
    weights = (1, 1, 1, 2) * 2
    layers = tuple(tuple((s, quaternion(s, g)) for s in range(8)) for g in weights)
    table = branching_table(layers, range(8))
    relations = paired_partitions(layers, range(8), 8)
    assert set(table[:16]) == set(range(8)) == {table[a << 4] for a in range(16)}
    assert table[(1 << 0) | (1 << 3)] == 3
    assert table[(1 << 3) | (1 << 4)] == 7
    assert [table[1 << i] for i in (0, 4)] == [1, 1]
    assert all(Counter(relation).most_common()[0][1] == 4 and
               len(set(relation)) == 2 for relation in relations)
    left_action = tuple(tuple(quaternion(g, s) for s in range(8)) for g in (1, 2))
    stats = Counter()
    profile = verify(table, relations, left_action, stats, simple_graphs)
    show("Quaternion ordered products", stats)
    assert profile[:3] == ((8,), 3, 2)
    i_subgroup = {0, 1, 4, 5}
    witness = sum(1 << a for a in range(8) if a not in i_subgroup)
    ignored = ignored_by_toggles(table, witness)
    closed, independent, alpha = graph_data(8, ((0, 3), (4, 7)))
    result = partition_search(closed, relations, 3, 0)
    assert ignored.bit_count() == result.bit_count() == alpha == 6 and result in independent
    print("Q8 has one address orbit, certified height bound 3, actual height 2. "
          "On a two-edge matching a zero-skip search attains the minimum cover of size 2.")

    # Six public addresses, two common orbits, and a nonlinear selector.
    selector = tuple(((x >> 1) & 1) + 2 * ((x >> 2) & 1) if not x & 1
                     else 4 + ((x >> 2) & 1) for x in range(8))
    relations = paired_partitions(truth_program(selector), selector, 6)
    action = ((1, 0, 3, 2, 4, 5), (2, 3, 0, 1, 5, 4))
    stats = Counter()
    profile = verify(selector, relations, action, stats, subgraphs)
    show("Nonlinear two-orbit selector", stats)
    assert profile[:2] == ((2, 4), 4)
    assert set(Counter(relations[1]).values()) == {1, 2}
    print(f"Selector has orbit sizes 2,4, certified height bound 4, actual height {profile[2]}.")

    # The hidden support contains the isolated pivot. The guided branch skips it.
    weights = (2, 1, 2)
    layers = tuple(tuple((a, a ^ w) for a in range(4)) for w in weights)
    table = branching_table(layers, range(4))
    decoder = (1 << 2) | (1 << 3)
    ignored = ignored_by_toggles(table, decoder)
    closed, independent, alpha = graph_data(3, ((1, 2),))
    candidate = xor_search(closed, weights, 2, 1)
    assert ignored == 0b010 and not closed[0] & ignored
    assert ignored | 1 in independent and alpha - ignored.bit_count() == 1
    assert candidate in independent and candidate.bit_count() == 2
    print("Output-only control: k=1, pivot 0 has no ignored neighbor, "
          "the public cover has size 1 and hidden support size 2.")

    # Weight 1 generates all residues, but is an ignored coordinate on a Boolean domain.
    table = (0, 1, 2, 3)
    decoder = 0b01100
    assert ignored_by_toggles(table, decoder) == 1 and (decoder >> table[3]) & 1
    assert {(1 * i) % 5 for i in range(5)} == set(range(5))
    print("Z5 control: the weight-one bit is ignored although its additive subgroup "
          "contains the essential weight-two bit. The edge is positive.")


def submasks(mask):
    x = mask
    while True:
        yield x
        if x == 0:
            return
        x = (x - 1) & mask


def inspect_faces(table, conjugacy):
    """All face sizes, strict append sequences and both analytic length bounds."""
    n = len(conjugacy)
    full = (1 << n) - 1
    face = [set(table[x] for x in submasks(t)) for t in range(full + 1)]
    choices = [0] * (full + 1)
    length = [0] * (full + 1)
    for t in range(full, -1, -1):
        for v in members(full ^ t):
            bit = 1 << v
            translated = {table[x | bit] for x in submasks(t)}
            assert len(face[t]) <= conjugacy[v] * len(translated)
            if face[t].isdisjoint(translated):
                choices[t] |= bit
                length[t] = max(length[t], 1 + length[t | bit])
    image = len(face[full])
    d = image.bit_length() - 1
    c = max(conjugacy)
    assert length[0] <= d * d
    assert (c + 1) ** length[0] <= image * c ** length[0]
    return tuple(choices), length[0], image


@cache
def face_search(closed, flags, rank, allowance):
    """Independent implementation of the companion note's public face search."""
    n = len(closed)
    full = (1 << n) - 1

    @cache
    def visit(training, committed, skips):
        predicted = flags[training]
        cover = predicted | committed
        missed_vertices = full ^ cover
        repaired = cover
        for v in members(missed_vertices):
            if (closed[v] & missed_vertices) != (1 << v):
                repaired |= 1 << v
        best = repaired
        pivot = next((v for v in members(full ^ committed)
                      if not closed[v] & ~predicted), None)
        if pivot is None:
            return best
        candidates = [best]
        if training.bit_count() < rank:
            candidates.extend(visit(training | (1 << v), committed, skips)
                              for v in members(closed[pivot]))
        if skips < allowance:
            candidates.append(visit(training, committed | closed[pivot], skips + 1))
        return min(candidates, key=int.bit_count)

    return visit(0, 0, 0)


def nonabelian_face_tests():
    perms = tuple(permutations(range(3)))
    ids = {p: i for i, p in enumerate(perms)}
    mult = tuple(tuple(ids[tuple(a[b[x]] for x in range(3))] for b in perms) for a in perms)
    inverse = tuple(row.index(0) for row in mult)
    conjugacy = tuple(len({mult[mult[h][g]][inverse[h]] for h in range(6)})
                        for g in range(6))
    words = fits = excess = max_depth = 0
    for word in product(range(6), repeat=4):
        layers = tuple(tuple((s, mult[s][g]) for s in range(6)) for g in word)
        table = branching_table(layers, range(6))
        flags, depth, image = inspect_faces(table, tuple(conjugacy[g] for g in word))
        max_depth = max(max_depth, depth)
        excess += depth > image.bit_length() - 1
        if words % 17 == 0:
            for decoder in range(0, 64, 2):
                ignored = ignored_by_toggles(table, decoder)
                positive = tuple((u, v) for u, v in combinations(range(4), 2)
                                 if decoder & (1 << table[(1 << u) | (1 << v)]))
                for edges in simple_graphs(positive):
                    closed, independent, alpha = graph_data(4, edges)
                    assert ignored in independent
                    allowance = alpha - ignored.bit_count()
                    cover = face_search(closed, flags, depth, allowance)
                    assert (15 ^ cover) in independent
                    assert cover.bit_count() <= 4 - ignored.bit_count()
                    fits += 1
        words += 1
    print(f"Ordered S3 products: all {words:,} four-letter words pass both face-length "
          f"bounds, {excess} exceed the single-log bound, maximum length {max_depth}; "
          f"the independent mixed-face search passes {fits:,} fitted graph/decoder trials.")

    a, g, b = (ids[p] for p in ((1, 0, 2), (2, 1, 0), (0, 2, 1)))
    layers = tuple(tuple((s, mult[s][u]) for s in range(6)) for u in (a, g, b))
    block = branching_table(layers, range(6))
    old = {block[x] for x in (0, 1, 4, 5)}
    new = {block[x] for x in (2, 3, 6, 7)}
    assert len(old) == 4 and len(new) == 2 and not old & new
    ignored_products = tuple(block[x & 7] + 6 * block[(x >> 3) & 7] +
                             36 * block[(x >> 6) & 7] for x in range(512))
    trained = 0
    for v in (0, 2, 1, 3, 5, 4, 6, 8, 7):
        old = {ignored_products[x] for x in submasks(trained)}
        new = {ignored_products[x | (1 << v)] for x in submasks(trained)}
        assert old.isdisjoint(new)
        trained |= 1 << v
    total = tuple(ignored_products[x & 511] + 216 * ((x >> 9).bit_count() & 1)
                  for x in range(1 << 18))
    decoder = ((1 << 216) - 1) << 216
    assert len(set(total)) == 432 and ignored_by_toggles(total, decoder) == 511
    assert all((decoder >> total[(1 << v) | (1 << (v + 9))]) & 1 for v in range(9))
    print("Three S3 blocks and a parity bit: 262,144 direct Boolean rows, 432 addresses, "
          "minimum support of size 9 on a matching; nine genuine ignored appends exceed "
          "floor(log2 432)=8.")


def dihedral_families():
    for m in (3, 5, 9, 17):
        size = 2 * m

        def multiply(left, right):
            i, a = divmod(left, m)
            j, b = divmod(right, m)
            return m * (i ^ j) + (a + (1 - 2 * i) * b) % m

        rotation, reflection = 1, m
        reservoir = (rotation,) * (m - 1) + (reflection,)
        word = reservoir + (reflection, rotation) * m + reservoir
        layers = tuple(tuple((s, multiply(s, g)) for s in range(size)) for g in word)
        relations = paired_partitions(layers, range(size), size)
        left_action = tuple(tuple(multiply(g, s) for s in range(size))
                            for g in (rotation, reflection))
        assert all(invariant(p, g) for p in relations for g in left_action)
        rank, orbit_sizes = orbit_bound(size, left_action)
        assert orbit_sizes == (size,) and exact_height(relations, tuple(range(size))) <= rank
        assert len(set(relations[m - 1])) == 1
        assert set(Counter(relations[-1]).values()) == {2}
        conj = {multiply(multiply(a, reflection), (-a) % m) for a in range(m)}
        assert len(conj) == m
    print("Dihedral programs with 6, 10, 18 and 34 addresses all have one orbit, "
          "including reflection conjugacy classes of sizes 3, 5, 9 and 17.")


if __name__ == "__main__":
    all_small_maps()
    all_small_xor()
    more_xor()
    named_controls()
    nonabelian_face_tests()
    dihedral_families()
    print("All checks passed.")
