"""Check short negative certificates and the two common-graph lower-bound constructions."""

from itertools import product
from math import isqrt
from random import Random


def atoms(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def submasks(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask
    yield 0


def compress(mask, address, cap):
    result = 0
    for bit in atoms(mask):
        result |= bit
        if result.bit_count() <= cap.bit_length() - 1:
            continue
        values = {}
        for part in submasks(result):
            a = address(part)
            if a in values:
                difference = part ^ values[a]
                result ^= difference & -difference
                break
            values[a] = part
        else:
            raise AssertionError('range bound is inconsistent')
    return result


def decoder_test():
    rng = Random(1743)
    cases = certificates = 0
    n = 3
    for m in (2, 3):
        maps = product(range(m), repeat=1 << n)
        for number, labels in enumerate(maps):
            if m == 3 and number % 7:
                continue
            seeds = [compress(x, labels.__getitem__, m) for x in range(1 << n)]
            for pattern in range(1 << m):
                decoded = [(pattern >> a) & 1 for a in labels]
                if decoded[0]:
                    continue
                active = sum(1 << i for i in range(n) if any(f != decoded[x ^ (1 << i)] for x, f in enumerate(decoded)))
                positives = sum(1 << i for i in range(n) if decoded[1 << i])
                if positives != active:
                    continue
                for x, b in enumerate(seeds):
                    key = {labels[v] for v in atoms(b)}
                    assert b & x == b and b.bit_count() <= m.bit_length() - 1
                    assert bool(active & x) == any((pattern >> a) & 1 for a in key)
                    certificates += 1
                cases += 1
    for n in (13, 27):
        for _ in range(25):
            coef = [rng.randrange(16) for j in range(n)]
            def address(mask):
                acc = 0
                for bit in atoms(mask):
                    acc ^= coef[bit.bit_length() - 1]
                return acc
            x = rng.randrange(1 << n)
            b = compress(x, address, 16)
            for y in range(16):
                active = sum(1 << i for i, c in enumerate(coef) if (c & y).bit_count() & 1)
                assert bool(x & active) == bool(b & active)
                certificates += 1
    print(f'{cases} normalized decoder/encoder pairs; {certificates} short support-intersection certificates')


def subspace_test():
    for r in (3, 4, 5, 6):
        d = r // 2
        h = r - d
        image_width = (1 << d) - 1
        all_ignored = []
        for matrix in range(1 << (d * h)):
            table = []
            for x in range(1 << h):
                y = 0
                for bit in atoms(x):
                    j = bit.bit_length() - 1
                    y ^= (matrix >> (d * j)) & image_width
                table.append((x << d) | y)
            w = frozenset(table)
            assert all((x ^ y) in w for x in w for y in w)
            for coset in range(1 << h):
                assert sum(1 for v in w if v >> d == coset) == 1
            assert not any(0 < x <= image_width for x in w)
            # In the cycle, alternate the lower r-bit words and a fixed new high column.
            # Each edge sum has that high bit set, so both edges per column decode positively.
            assert all(((1 << r) ^ v) not in w for v in range(1 << r))
            all_ignored.append(w)
        assert len(set(all_ignored)) == 1 << (d * h)
        # On the subspace inputs the hidden disjunction is zero exactly on its own diagonal.
        assert all((w <= u) == (w == u) for w in all_ignored for u in all_ignored)
        print(f'r={r}: {len(all_ignored)} mutually distinguished ignored sets, minimum on coset cliques, fitting on the cycle')


def cubic_core(d):
    m = 1 << d
    kinds = []
    edges = []
    def vertex(kind, label=0):
        kinds.append((kind, label))
        return len(kinds) - 1
    spine = [vertex('essential' if i % 2 else 'ignored') for i in range(m)]
    edges.extend((spine[i], spine[(i + 1) % m]) for i in range(m))
    zero_endpoints = []
    for g in range(m):
        left, right = vertex('variable', 2 * g), vertex('variable', 2 * g + 1)
        zero_endpoints.append(left)
        hub = vertex('essential')
        edges.extend([(left, right), (left, hub), (right, hub), (hub, spine[g])])
        for end in (left, right):
            a, b = vertex('ignored'), vertex('ignored')
            c, e, port = vertex('essential'), vertex('essential'), vertex('essential')
            edges.extend([(a, c), (a, e), (b, c), (b, e), (c, e), (a, port), (b, port), (port, end)])
    return kinds, edges, zero_endpoints


def lift(kinds, edges):
    labels = kinds.copy()
    lifted = []
    for u, v in edges:
        i = len(labels)
        if kinds[u][0] == kinds[v][0] == 'variable':
            labels.extend([kinds[v], kinds[u]])
        elif kinds[u][0] == 'essential':
            labels.extend([('ignored', 0), ('essential', 0)])
        else:
            assert kinds[v][0] == 'essential'
            labels.extend([('essential', 0), ('ignored', 0)])
        lifted.extend([(u, i), (i, i + 1), (i + 1, v)])
    return labels, lifted


def connected_degrees(n, edges):
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v and v not in adjacency[u]
        adjacency[u].add(v)
        adjacency[v].add(u)
    seen = {0}
    todo = [0]
    while todo:
        for v in adjacency[todo.pop()] - seen:
            seen.add(v)
            todo.append(v)
    assert len(seen) == n
    return [len(neighbors) for neighbors in adjacency]


def square_budget_test(m, core, edges):
    excess = 3 * m // 2
    base_order = 56 * m
    blocks = max(0, (excess * excess - base_order + 23) // 24)
    if not blocks:
        return
    kinds = core.copy()
    graph = edges.copy()
    graph.remove((0, 1))
    previous = 1  # a fixed essential spine vertex, while spine vertex zero is ignored
    for _ in range(blocks):
        start = len(kinds)
        kinds.extend([('ignored', 0)] * 3 + [('essential', 0)] * 3)
        left, right = list(range(start, start + 3)), list(range(start + 3, start + 6))
        graph.extend((u, v) for u in left for v in right if (u, v) != (left[0], right[0]))
        graph.append((previous, left[0]))
        previous = right[0]
    graph.append((previous, 0))
    assert connected_degrees(len(kinds), graph) == [3] * len(kinds)
    labels, lifted = lift(kinds, graph)
    assert isqrt(len(labels)) == excess and excess**2 <= len(labels) < excess**2 + 24
    degrees = connected_degrees(len(labels), lifted)
    assert degrees == [3] * len(kinds) + [2] * (len(labels) - len(kinds))
    for a in range(m):
        flags = [((w & 1) ^ ((w >> 1) & a).bit_count() % 2) if kind == 'variable' else int(kind == 'essential')
                 for kind, w in labels]
        assert sum(flags) == len(labels) // 2 + excess
        for u, v in lifted:
            assert labels[u][0] == 'essential' or labels[v][0] == 'essential' or flags[u] ^ flags[v]
    print(f'  square budget: {blocks} neutral blocks, N={len(labels)}, exact cover N/2+{excess}, all {m} parameters')


def cubic_test():
    for d in range(2, 7):
        m = 1 << d
        core, edges, zero_endpoints = cubic_core(d)
        labels, lifted = lift(core, edges)
        assert {word for kind, word in labels if kind == 'variable'} == set(range(2 * m))
        assert ('essential', 0) in labels
        assert len(core) == 14 * m and len(edges) == 21 * m
        assert connected_degrees(len(core), edges) == [3] * len(core)
        assert len(labels) == 56 * m
        assert connected_degrees(len(labels), lifted) == [3] * len(core) + [2] * (2 * len(edges))
        each_parameter = []
        for a in range(m):
            def active(kind, word):
                if kind == 'variable':
                    return ((word & 1) + ((word >> 1) & a).bit_count()) % 2
                return int(kind == 'essential')
            flags = [active(*label) for label in labels]
            assert flags[:len(core)].count(0) == 11 * m // 2
            assert flags.count(0) == 53 * m // 2
            fixed = sum(k == 'essential' for k, _ in labels)
            variable = sum(flag for (k, _), flag in zip(labels, flags) if k == 'variable')
            assert fixed - 1 + variable - 1 + 1 == 59 * m // 2 - 1
            for u, v in lifted:
                # The actual address combines a fixed-essential OR and an XOR of the physical words.
                fixed_bit = labels[u][0] == 'essential' or labels[v][0] == 'essential'
                address_word = labels[u][1] ^ labels[v][1]
                assert fixed_bit or active('variable', address_word)
                assert flags[u] or flags[v]
            each_parameter.append([flags[u] for u in zero_endpoints])
        for k in range(1, d // 2 + 1):
            signatures = set()
            for matrix in range(1 << (k * (d - k))):
                basis = [(1 << j) | (((matrix >> (j * (d - k))) & ((1 << (d - k)) - 1)) << k)
                         for j in range(k)]
                bits = tuple(any(pattern[g] for g in basis) for pattern in each_parameter)
                assert bits.count(False) == 1 << (d - k)
                assert bits not in signatures
                signatures.add(bits)
            assert len(signatures) == 1 << (k * (d - k))
        # Independently enumerate the profiles of every possible OR using intersection of its zero sets.
        profiles = {(1 << m) - 1}
        for g in range(m):
            for t in (0, 1):
                zero_set = sum(1 << a for a in range(m) if (each_parameter[a][g] ^ t) == 0)
                profiles |= {current & zero_set for current in profiles}
        gaussian = [1]
        for dim in range(1, d + 1):
            previous = gaussian
            gaussian = [1] + [previous[j] + (1 << (dim - j)) * previous[j-1] for j in range(1, dim)] + [1]
        predicted = 1 + sum((1 << (d - k)) * gaussian[k] for k in range(d + 1))
        assert len(profiles) == predicted and 0 in profiles
        print(f'd={d}: {len(labels)}-vertex cubic subdivision, {m} minimum-size read-once witnesses, {len(signatures)} middle-rank linear profiles, exactly {predicted} total OR profiles')
        square_budget_test(m, core, edges)


if __name__ == '__main__':
    decoder_test()
    subspace_test()
    cubic_test()
