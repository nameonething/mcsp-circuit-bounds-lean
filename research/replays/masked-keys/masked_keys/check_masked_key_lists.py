"""Independent finite checks for the completion-list and inversion theorems."""
from itertools import combinations, product
from random import Random

from masked_key_lists import boundary_cover, greedy_cover, hidden_affine_cover, optimal_completions


def permitted(square):
    return [c for c in range(4) if not (square >> c) & 1 and (square >> (c ^ 3)) & 1]


def keypair(key, u, v):
    return ((key >> u) & 1) + 2 * ((key >> v) & 1)


def fits(table, key, pairs):
    return all(keypair(key, *edge) in permitted(square) for edge, square in zip(pairs, table))


def chromatic_number(keys, pairs):
    adj = {key: {other for other in keys if any(keypair(key ^ other, *edge) == 3 for edge in pairs)}
           for key in keys}
    order = sorted(keys, key=lambda key: -len(adj[key]))

    def color(index, bins, limit):
        if index == len(order):
            return True
        key = order[index]
        for group in bins:
            if group.isdisjoint(adj[key]):
                group.add(key)
                if color(index + 1, bins, limit):
                    return True
                group.remove(key)
        if len(bins) < limit:
            return color(index + 1, bins + [{key}], limit)
        return False

    return next(limit for limit in range(1, len(keys) + 1) if color(0, [], limit))


def row_spaces(d):
    known = {(0,)}
    worklist = [(0,)]
    while worklist:
        old = worklist.pop()
        for row in range(1, 1 << d):
            if row in old:
                continue
            new = tuple(sorted(set(old) | {r ^ row for r in old}))
            if new not in known:
                known.add(new)
                worklist.append(new)
    return sorted(known)


def independent_rows(space):
    picked, present = [], {0}
    for value in space:
        if value not in present:
            picked.append(value)
            present |= {x ^ value for x in present}
    return picked


def test_affine():
    fibers = lists = 0
    for v, edges, L in [(2, [(0, 1)], 2), (3, [(0, 1), (1, 2), (0, 2)], 1)]:
        pairs = [(u + r * v, w + r * v) for r in range(L) for u, w in edges]
        for space in row_spaces(v * L):
            rows = independent_rows(space)
            samples = {}
            for key in range(1 << (v * L)):
                answer = tuple((r & key).bit_count() % 2 for r in rows)
                samples.setdefault(answer, []).append(key)
            for answer, keys in samples.items():
                result = list(optimal_completions(v, edges, L, rows, answer))
                assert len(result) == chromatic_number(keys, pairs)
                blocks = [{x for x in keys if fits(table, x, pairs)} for table in result]
                assert set.union(*blocks) == set(keys)
                assert all(len(b) * len(result) == len(keys) for b in blocks)
                assert all(x.isdisjoint(y) for x, y in combinations(blocks, 2))
                cover = greedy_cover(v, edges, L, rows)
                assert all(u in cover or w in cover for u, w in edges)
                assert len(cover) * L <= len(rows) + 2 * (len(result).bit_length() - 1)
                fibers += 1
                lists += len(result)
    print(f'{fibers} affine fibers matched independently computed chromatic numbers; {lists} completion tables checked')


def test_realization():
    vertices = 5
    possible = list(combinations(range(vertices), 2))
    for graph in range(1 << len(possible)):
        edges = [e for i, e in enumerate(possible) if (graph >> i) & 1]
        words = [[0 if x == a else 3 if x == b else 2 for a, b in edges]
                 + [((x >> j) & 1) for j in range(vertices.bit_length())] for x in range(vertices)]
        assert len({tuple(w) for w in words}) == vertices
        for a, b in possible:
            assert any((x ^ y) == 3 for x, y in zip(words[a], words[b])) == ((a, b) in edges)
    print('All 1,024 labeled five-vertex graphs realized as single-edge mask conflict graphs')


def test_hidden_flats():
    checked = patched = 0
    for v, edges, L, tau in [(2, [(0, 1)], 3, 1), (3, [(0, 1), (0, 2), (1, 2)], 3, 2)]:
        d = v * L
        for omitted in (0,1,2):
            cells = {}
            codes = []
            for key in range(1 << d):
                tag = key & 1
                pinned = []
                for r in range(L):
                    start = r*v + (tag if r else 0)
                    pinned.extend(range(start,start+tau))
                bits = [((key >> j) & 1) for j in pinned]
                # The retained first bit fixes the linear chart. One long parity
                # of unpinned bits slices its subcubes and creates dense sensitivity.
                retained = bits[:len(bits)-omitted]
                extra = sum((key >> j) & 1 for j in range(d) if j not in pinned) % 2
                code = (extra,) + tuple(retained)
                codes.append(code)
                cells.setdefault(code, []).append(key)
            for points in cells.values():
                origin = points[0]
                directions = {origin ^ x for x in points}
                assert all(a ^ b in directions for a in directions for b in directions)
            for start in range(1 << d):
                cover = hidden_affine_cover(v, edges, L, codes.__getitem__, start, 1)
                assert len(cover) == tau and all(u in cover or w in cover for u,w in edges)
                checked += 1
        # Exceptional singleton fibers can simulate arbitrarily chosen query names.
        W = list(range(tau))
        query_keys = [0, 5, 6, 7, 5, 15, 17, 22, 0, 9]
        names = {key: i for i, key in enumerate(dict.fromkeys(query_keys))}
        observations = {}
        for key in range(1 << d):
            normal = sum(((key >> (r*v+i)) & 1) << (r*tau+j)
                         for r in range(L) for j, i in enumerate(W))
            observed = names.get(key, len(names) + normal)
            observations.setdefault(observed, []).append(key)
        for value, points in observations.items():
            assert all(not any(keypair(a ^ b, r*v+u, r*v+w) == 3
                               for r in range(L) for u,w in edges)
                       for a,b in combinations(points, 2))
            if value < len(names):
                assert len(points)==1 and names[points[0]]==value
            patched += 1
        assert len(observations) <= (1 << (L*tau)) + len(names)
    print(f'{checked:,} unlabeled-affine-fiber searches recovered minimum covers; {patched} patched nonlinear fibers verified')


def test_boundary():
    rng = Random(8731)
    cover_tests = 0
    for v, edges, tau, L in [(2, [(0, 1)], 1, 4),
                             (3, [(0, 1), (1, 2), (0, 2)], 2, 3)]:
        # The first pinned bit chooses which minimum cover pins later layers.
        count = 1 << (tau * L)
        for permuted in (False, True):
            perm = list(range(count))
            if permuted:
                rng.shuffle(perm)
            for dropped in range(L):
                def obs(key):
                    bits = []
                    for r in range(L):
                        offset = 1 if r and (key & 1) else 0
                        bits.extend((key >> (r * v + i + offset)) & 1 for i in range(tau))
                    return perm[sum(b << i for i, b in enumerate(bits))] >> dropped

                codes = [obs(x) for x in range(1 << (v * L))]
                B = max(sum(c != codes[x ^ (1 << j)] for j in range(v * L)) for x, c in enumerate(codes))
                for key in range(1 << (v * L)):
                    for minimum in (False, True):
                        end, _, cover = boundary_cover(v, edges, L, codes.__getitem__, key, minimum_layer=minimum)
                        assert codes[end] == codes[key] and len(cover) == tau
                        assert all(u in cover or w in cover for u, w in edges)
                        if minimum:
                            assert len(cover) <= B // (L - dropped)
                        cover_tests += 1
    print(f'{cover_tests:,} nonlinear boundary searches returned verified minimum covers')


def select_observation(key, q, R, header, orientation):
    L = q * (1 + R)
    a = key & ((1 << L) - 1)
    b = key >> L
    t = a & ((1 << q) - 1)
    z = header(t, b)
    direction = orientation(t)
    for j in range(q * R):
        source = b if (direction >> (j // R)) & 1 else a
        pos = j + q
        z |= source & (1 << pos)
    return t, z


def majority(sides, q, R):
    mask = (1 << R) - 1
    return sum(int(2 * ((sides >> (i * R)) & mask).bit_count() > R) << i for i in range(q))


def test_nonlinear():
    q, R = 2, 2
    L = q * (1 + R)
    permutation = [3, 0, 2, 1]
    fibers = {}
    for key in range(1 << (2 * L)):
        t, z = select_observation(key, q, R, lambda t, b: permutation[t], lambda t: t)
        fibers.setdefault(z, []).append((t, key))
    checked = 0
    for z, entries in fibers.items():
        t = permutation.index(z % (1 << q))
        assert len(entries) == 1 << L and all(a == t for a, _ in entries)
        for sides in range(1 << (q * R)):
            passing = 0
            for _, key in entries:
                if all(((key >> (q + j + L * ((sides >> j) & 1))) ^ (z >> (q + j))) & 1 == 0
                       for j in range(q * R)):
                    passing += 1
            wrong = sum(((sides >> j) ^ (t >> (j // R))) & 1 for j in range(q * R))
            assert passing * (1 << wrong) == 1 << L
            if majority(sides, q, R) != t:
                assert passing * (1 << ((R+1)//2)) <= 1 << L
            checked += 1
    unique = 0
    for truth in range(1 << (1 << q)):
        counts = [0] * (1 << L)
        for key in range(1 << (2 * L)):
            t, z = select_observation(key, q, R, lambda t, b: b & 3,
                                      lambda t: t if (truth >> t) & 1 else 0)
            counts[z] += 1
            assert (key >> L) & 3 == (z & 3)
            directions = [0] + [v for v in range(1 << q) if (truth >> v) & 1]
            assert any(all(((key >> (q + j + L * ((direction >> (j // R)) & 1))) ^ (z >> (q+j))) & 1 == 0
                           for j in range(q * R)) for direction in directions)
        assert set(counts) == {1 << L}
        if truth.bit_count() == 1:
            unique += 1
    print(f'{checked:,} orientation/fiber probabilities checked exactly; all 16 Boolean tag predicates and {unique} unique witnesses checked')


if __name__ == '__main__':
    square_types = sorted(len(permitted(s)) for s in range(16))
    assert square_types == [0] * 4 + [1] * 8 + [2] * 4
    test_affine()
    test_realization()
    test_boundary()
    test_hidden_flats()
    test_nonlinear()
