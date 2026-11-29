"""Exhaustive small rotation-system checks of the tree-contour formula code."""

from itertools import combinations, permutations, product


def other(edges, e, u):
    a, b = edges[e]
    assert u == a or u == b
    return b if u == a else a


def rotations(edges, n):
    orders = []
    for u in range(n):
        darts = [e for e, ends in enumerate(edges) if u in ends]
        orders.append([(darts[0],) + tail for tail in permutations(darts[1:])])
    return product(*orders)


def face_count(edges, rotation):
    unseen = {(u, e) for u, order in enumerate(rotation) for e in order}
    faces = 0
    while unseen:
        dart = next(iter(unseen))
        faces += 1
        while dart in unseen:
            unseen.remove(dart)
            u, e = dart
            v = other(edges, e, u)
            around = rotation[v]
            dart = v, around[(around.index(e) + 1) % len(around)]
    return faces


def spanning_trees(edges, n):
    for candidate in combinations(range(len(edges)), n - 1):
        vertices = {0}
        while True:
            size = len(vertices)
            for e in candidate:
                a, b = edges[e]
                if a in vertices or b in vertices:
                    vertices.update((a, b))
            if len(vertices) == size:
                break
        if len(vertices) == n:
            yield set(candidate)


def encode_structure(edges, clause_nodes, rotation, tree):
    preorder, shape, corners, tree_order = [], [], [], []

    def visit(u, parent):
        preorder.append(u)
        shape.append("1")
        around = rotation[u]
        # At the root the contour starts immediately after the last tree
        # halfedge, so its closing visit has no additional corner.
        start = parent if parent is not None else next(e for e in reversed(around) if e in tree)
        pivot = around.index(start)
        between = []
        for e in around[pivot + 1 :] + around[: pivot + 1]:
            if e not in tree:
                between.append(e)
                continue
            corners.append(between)
            between = []
            if e != parent:
                tree_order.append(e)
                visit(other(edges, e, u), e)
        assert not between
        shape.append("0")

    visit(0, None)
    extras = [e for corner in corners for e in corner]
    seen, stack, open_order, matches = set(), [], [], []
    for e in extras:
        if e in seen:
            assert stack.pop() == e  # No alternating endpoints on the disk.
            matches.append("0")
        else:
            seen.add(e)
            stack.append(e)
            open_order.append(e)
            matches.append("1")
    assert not stack and len(corners) == 2 * len(tree)
    types = "".join("0" if vertex in clause_nodes else "1" for vertex in preorder)
    counts = "".join("1" * len(corner) + "0" for corner in corners)
    renumber = {u: i for i, u in enumerate(preorder)}
    return "".join(shape) + types, tree_order, counts + "".join(matches), open_order, renumber


def decode(word, n, e):
    f, beta = n - 1, e - n + 1
    shape, types = word[: 2 * n], word[2 * n : 3 * n]
    tree_signs = iter(word[3 * n : 3 * n + f])
    start = 3 * n + f
    counts, matches = word[start : start + 2 * e], word[start + 2 * e : start + 2 * e + 2 * beta]
    extra_signs = iter(word[start + 2 * e + 2 * beta :])
    children = [[] for _ in range(n)]
    tree_stack, output = [], []
    u = 0
    for bit in shape:
        if bit == "0":
            tree_stack.pop()
        else:
            if tree_stack:
                parent = tree_stack[-1]
                children[parent].append(u)
                output.append((parent, u, int(next(tree_signs))))
            tree_stack.append(u)
            u += 1
    assert not tree_stack and u == n

    def corner_owners(u):
        for v in children[u]:
            yield u
            yield from corner_owners(v)
        if u != 0:
            yield u

    index = 0
    owners = []
    for u in corner_owners(0):
        while counts[index] == "1":
            owners.append(u)
            index += 1
        index += 1
    assert index == len(counts) and len(owners) == len(matches)
    stack = []
    for u, bit in zip(owners, matches):
        if bit == "1":
            stack.append((u, int(next(extra_signs))))
        else:
            v, sign = stack.pop()
            output.append((min(u, v), max(u, v), sign))
    assert not stack and all(types[a] != types[b] for a, b, _ in output)
    return sorted(output), types


def run():
    cube = [(v, v ^ (1 << b)) for v in range(8) for b in range(3) if not v & (1 << b)]
    inputs = [
        ("star", 4, {0}, [(0, 1), (0, 2), (0, 3)]),
        ("parallel", 2, {0}, [(0, 1)] * 3),
        ("K2,3", 5, {0, 1}, [(c, v) for c in range(2) for v in (2, 3, 4)]),
        ("cube", 8, {u for u in range(8) if u.bit_count() % 2 == 0}, cube),
        ("K3,3", 6, {0, 1, 2}, [(c, v) for c in range(3) for v in (3, 4, 5)]),
    ]
    all_rotations = planar_rotations = tree_cases = signed_cases = 0
    for name, n, clauses, edges in inputs:
        e = len(edges)
        trees = list(spanning_trees(edges, n))
        if e < 8:
            signs = range(1 << e)
        else:
            signs = sorted({0, (1 << e) - 1, 0xAAA & ((1 << e) - 1)} | {1 << j for j in range(e)})
        found = 0
        for rotation in rotations(edges, n):
            all_rotations += 1
            if n - e + face_count(edges, rotation) != 2:
                continue
            found += 1
            planar_rotations += 1
            for tree in trees:
                prefix, t_order, middle, a_order, rename = encode_structure(edges, clauses, rotation, tree)
                tree_cases += 1
                for mask in signs:
                    tree_word = "".join(str(mask >> j & 1) for j in t_order)
                    extra_word = "".join(str(mask >> j & 1) for j in a_order)
                    word = prefix + tree_word + middle + extra_word
                    assert len(word) == 3 * n + 3 * len(tree) + 5 * (e - len(tree))
                    decoded, types = decode(word, n, e)
                    expected = []
                    for j, (u, v) in enumerate(edges):
                        a, b = sorted((rename[u], rename[v]))
                        expected.append((a, b, mask >> j & 1))
                    assert decoded == sorted(expected)
                    assert all((types[rename[u]] == "0") == (u in clauses) for u in range(n))
                    signed_cases += 1
        assert (found == 0) == (name == "K3,3")
    print(
        f"Planar contour code: {all_rotations} rotation systems, "
        f"{planar_rotations} spherical embeddings, {tree_cases:,} embedding/tree pairs, "
        f"{signed_cases:,} signed round trips."
    )


if __name__ == "__main__":
    run()
