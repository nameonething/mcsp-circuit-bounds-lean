"""Compute optimal completion lists after public binary parity observations.

Bit r*v+i of a key is vertex i at position r. A completion is a tuple of
four-bit square truth tables in position-major, edge-minor order. Bit c of a
square is the answer on its two ciphertext bits, with the first endpoint low.
"""
from collections import deque
from itertools import combinations


def residual(basis, word):
    for i in sorted(basis, reverse=True):
        if word & (1 << i):
            word ^= basis[i]
    return word


def add_row(basis, row):
    row = residual(basis, row)
    if not row:
        return False
    basis[row.bit_length() - 1] = row
    return True


def row_span(rows):
    basis = {}
    for row in rows:
        add_row(basis, row)
    return basis


def solved_word(rows, answers):
    if len(rows) != len(answers):
        raise ValueError('each parity row needs an answer')
    basis = {}
    for row, answer in zip(rows, answers):
        if answer not in (0, 1):
            raise ValueError('answers must be bits')
        while row and row.bit_length() - 1 in basis:
            a, b = basis[row.bit_length() - 1]
            row ^= a
            answer ^= b
        if row:
            basis[row.bit_length() - 1] = (row, answer)
        elif answer:
            raise ValueError('empty observation fiber')
    word = 0
    for index, (row, answer) in sorted(basis.items()):
        if ((row & word).bit_count() & 1) != answer:
            word |= 1 << index
    return word


def layered_edges(vertices, edges, positions):
    if vertices < 1 or positions < 1:
        raise ValueError('positive vertex and position counts required')
    edges = tuple(edges)
    if any(not (0 <= a < vertices and 0 <= b < vertices and a != b) for a, b in edges):
        raise ValueError('invalid edge endpoints')
    return [(vertices * r + a, vertices * r + b)
            for r in range(positions) for a, b in edges]


def optimal_extension(rows, pairs):
    """Find the fewest independent coordinate forms required to cover all edges."""
    original = row_span(rows)

    def search(basis, budget, chosen):
        missing = next(((u, v) for u, v in pairs if residual(basis, 1 << u)
                        and residual(basis, 1 << v)), None)
        if missing is None:
            return basis, chosen
        if budget:
            for vertex in missing:
                larger = basis.copy()
                add_row(larger, 1 << vertex)
                result = search(larger, budget - 1, chosen + [vertex])
                if result is not None:
                    return result
        return None

    for limit in range(len(pairs) + 1):
        result = search(original, limit, [])
        if result is not None:
            return result
    raise AssertionError('choosing one unit per edge suffices')


def optimal_completions(vertices, edges, positions, rows, answers):
    """Yield a shortest list covering an entire nonempty affine fiber."""
    rows, answers = tuple(rows), tuple(answers)
    if any(a < 0 or a.bit_length() > vertices * positions for a in rows):
        raise ValueError('parity mask is outside the key')
    solved_word(rows, answers)
    pairs = layered_edges(vertices, edges, positions)
    basis, chosen = optimal_extension(rows, pairs)
    selected = [(a, 0) if not residual(basis, 1 << a) else (b, 1) for a, b in pairs]
    all_rows = rows + tuple(1 << i for i in chosen)
    for value in range(1 << len(chosen)):
        extra = tuple((value >> j) & 1 for j in range(len(chosen)))
        key = solved_word(all_rows, answers + extra)
        yield tuple((10, 12)[side] ^ (15 if key & (1 << index) else 0)
                    for index, side in selected)


def greedy_cover(vertices, edges, positions, rows):
    """Recover a cover using only the public row span, without generating lists."""
    basis = row_span(rows)
    for u, v in layered_edges(vertices, edges, positions):
        if residual(basis, 1 << u) and residual(basis, 1 << v):
            add_row(basis, 1 << u)
            add_row(basis, 1 << v)
    layers = [{i for i in range(vertices) if not residual(basis, 1 << (vertices * r + i))}
              for r in range(positions)]
    return min(layers, key=len)


def boundary_cover(vertices, edges, positions, observe, start_key=0, *, minimum_layer=False):
    """Return a boundary cover, or None when all layers can be exhausted.

    At optimal rate inspect layers in order. With a sensitivity bound, set
    minimum_layer to True to minimize the boundary over all fresh layers.
    """
    edges = tuple(edges)
    layered_edges(vertices, edges, positions)
    observed = observe(start_key)
    pending = deque([(start_key, tuple(range(positions)))])
    while pending:
        key, fresh = pending.popleft()
        if not fresh:
            continue
        options = fresh if minimum_layer else fresh[:1]
        choices = [({i for i in range(vertices)
                     if observe(key ^ (1 << (r * vertices + i))) != observed}, r)
                   for r in options]
        boundary, r = min(choices, key=lambda item: (len(item[0]), item[1]))
        missing = next(((u, v) for u, v in edges if u not in boundary and v not in boundary), None)
        if missing is None:
            return key, r, boundary
        rest = tuple(j for j in fresh if j != r)
        for endpoint in missing:
            pending.append((key ^ (1 << (r * vertices + endpoint)), rest))
    return None


def perpendicular(basis, dimension):
    """Compute a basis for the orthogonal complement of an echelon span."""
    rows = []
    for free in range(dimension):
        if free in basis:
            continue
        vector = 1 << free
        for pivot, equation in sorted(basis.items()):
            if (vector & equation).bit_count() & 1:
                vector |= 1 << pivot
        rows.append(vector)
    return rows


def hidden_affine_cover(vertices, edges, positions, observe, key, surplus):
    """Find a cover using local collisions when observation fibers are affine."""
    if surplus < 0:
        raise ValueError('surplus must be nonnegative')
    d = vertices * positions
    edges = tuple(edges)
    pairs = layered_edges(vertices, edges, positions)
    value = observe(key)
    short_span = {}
    for weight in range(1, min(d, surplus + 1) + 1):
        for support in combinations(range(d), weight):
            word = sum(1 << i for i in support)
            if observe(key ^ word) == value:
                add_row(short_span, word)
    covered, _ = optimal_extension(perpendicular(short_span, d), pairs)
    layers = [{i for i in range(vertices) if not residual(covered, 1 << (r*vertices+i))}
              for r in range(positions)]
    return min(layers, key=len)


def nearby_cover(vertices, edges, positions, observe, key, half_radius=1):
    """Return the best verified layer from one trial of the random-key algorithm.

    A caller supplies a uniformly sampled key for the probabilistic bound.
    For a multi-table fiber an unsuccessful trial can return None.
    """
    if half_radius < 1:
        raise ValueError('the half-radius must be positive')
    edges = tuple(edges)
    layered_edges(vertices, edges, positions)
    d = vertices * positions
    value = observe(key)
    varying = 0
    for w in range(1, min(d, 2 * half_radius) + 1):
        for bits in combinations(range(d), w):
            change = sum(1 << j for j in bits)
            if observe(key ^ change) == value:
                varying |= change
    covers = []
    for r in range(positions):
        candidate = {i for i in range(vertices) if not (varying >> (r*vertices+i)) & 1}
        if all(u in candidate or v in candidate for u, v in edges):
            covers.append(candidate)
    return min(covers,key=len) if covers else None


def balanced_unique_cover(vertices, edges, positions, observe, key=0):
    """Use a radius-two ball when the graph has a unique minimum cover.

    With at least two positions, one table per balanced fiber, and at most
    one spare output bit, this returns the exact cover at every starting key.
    """
    edges = tuple(edges)
    layered_edges(vertices, edges, positions)
    dimension = vertices * positions
    star = [key, *(key ^ (1 << i) for i in range(dimension))]
    values = {x: observe(x) for x in star}
    labels = [values[x] for x in star]
    masks = [sum(1 << i for i, label in enumerate(labels[1:]) if labels.count(label) == 1)]
    for center in star:
        boundary = 0
        for i in range(dimension):
            neighbor = center ^ (1 << i)
            if neighbor not in values:
                values[neighbor] = observe(neighbor)
            if values[neighbor] != values[center]:
                boundary |= 1 << i
        masks.append(boundary)
    best = None
    for mask in masks:
        for layer in range(positions):
            cover = {i for i in range(vertices) if mask >> (layer * vertices + i) & 1}
            if (best is None or len(cover) < len(best)) and all(u in cover or v in cover for u,v in edges):
                best = cover
    return best
