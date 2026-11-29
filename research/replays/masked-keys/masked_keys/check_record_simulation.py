"""Check adaptive cross-header simulation with a hidden sparse key subset."""
from itertools import combinations
from random import Random


def reduced(basis, x):
    for p in sorted(basis, reverse=True):
        if x & (1 << p):
            x ^= basis[p]
    return x


def small_dictionary(headers):
    # Independent search over the possible selected endpoints, retaining original supports.
    def search(basis, raw_basis, limit):
        missing = next((h for h in headers if all(reduced(basis, f) for f, _ in h)), None)
        if missing is None:
            return raw_basis
        if len(basis) == limit:
            return None
        for f, _ in missing:
            x = reduced(basis, f)
            new = basis.copy()
            new[x.bit_length() - 1] = x
            result = search(new, raw_basis + [f], limit)
            if result is not None:
                return result
        return None

    for limit in range(len(headers) + 1):
        result = search({}, [], limit)
        if result is not None:
            return result
    raise AssertionError('one endpoint per query is sufficient')


def simulation(row, seed, oracle, size):
    state = (row * 3 + seed) % size
    transcript = []
    for j in range(5):
        reply = oracle(state)
        transcript.append((state, reply))
        state = (state * 7 + (row >> j) + 3 * reply + seed) % size
    return transcript


rng = Random(7419)
width, weight = 9, 2
pool = [sum(1 << j for j in support) for k in range(weight + 1)
        for support in combinations(range(width), k)]
rows = calls = alternate = totals = 0
for trial in range(180):
    key = rng.getrandbits(width)
    headers = []
    for _ in range(14):
        label = rng.randrange(2)
        endpoint = [(f, label ^ ((f & key).bit_count() & 1)) for f in rng.sample(pool, 3)]
        accepted = bool(rng.randrange(3))
        headers.append((endpoint, accepted))

    def original(index):
        endpoint, valid = headers[index]
        f, c = endpoint[0]
        return c ^ ((f & key).bit_count() & 1) if valid else 0

    traces = [simulation(i, trial, original, len(headers)) for i in range(18)]
    used = sorted({index for trace in traces for index, _ in trace if headers[index][1]})
    pivots = small_dictionary([headers[i][0] for i in used])
    support = 0
    for f in pivots:
        support |= f
    assert support.bit_count() <= weight * len(pivots)
    values = support & key

    def restricted(index):
        endpoint, valid = headers[index]
        if not valid:
            return 0
        f, c = next((f,c) for f,c in endpoint if not (f & ~support))
        return c ^ ((f & values).bit_count() & 1)

    for i, expected in enumerate(traces):
        assert simulation(i, trial, restricted, len(headers)) == expected
        rows += 1
        calls += len(expected)
        alternate += sum(headers[j][1] and bool(headers[j][0][0][0] & ~support) for j, _ in expected)
    totals += int(support.bit_count() < width)
assert alternate > 0 and totals > 0
print(f'{rows:,} adaptive rows, {calls:,} calls, {alternate:,} accepted calls recovered through a different endpoint')
print(f'{totals} systems used a proper subset of the hidden raw-key coordinates')
