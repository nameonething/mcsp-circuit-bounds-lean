"""Public forward-query extraction of sparse physical Walsh characters."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import log2


def subset_sums(vectors):
    result = [0]
    for v in vectors:
        result += [x ^ v for x in result]
    return result


def binary_basis(vectors):
    rows = {}
    for x in vectors:
        while x:
            i = x.bit_length() - 1
            if i not in rows:
                rows[i] = x
                break
            x ^= rows[i]
    return rows


def parity(a, b):
    return (a & b).bit_count() & 1


def parity_container(n, address):
    """One-pass collision method, with no supplied range bound."""
    axes, equations = [], []
    for i in range(n):
        axes.append(1 << i)
        values = {x: address(x) for x in subset_sums(axes)}
        while True:
            representatives = {}
            difference = 0
            for x in subset_sums(axes):
                a = values[x]
                if a in representatives:
                    difference = x ^ representatives[a]
                    break
                representatives[a] = x
            if not difference:
                break
            equations.append(difference)
            axes.remove(difference & -difference)
    rref = binary_basis(equations)
    assert len(rref) == len(equations) == n - len(axes)
    dual = []
    for i in range(n):
        if i not in rref:
            v = 1 << i
            for j, row in sorted(rref.items()):
                v |= parity(v, row) << j
            dual.append(v)
    return tuple(subset_sums(dual))


def poly_rem(poly, divisor):
    while poly.bit_length() >= divisor.bit_length():
        poly ^= divisor << (poly.bit_length() - divisor.bit_length())
    return poly


@cache
def field(m):
    q = 1 << m
    modulus = next(v for v in range(q + 1, 2 * q, 2)
                   if all(poly_rem(v, d) for deg in range(1, m // 2 + 1)
                          for d in range(1 << deg, 2 << deg)))

    @cache
    def mul(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return out

    trace = []
    for z in range(q):
        ans, x = 0, z
        for _ in range(m):
            ans ^= x
            x = mul(x, x)
        assert ans in (0, 1)
        trace.append(ans)
    return mul, tuple(trace)


@cache
def shifts_for(n, s):
    m = max(1, ((s - 1) * max(n - 1, 0)).bit_length())
    q = 1 << m
    mul, trace = field(m)
    found = set()
    for a in range(q):
        powers = [1]
        for _ in range(n - 1):
            powers.append(mul(powers[-1], a))
        gen = [sum(trace[mul(1 << j, powers[i])] << i for i in range(n)) for j in range(m)]
        found.update(subset_sums(gen))
        if len(found) == 1 << n:
            break
    return q, tuple(sorted(found))


class ThreeSpace:
    """Gaussian elimination in F3, packed as the +1 and -1 bit sets."""
    def __init__(self):
        self.rows = {}

    def reduce(self, one, two):
        while one or two:
            p = (one | two).bit_length() - 1
            if p not in self.rows:
                break
            a, b = self.rows[p]
            if one & (1 << p):
                a, b = b, a
            left_zero, right_zero = ~(one | two), ~(a | b)
            one, two = ((left_zero & a) | (right_zero & one) | (two & b),
                        (left_zero & b) | (right_zero & two) | (one & a))
        return one, two

    def add(self, one, two):
        one, two = self.reduce(one, two)
        if not one and not two:
            return False
        p = (one | two).bit_length() - 1
        if two & (1 << p):
            one, two = two, one
        self.rows[p] = one, two
        return True


def separating_tests(frequencies, prefix):
    """Actual physical inputs whose character-by-input matrix has full rank."""
    s = len(frequencies)
    full = (1 << s) - 1
    flip = [sum(((u >> i) & 1) << j for j, u in enumerate(frequencies))
            for i in range(prefix)]
    basis = ThreeSpace()
    basis.add(full, 0)
    queue, seen = [(0, 0)], {0}
    for x, negative in queue:
        if len(queue) == s:
            break
        for i, mask in enumerate(flip):
            nxt = x ^ (1 << i)
            if nxt in seen:
                continue
            seen.add(nxt)
            sign = negative ^ mask
            if basis.add(full ^ sign, sign):
                queue.append((nxt, sign))
                if len(queue) == s:
                    break
    assert len(queue) == s
    return tuple(x for x, _ in queue)


def public_dictionary(n, address, shifts):
    """Uses address queries only. The decoder and graph do not enter the search."""
    candidates = [0]
    for i in range(n):
        trial = candidates + [u | (1 << i) for u in candidates]
        tests = separating_tests(trial, i + 1)
        full = (1 << len(tests)) - 1
        basis = ThreeSpace()
        for w in shifts:
            columns = {}
            for j, x in enumerate(tests):
                key = address(x ^ w)
                columns[key] = columns.get(key, 0) | (1 << j)
            for col in columns.values():
                basis.add(col, 0)
            if len(basis.rows) == len(tests):
                break
        candidates = []
        for u in trial:
            negative = sum(parity(u, x) << j for j, x in enumerate(tests))
            if basis.reduce(full ^ negative, negative) == (0, 0):
                candidates.append(u)
        assert len(candidates) <= len(basis.rows)
    return tuple(candidates)


def support_candidates(dictionary, t):
    pool = {0}
    for _ in range(t):
        pool |= {a | b for a in pool for b in dictionary}
    return pool


def choose_cover(pool, edges):
    good = [x for x in pool if all(x & e for e in edges)]
    return min(good, key=int.bit_count) if good else None


def physical_representatives(forms, n):
    """One physical input per value of the known linear forms."""
    col_basis, inputs = {}, []
    for j in range(n):
        value = sum(((u >> j) & 1) << i for i, u in enumerate(forms))
        while value:
            k = value.bit_length() - 1
            if k not in col_basis:
                col_basis[k] = value
                inputs.append(1 << j)
                break
            value ^= col_basis[k]
    return subset_sums(inputs)


def polynomial_value(terms, x):
    return sum(c if not parity(u, x) else -c for u, c in terms) % 3


def sparse_boolean_polynomials(dictionary, s, n):
    possible = [()]
    for size in range(1, min(s, len(dictionary)) + 1):
        for freqs in combinations(sorted(dictionary), size):
            reps = physical_representatives(freqs, n)
            for coefs in product((1, 2), repeat=size):
                terms = tuple(zip(freqs, coefs))
                if all(polynomial_value(terms, x) <= 1 for x in reps):
                    possible.append(terms)
    return possible


def compile_map(n, address, m, s, dictionary):
    possible = sparse_boolean_polynomials(dictionary, s, n)
    original_count, first_rank, pair_count, queries = len(possible), None, 0, 0
    while True:
        current = {}
        selected = []
        for terms in possible:
            larger = binary_basis([*current.values(), *(u for u, _ in terms)])
            if len(larger) > len(current):
                selected.append(terms)
                current = larger
            if (1 << len(current)) > m ** s:
                break
        if first_rank is None:
            first_rank = len(binary_basis(u for terms in possible for u, _ in terms))
        if (1 << len(current)) <= m ** s:
            return tuple(current.values()), (first_rank, pair_count, queries, original_count, len(possible))
        reps = physical_representatives(tuple(current.values()), n)
        assert len(reps) <= (1 << s) * m ** s
        points = {}
        for x in reps:
            signature = tuple(polynomial_value(terms, x) for terms in selected)
            points.setdefault(signature, x)
            if len(points) > m:
                break
        assert len(points) == m + 1
        old = {}
        for x in points.values():
            key = address(x)
            queries += 1
            if key in old:
                y = old[key]
                break
            old[key] = x
        else:
            raise AssertionError("range upper bound was violated")
        left = [terms for terms in possible if polynomial_value(terms, x) == polynomial_value(terms, y)]
        assert len(left) < len(possible)
        possible = left
        pair_count += 1


def spectrum(values):
    """Direct modular Walsh transform, including the invertible normalization."""
    n = (len(values)).bit_length() - 1
    return {u: c for u in range(1 << n)
            if (c := (sum((1 - 2 * parity(u, x)) * f for x, f in enumerate(values))
                      * pow(2, n, 3)) % 3)}


def support(values):
    n = len(values).bit_length() - 1
    return sum(1 << i for i in range(n)
               if any(v != values[x ^ (1 << i)] for x, v in enumerate(values)))


def complete_hidden(table, decoder):
    return tuple((decoder >> a) & 1 for a in table)


def small_containers():
    trials = 0
    for raw in product(range(3), repeat=8):
        c = set(parity_container(3, raw.__getitem__))
        assert len(c) <= len(set(raw))
        for u in range(8):
            target = [parity(u, x) for x in range(8)]
            if all(len({target[x] for x in range(8) if raw[x] == a}) == 1 for a in set(raw)):
                assert u in c
                trials += 1
    print(f"Streaming collision certificate: every ternary three-bit encoder, "
          f"6,561 maps and {trials:,} compatible parity vectors.")


def small_dictionaries():
    fits = entropies = models = 0
    for m in (2, 3):
        universe = product(range(m), repeat=8)
        for idx, raw in enumerate(universe):
            if m == 3 and idx % 13:
                continue
            models += 1
            kind = {s: [] for s in range(1, 9)}
            for dec in range(1 << m):
                vals = complete_hidden(raw, dec)
                if vals[0]:
                    continue
                sp = spectrum(vals)
                kind[max(1, len(sp))].append((vals, sp))
            combined = []
            counts = Counter(raw)
            h = -sum(c / 8 * log2(c / 8) for c in counts.values())
            for s, examples in kind.items():
                if not examples:
                    continue
                q, shifts = shifts_for(3, s)
                dictionary = set(public_dictionary(3, raw.__getitem__, shifts))
                assert len(dictionary) <= len(set(raw)) * len(shifts) <= m * q * q
                for values, sp in examples:
                    assert set(sp) <= dictionary
                    t = len(binary_basis(sp))
                    true_support = support(values)
                    assert (sum(1 << i for i in range(3) if any(u & (1 << i) for u in sp))
                            == true_support)
                    pool = support_candidates(dictionary, t)
                    assert true_support in pool
                    positive = [e for e in (3, 5, 6) if values[e]]
                    for subset in range(1 << len(positive)):
                        edges = [e for j, e in enumerate(positive) if subset & (1 << j)]
                        chosen = choose_cover(pool, edges)
                        assert chosen is not None and chosen.bit_count() <= true_support.bit_count()
                        fits += 1
                    combined.extend(sp)
                assert len(binary_basis(combined)) <= s * h + 1e-10
                entropies += 1
    print(f"Translated-character extractor: {models} public encoders, {fits:,} "
          f"eligible decoder/graph trials, {entropies:,} joint entropy-rank comparisons.")


def named_controls():
    # Six meaningful bits: a 4-to-1 multiplexer. Two extra inputs affect only a public tag.
    n = 8
    values = tuple((x >> (2 + (x & 3))) & 1 for x in range(1 << n))
    table = tuple((v << 1) | parity(x, 0b11000000) for x, v in enumerate(values))
    sp = spectrum(values)
    t, s = len(binary_basis(sp)), len(sp)
    q, shifts = shifts_for(n, s)
    dictionary = public_dictionary(n, table.__getitem__, shifts)
    assert (t, s) == (6, 17) and set(sp) <= set(dictionary)
    pool = support_candidates(dictionary, t)
    edges = tuple((1 << i) | (1 << j) for i, j in combinations(range(n), 2)
                  if values[(1 << i) | (1 << j)])
    answer = choose_cover(pool, edges)
    assert support(values) == 63 and 63 in pool and answer.bit_count() <= 6
    print(f"Tagged 4-to-1 multiplexer on eight coordinates: period codimension {t}, "
          f"{s} modular characters, {len(dictionary)} retained public candidates, "
          f"field size {q}, {len(shifts)} distinct shifts, "
          f"verified cover {answer.bit_count()} for hidden support size 6.")

    # A real nonzero constant coefficient vanishes in F3. The mod-3 span still gives the support.
    vals = tuple(int((x & 7).bit_count() == 1) for x in range(16))
    spec = spectrum(vals)
    assert sum(vals) and 0 not in spec and len(binary_basis(spec)) == 3 and support(vals) == 7
    shifts = shifts_for(4, len(spec))[1]
    assert spec.keys() <= set(public_dictionary(4, vals.__getitem__, shifts))

    # The old collision procedure and full compound cover search on a five-bit model.
    vals = tuple(int(parity(x, 0b10101) and parity(x, 0b00110)) for x in range(32))
    raw = tuple((v << 1) | int((x & 9) == 9) for x, v in enumerate(vals))
    true_support = support(vals)
    pool = set()
    for basis_bits in combinations(range(5), 2):
        shifts = subset_sums(1 << i for i in basis_bits)
        address = lambda x: tuple(raw[x ^ w] for w in shifts)
        cols = parity_container(5, address)
        pool |= support_candidates(cols, 2)
    assert true_support in pool
    edges = tuple((1 << i) | (1 << j) for i, j in combinations(range(5), 2)
                  if vals[(1 << i) | (1 << j)])
    answer = choose_cover(pool, edges)
    assert answer.bit_count() <= true_support.bit_count()
    print("Mod-3 cancellation and the legacy compound-address cover control passed.")


def isolation_control():
    n, s = 4, 3
    q = shifts_for(n, s)[0]
    mul, trace = field(q.bit_length() - 1)
    codes = []
    for a in range(q):
        powers = [1]
        for _ in range(n - 1):
            powers.append(mul(powers[-1], a))
        codes.append(subset_sums(powers))
    for family in combinations(range(1 << n), s):
        for u in family:
            assert any(all(values[u] != values[v] for v in family if u != v) for values in codes)
    for u in range(q):
        for v in range(q):
            value = sum((-1) ** (trace[mul(y, u)] ^ trace[mul(y, v)]) for y in range(q))
            assert value == (q if u == v else 0)
    print("All 560 three-frequency sets in four coordinates admit individual isolators "
          "over F8; all 64 trace-character inner products have their exact values.")

    n, t, s = 20, 2, 4
    u, v, tag = 0x55555, 0x33333, 0x0F0F0
    calls = 0

    def payload(x):
        return parity(u, x) & parity(v, x)

    def address(x):
        nonlocal calls
        calls += 1
        return 2 * payload(x) + parity(tag, x)

    q, shifts = shifts_for(n, s)
    dictionary = public_dictionary(n, address, shifts)
    assert {0, u, v, u ^ v} <= set(dictionary) and len(dictionary) <= 8
    pool = support_candidates(dictionary, t)
    edges = tuple((1 << i) | (1 << j) for i, j in combinations(range(n), 2)
                  if payload((1 << i) | (1 << j)))
    ans = choose_cover(pool, edges)
    assert u | v in pool and ans.bit_count() <= (u | v).bit_count()
    print(f"Twenty-bit forward-only control: {len(dictionary)} public candidate frequencies "
          f"out of 1,048,576, {len(shifts)} shifts and {calls:,} evaluator calls. "
          f"The 18-dimensional period space was withheld; "
          f"verified cover {ans.bit_count()} for support {(u | v).bit_count()}.")


def compiler_controls():
    n, s = 3, 2
    shifts = shifts_for(n, s)[1]
    calls = hidden = certificates = 0
    for table in product(range(2), repeat=8):
        dictionary = public_dictionary(n, table.__getitem__, shifts)
        forms, (_, pairs, _, _, _) = compile_map(n, table.__getitem__, len(set(table)), s, dictionary)
        certificates += pairs
        exported = set(subset_sums(forms))
        for decoder in range(4):
            sp = spectrum(complete_hidden(table, decoder))
            if len(sp) <= s:
                assert sp.keys() <= exported
                hidden += 1
        calls += 1
    print(f"Common-linear-map compiler: all {calls} binary three-bit maps, {hidden} "
          f"compatible sparse decoders, {certificates} public collision certificates.")

    # One genuine parity and a nonlinear nuisance with a dense spectrum.
    n, s = 6, 2
    public = tuple((x & 1) | (int((x >> 1).bit_count() >= 3) << 1) for x in range(64))
    dictionary = public_dictionary(n, public.__getitem__, shifts_for(n, s)[1])
    forms, (before, removed, queries, total, retained) = compile_map(n, public.__getitem__, 4, s, dictionary)
    actual = [spectrum(complete_hidden(public, d)) for d in range(16)]
    genuine = [a for a in actual if len(a) <= s]
    output = set(subset_sums(forms))
    assert before > 4 and len(forms) <= 4 and removed > 0 and 1 in output
    assert all(set(a) <= output for a in genuine)
    print(f"Planted four-address compiler: candidate rank {before} to {len(forms)}, "
          f"{total} Boolean polynomials to {retained}; {removed} witness pairs in {queries} "
          f"pruning queries, all {len(genuine)} genuinely compatible sparse decoders retained.")


if __name__ == "__main__":
    small_containers()
    small_dictionaries()
    named_controls()
    isolation_control()
    compiler_controls()
    print("All checks passed.")
