[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `source_limit/`

- [`source_limit/source_limit.py`](#src-source-limit-source-limit-py)

<a id="src-source-limit-source-limit-py"></a>

<details>
<summary>source_limit/source_limit.py</summary>

<!-- master-source source_limit/source_limit.py e8dc07dee785bac0c1e7de55c0845a1aacaa9d13be18380079bf30da384388d1 -->
~~~~~~~python
"""Construct and test large quadratic varieties that avoid polynomial image sources."""

from itertools import combinations, combinations_with_replacement, product
from math import comb
from functools import reduce
from operator import xor


def remainder(a, divisor):
    while a.bit_length() >= divisor.bit_length():
        a ^= divisor << (a.bit_length() - divisor.bit_length())
    return a


def field_modulus(d):
    # Trial division is polynomial in the payload length when d is logarithmic.
    for candidate in range((1 << d) | 1, 1 << (d + 1), 2):
        if all(remainder(candidate, f) for f in range(2, 1 << (d // 2 + 1))):
            return candidate
    raise AssertionError("Irreducible modulus missing")


def field_multiply(a, b, modulus):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        b >>= 1
    return remainder(value, modulus)


def evaluate_payload(x, d, blocks, point, modulus):
    value = 0
    mask = (1 << d) - 1
    for i in reversed(range(blocks)):
        value = field_multiply(value, point, modulus) ^ ((x >> (d * i)) & mask)
    return value


def greedy_tests(d, k):
    size = 1 << (k + 1)
    uncovered = {
        sum(1 << v for v in items)
        for t in range(1, min(1 << d, size) + 1)
        for items in combinations(range(1 << d), t)
    }
    # An affine form is encoded by d linear bits and the constant at bit d.
    tables = {
        a: sum((((a >> d) ^ (a & x).bit_count()) & 1) << x for x in range(1 << d))
        for a in range(1 << (d + 1))
    }
    candidates = {}
    for forms in combinations_with_replacement(tables, k + 1):
        mask = (1 << (1 << d)) - 1
        for f in forms:
            mask &= tables[f]
        if mask:
            candidates.setdefault(mask, forms)
    output = []
    while uncovered:
        best = max(candidates, key=lambda tab: sum((tab & s).bit_count() & 1 for s in uncovered))
        missed = {s for s in uncovered if (s & best).bit_count() % 2 == 0}
        assert size * (len(uncovered) - len(missed)) >= len(uncovered)
        output.append(candidates.pop(best))
        uncovered = missed
    return output


def inner_tests(d, k):
    size = 1 << (k + 1)
    count = sum(comb(d, i) for i in range(min(d, k + 1) + 1))
    if count <= size * (size + 2) * d:
        # The product isolating a point is a sum of these coordinate monomials.
        return [
            tuple(1 << bit for bit in indices)
            for t in range(min(d, k + 1) + 1)
            for indices in combinations(range(d), t)
        ]
    return greedy_tests(d, k)


def construct(payload_bits, k=2):
    """Return a list of pairwise-product instructions for the uniquely lifted bits.

    A linear form is (variable-bit mask, constant bit). Multiplication of two
    such forms is one rank-at-most-two equation for its new variable.
    """
    size = 1 << (k + 1)
    d = 1
    while (1 << d) < comb(size, 2) * ((payload_bits - 1) // d) + 1:
        d += 1
    blocks = (payload_bits + d - 1) // d
    points = comb(size, 2) * (blocks - 1) + 1
    modulus = field_modulus(d)
    tests = inner_tests(d, k)
    instructions = []
    one = (0, 1)
    for point in range(points):
        columns = [evaluate_payload(1 << i, d, blocks, point, modulus)
                   for i in range(payload_bits)]
        def pullback(form):
            mask = sum(((form & c).bit_count() % 2) << i for i, c in enumerate(columns))
            return (mask, form >> d)

        for factors in tests:
            if len(factors) < 2:
                value = pullback(factors[0]) if factors else one
                instructions.append((value, one))
                continue
            first = pullback(factors[0])
            for form in factors[1:]:
                instructions.append((first, pullback(form)))
                first = (1 << (payload_bits + len(instructions) - 1), 0)
    return instructions, d, points


def bit(form, word):
    mask, constant = form
    return (mask & word).bit_count() % 2 ^ constant


def lift(x, payload_bits, instructions):
    word = x
    for i, (a, b) in enumerate(instructions, payload_bits):
        assert a[0] < 1 << i and b[0] < 1 << i
        word |= (bit(a, word) & bit(b, word)) << i
    return word


def check_small_sums(points, bound):
    # Equal sums on two distinct subsets of size <= bound/2 yield a forbidden
    # nonempty symmetric difference. Every forbidden subset has such a split.
    seen = set()
    for i in range(bound // 2 + 1):
        for chosen in combinations(points, i):
            value = reduce(xor, chosen, 0)
            assert value not in seen
            seen.add(value)
    return len(seen)


def main():
    print("quadratic equations from affine factors, with payload bits as a prefix")
    for m in (3, 4, 5, 6):
        instructions, d, outer = construct(m)
        points = [lift(x, m, instructions) for x in range(1 << m)]
        count = check_small_sums(points, 8)
        print(f"m={m}, n={m+len(instructions)}, outer field bits={d}, "
              f"evaluations={outer}, distinct subset sums through weight 4={count:,}")
        if m == 3:
            maximum = 0
            admissible = 0
            for sample in combinations_with_replacement(points, 8):
                if reduce(xor, sample, 0) == 0:
                    assert all(sample.count(y) % 2 == 0 for y in set(sample))
                    maximum = max(maximum, len(set(sample)))
                    admissible += 1
            assert maximum == 4
            print(f"All {comb(15,8):,} output multisets checked, {admissible} "
                  f"with degree-two cube parity, largest support {maximum}.")
    # Exercise the general greedy route separately, including its per-round guarantee.
    tests = greedy_tests(3, 2)
    found = set()
    for forms in tests:
        table = 0
        for x in range(8):
            if all(((a >> 3) ^ (a & x).bit_count()) & 1 for a in forms):
                table |= 1 << x
        found.update(s for s in range(1, 256) if (s & table).bit_count() % 2)
    assert len(found) == 255
    # Verify that a 3-cube through an arbitrary origin has pairwise independent
    # distinct indexed vertices, allowing repeated seed values.
    for a, b in combinations(range(8), 2):
        counts = [0] * 4
        for x, v1, v2, v3 in product(range(2), repeat=4):
            h = v1 | (v2 << 1) | (v3 << 2)
            i, j = x ^ ((a & h).bit_count() % 2), x ^ ((b & h).bit_count() % 2)
            counts[2*i+j] += 1
        assert counts == [4,4,4,4]
    for b in range(1, 8):
        u = next(v for v in range(1, 8) if v != b)
        w = next(v for v in range(1, 8) if v not in (b, u, b ^ u))
        signatures = set()
        for x, v1, v2, v3 in product(range(2), repeat=4):
            h = v1 | (v2 << 1) | (v3 << 2)
            signatures.add(tuple(x ^ ((a & h).bit_count() % 2) for a in (0, b, u, w)))
        assert len(signatures) == 16
    print(f"Greedy inner family detects all 255 subsets with {len(tests)} tests; "
          "28 pair marginals and seven collision-partner affine bases are independent.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>
