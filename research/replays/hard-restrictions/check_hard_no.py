"""Finite checks for the CNF restriction, short stretch, public filters and table orbits.

The permutations in this program are deliberately small and easy to invert.
All checks are deterministic, and the program uses the Python standard library.
"""

from collections import Counter, defaultdict
from itertools import permutations, product


class CircuitCNF:
    def __init__(self, start=0):
        self.last = start
        self.gates = []
        self.clauses = []

    def new(self):
        self.last += 1
        return self.last

    def word(self, size):
        return [self.new() for _ in range(size)]

    def gate(self, a, b, op):
        out = self.new()
        self.gates.append((out, a, b, op))
        for left, right in product(range(2), repeat=2):
            value = (left & right) if op == 'and' else (left ^ right)
            self.clauses.append((-a if left else a, -b if right else b, out if value else -out))
        return out

    def trace(self, values):
        for out, a, b, op in self.gates:
            values[out] = (values[a] & values[b]) if op == 'and' else (values[a] ^ values[b])


def reversible(circuit, word):
    word = list(word)
    if len(word) >= 2:
        for i in range(len(word)):
            word[i] = circuit.gate(word[i], word[(i+1) % len(word)], 'xor')
    if len(word) >= 3:
        temp = circuit.gate(word[0], word[1], 'and')
        word[2] = circuit.gate(word[2], temp, 'xor')
    return word


def inner_product(circuit, x, r):
    terms = [circuit.gate(a, b, 'and') for a, b in zip(x, r)]
    result = terms[0]
    for term in terms[1:]:
        result = circuit.gate(result, term, 'xor')
    return result


def equivalent(a, b):
    return [(-a, b), (a, -b)]


def fill(word, value):
    return {wire: (value >> i) & 1 for i, wire in enumerate(word)}


def read(word, values):
    return sum(values[wire] << i for i, wire in enumerate(word))


def restrict(clauses, fixed):
    residual = []
    for clause in clauses:
        reduced = []
        for literal in clause:
            if abs(literal) not in fixed:
                reduced.append(literal)
            elif fixed[abs(literal)] == (literal > 0):
                break
        else:
            residual.append(tuple(reduced))
    return residual


def sat(clauses):
    """Independent SAT check on literal CNFs, including all auxiliary wires."""
    while clauses:
        shortest = min(clauses, key=len)
        if not shortest:
            return False
        v = abs(shortest[0])
        if len(shortest) != 1:
            return any(sat(restrict(clauses, {v: b})) for b in (0, 1))
        clauses = restrict(clauses, {v: int(shortest[0] > 0)})
    return True


def test_root(n):
    left = CircuitCNF()
    x_left, r_left = left.word(n), left.word(n)
    image_left = reversible(left, x_left)
    bit_left = inner_product(left, x_left, r_left)
    right = CircuitCNF(left.last)
    z_right, y_right, r_right, c_right = right.word(n), right.word(n), right.word(n), right.new()
    right_image = reversible(right, z_right)
    right_bit = inner_product(right, z_right, r_right)
    right_wires = y_right + r_right + [c_right]
    for a, b in zip(right_image + [right_bit], y_right + [c_right]):
        right.clauses.extend(equivalent(a, b))
    bridges = []
    for a, b in zip(right_wires, image_left + r_left + [-bit_left]):
        bridges.extend(equivalent(a, b))
    root = left.clauses + bridges + right.clauses
    assert max(map(len, root)) == 3 and len(root) <= 5 * right.last
    assert not sat(root)

    def public(y, r, c):
        pins = fill(y_right, y) | fill(r_right, r) | {c_right: c}
        return [(v if pins[v] else -v,) for v in right_wires] + right.clauses

    mapping = {}
    for x, r in product(range(1 << n), repeat=2):
        values = fill(x_left, x) | fill(r_left, r)
        left.trace(values)
        y = read(image_left, values)
        c = (x & r).bit_count() % 2
        assert values[bit_left] == c
        assert restrict(root, values) == public(y, r, 1-c)
        assert sat(public(y, r, c)) and not sat(public(y, r, 1-c))
        assert mapping.setdefault(x, y) == y
    assert len(set(mapping.values())) == 1 << n
    return mapping, 1 << (2*n), right.last, len(root)


def test_stretch(mapping):
    n = 2
    state_count = 1 << (2*n)
    length = 5

    def emit(state):
        x, r = divmod(state, 1 << n)
        return (x & r).bit_count() % 2, (mapping[x] << n) | r

    def extend(prefix, state, steps):
        for _ in range(steps):
            bit, state = emit(state)
            prefix = (prefix << 1) | bit
        return prefix, state

    hybrids = []
    for i in range(length+1):
        law = Counter(extend(head, state, length-i) for head in range(1 << i) for state in range(state_count))
        hybrids.append(Counter({item: count << (length-i) for item, count in law.items()}))
    assert set(hybrids[-1].values()) == {1} and len(hybrids[-1]) == (1 << length)*state_count
    for i in range(length):
        delta = Counter()
        for head in range(1 << i):
            for state in range(state_count):
                bit, succ = emit(state)
                delta[extend(2*head+bit, succ, length-i-1)] += 2
                for fair_bit in (0, 1):
                    delta[extend(2*head+fair_bit, state, length-i-1)] -= 1
        for item in hybrids[-1]:
            assert delta[item] * (1 << (length-i-1)) == hybrids[i][item] - hybrids[i+1][item]
    return length, len(hybrids[-1])


def test_eligibility():
    seeds = 8
    checked = 0
    for test_count in (1, 2, 3, 4):
        # Any ineligible test discards no seeds. Zero is already in this family.
        retained = [mask for mask in range(1 << seeds) if 2*test_count*mask.bit_count() <= seeds]
        for rejection_sets in product(retained, repeat=test_count):
            rejected = 0
            for mask in rejection_sets:
                rejected |= mask
            assert rejected.bit_count() <= seeds//2
            first = next(i for i in range(seeds) if not (rejected >> i & 1))
            assert all(not (mask >> first & 1) for mask in rejection_sets)
            checked += 1
    return checked


def canonical(table, p):
    outputs = []
    for order in permutations(range(p)):
        for shift in range(1 << p):
            image = 0
            for x in range(1 << p):
                y = sum(((x >> j) & 1) << pos for j, pos in enumerate(order)) ^ shift
                image |= ((table >> y) & 1) << x
            outputs.extend([image, ((1 << (1 << p))-1) ^ image])
    return min(outputs)


def test_negative_orbits(mapping):
    # Each template has exactly p-1 gates: a read-once construction and p essential inputs.
    templates = [(2, lambda a,b,c: a & b), (2, lambda a,b,c: a ^ b),
                 (3, lambda a,b,c: a & b & c), (3, lambda a,b,c: a ^ b ^ c),
                 (3, lambda a,b,c: a & (b ^ c)), (3, lambda a,b,c: a ^ (b & c))]
    classes = defaultdict(set)
    malformed = 0
    for x, r in product(mapping, repeat=2):
        y = mapping[x]
        for c in (0, 1):
            positive = c == (x & r).bit_count() % 2
            t = 3*y+r+c
            if not positive and t % 11 == 0:
                malformed += 1
                continue
            p, function = templates[t % len(templates)]
            full = []
            for row in range(1 << (p+1)):
                coords = [(row >> i & 1) ^ (r >> i & 1) for i in reversed(range(p))]
                full.append(function(*(coords+[0])[:3]) ^ (y & 1))
            essential = [i for i in range(p+1) if any(bit != full[row ^ (1 << i)] for row, bit in enumerate(full))]
            assert essential == list(range(p))
            table = sum(bit << row for row, bit in enumerate(full[:1 << p]))
            threshold = (p-1) if positive else (p-2)
            classes[p, threshold, canonical(table, p)].add(positive)
    assert all(len(labels) == 1 for labels in classes.values()) and malformed
    return len(classes), malformed


def main():
    maps = {}
    total = 0
    for n in range(1, 5):
        maps[n], restrictions, variables, clauses = test_root(n)
        total += restrictions
        print(f'n={n}: root UNSAT by DPLL, {variables} variables, {clauses} clauses, {restrictions} byte-for-byte clause-list restrictions.')
    print(f'{total} paired public triples: each positive SAT and each negative UNSAT by a second literal-CNF search.')
    stages, atoms = test_stretch(maps[2])
    print(f'{stages} adjacent stretch hybrids compared on all {atoms} complete bit-string/state atoms.')
    print(f'{test_eligibility()} admissible tuples of retained failure masks covered at most half of eight seeds.')
    orbits, malformed = test_negative_orbits(maps[3])
    print(f'{orbits} normalized arity/cutoff/orbit classes of small constructed outputs were answer-disjoint; {malformed} malformed negatives.')
    print('The small permutations have no claimed security. These examples test the encodings and finite combinatorics.')


if __name__ == '__main__':
    main()
