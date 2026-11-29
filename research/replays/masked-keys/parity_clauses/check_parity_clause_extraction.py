"""Exhaustive small checks for the pointwise cubes and the affine conditional fibers."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def affine(points):
    if not points or len(points) & (len(points) - 1):
        return False
    origin = next(iter(points))
    return all(x ^ y ^ origin in points for x in points for y in points)


def all_flats(width):
    # Closing a flat under translation by a single new vector doubles it.
    flats = {frozenset([x]) for x in range(1 << width)}
    front = flats.copy()
    while front:
        new = set()
        for flat in front:
            origin = next(iter(flat))
            for x in range(1 << width):
                if x not in flat:
                    new.add(flat.union(y ^ x ^ origin for y in flat))
        front = new - flats
        flats.update(front)
    return sorted(flats, key=lambda x: (len(x), sorted(x)))


def allowed(x, clause):
    i, a, j, b = clause
    return (x >> i & 1, x >> j & 1) != (a, b)


def canonical_clauses(width, points):
    clauses = [(i, a, j, b) for i, j in combinations(range(width), 2)
               for a, b in product(range(2), repeat=2)]
    return [c for c in clauses if all(allowed(x, c) for x in points)]


class RootedFormula:
    def __init__(self, width, clauses, points, root):
        self.root = root
        up = [1 << i for i in range(width)]
        for i, a, j, b in clauses:
            a ^= root >> i & 1
            b ^= root >> j & 1
            assert a or b
            if a != b:
                if a:
                    up[i] |= 1 << j
                else:
                    up[j] |= 1 << i
        for j in range(width):
            for i in range(width):
                if up[i] >> j & 1:
                    up[i] |= up[j]

        live = 0
        for x in points:
            live |= x ^ root
        self.blocks = []
        owner = {}
        for i in bits(live):
            if i in owner:
                continue
            members = [j for j in bits(live & up[i]) if up[j] >> i & 1]
            for j in members:
                owner[j] = len(self.blocks)
            self.blocks.append(sum(1 << j for j in members))

        self.size = len(self.blocks)
        self.up = []
        self.neighbors = [0] * self.size
        for group in self.blocks:
            i = next(bits(group))
            self.up.append(sum(1 << g for g, member in enumerate(self.blocks) if up[i] & member))
        for i, _, j, _ in clauses:
            if i in owner and j in owner and owner[i] != owner[j]:
                self.neighbors[owner[i]] |= 1 << owner[j]
                self.neighbors[owner[j]] |= 1 << owner[i]

    def expand(self, signature):
        x = self.root
        for g in bits(signature):
            x ^= self.blocks[g]
        return x

    def compress(self, x):
        return sum(1 << i for i, group in enumerate(self.blocks) if (x ^ self.root) & group)

    def minima(self, active):
        above = 0
        for g in bits(active):
            above |= self.up[g] ^ (1 << g)
        return active & ~above

    def closure(self, generators):
        active = 0
        for g in bits(generators):
            active |= self.up[g]
        return active

    def independent(self, mask):
        return all(not (mask & self.neighbors[g]) for g in bits(mask))


def check_formula(width, clauses, points, roots, flats, counts):
    for root in roots:
        formula = RootedFormula(width, clauses, points, root)
        all_groups = (1 << formula.size) - 1
        signatures = {x: formula.compress(x) for x in points}
        assert all(formula.expand(s) == x for x, s in signatures.items())
        mins = {x: formula.minima(s) for x, s in signatures.items()}
        assert all(formula.closure(mins[x]) == s for x, s in signatures.items())
        cubes = {x: {formula.expand(s ^ mask) for mask in subsets(mins[x])}
                 for x, s in signatures.items()}
        assert all(cube <= points and affine(cube) for cube in cubes.values())
        counts["rooted formulas"] += 1
        independent = [i for i in subsets(all_groups) if formula.independent(i)]
        for flat in flats:
            legal = points & flat
            if not legal:
                continue
            defect = width - (len(flat).bit_length() - 1)
            counts["nonempty affine slices"] += 1
            for x in legal:
                sliced = cubes[x] & flat
                assert affine(sliced) and len(sliced) >= 1 << max(0, mins[x].bit_count() - defect)
                counts["pointwise cubes"] += 1
            for chosen in independent:
                groups = defaultdict(set)
                for x in legal:
                    groups[signatures[x] & ~chosen].add(x)
                for cell in groups.values():
                    assert affine(cell)
                    for x in cell:
                        dimension = (chosen & mins[x]).bit_count() - defect
                        assert len(cell) >= 1 << max(0, dimension)
                    counts["conditional affine fibers"] += 1


def check_branch_tree(width, points, degree, counts):
    leaves = []

    def branch(remaining, word):
        formula = RootedFormula(width, canonical_clauses(width, remaining), remaining, min(remaining))
        high = next((g for g, ns in enumerate(formula.neighbors) if ns.bit_count() > degree), None)
        if high is None:
            leaves.append((word, remaining))
            return
        sides = [set(), set()]
        for x in remaining:
            sides[formula.compress(x) >> high & 1].add(x)
        # Canonical clauses supply all certified pairs. Either sign can be chosen
        # if both force sufficiently many other normalized coordinates.
        losses = []
        for side in sides:
            varying = 0
            first = formula.compress(next(iter(side)))
            for x in side:
                varying |= first ^ formula.compress(x)
            losses.append(formula.size - varying.bit_count() - 1)
        heavy = max(range(2), key=losses.__getitem__)
        assert 2 * losses[heavy] >= formula.neighbors[high].bit_count()
        for value in range(2):
            branch(sides[value], word + (int(value == heavy),))

    branch(points, ())
    assert len(leaves) <= sum(comb(width, j) for j in range(min(width, 2 * width // degree) + 1))
    assert all(len(word) <= width and sum(word) <= 2 * width // degree for word, _ in leaves)
    assert sum(len(cell) for _, cell in leaves) == len(points)
    assert set.union(*(cell for _, cell in leaves)) == points
    counts["terminal branching cells"] += len(leaves)


def main():
    counts = Counter()
    width = 3
    space = range(1 << width)
    flats = all_flats(width)
    for mask in range(1, 1 << (1 << width)):
        points = set(bits(mask))
        clauses = canonical_clauses(width, points)
        if points != {x for x in space if all(allowed(x, c) for c in clauses)}:
            continue
        counts["three-bit relations"] += 1
        check_formula(width, clauses, points, sorted(points), flats, counts)
        check_branch_tree(width, points, 1, counts)

    rng = Random(104729)
    for width in (5, 7, 8):
        for _ in range(12):
            root = rng.randrange(1 << width)
            clauses = []
            for _ in range(2 * width):
                i, j = rng.sample(range(width), 2)
                a, b = rng.choice(((1, 0), (0, 1), (1, 1)))
                clauses.append((i, a ^ (root >> i & 1), j, b ^ (root >> j & 1)))
            points = {x for x in range(1 << width) if all(allowed(x, c) for c in clauses)}
            flats = []
            for _ in range(4):
                checks = [rng.randrange(1, 1 << width) for _ in range(rng.randrange(4))]
                syndrome = rng.choice(sorted(points))
                flats.append({x for x in range(1 << width)
                              if all(((x ^ syndrome) & h).bit_count() % 2 == 0 for h in checks)})
            check_formula(width, clauses, points, [root], flats, counts)
            check_branch_tree(width, points, 2, counts)
    assert counts["three-bit relations"] == 165
    print(dict(counts))


if __name__ == "__main__":
    main()
