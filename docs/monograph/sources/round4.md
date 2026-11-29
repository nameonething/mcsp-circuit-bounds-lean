[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `round4/`

- [`round4/disperser/check_five_bit_optima.py`](#src-round4-disperser-check-five-bit-optima-py)
- [`round4/disperser/check_five_bit_symmetry.py`](#src-round4-disperser-check-five-bit-symmetry-py)
- [`round4/disperser/five_bit_langevin_certificates.csv`](#src-round4-disperser-five-bit-langevin-certificates-csv)
- [`round4/disperser/five_bit_orbit_certificates.csv`](#src-round4-disperser-five-bit-orbit-certificates-csv)
- [`round4/disperser/quad_audit.py`](#src-round4-disperser-quad-audit-py)
- [`round4/record_attempt/PotentialBounds.lean`](#src-round4-record-attempt-potentialbounds-lean)
- [`round4/record_attempt/check_masked_tight.py`](#src-round4-record-attempt-check-masked-tight-py)
- [`round4/record_attempt/check_measure_rows.py`](#src-round4-record-attempt-check-measure-rows-py)
- [`round4/record_attempt/check_tight_circuit.py`](#src-round4-record-attempt-check-tight-circuit-py)

<a id="src-round4-disperser-check-five-bit-optima-py"></a>

<details>
<summary>round4/disperser/check_five_bit_optima.py</summary>

<!-- master-source round4/disperser/check_five_bit_optima.py 6f88e7e1ea43b43d90da2bd22d4756bfa2ca520d15370ea26c4d85935a69a093 -->
~~~~~~~python
"""Verify quadratic-variety bounds against two five-bit classification tables."""

import csv
from itertools import combinations
from pathlib import Path


FULL = (1 << 32) - 1
AFFINE_GROUP_SIZE = 32 * 31 * 30 * 28 * 24 * 16
PAIRS = tuple(combinations(range(5), 2))
FEATURES = tuple(1 | (x << 1) | sum(1 << (6 + k) for k, (i, j) in enumerate(PAIRS)
                                   if (x >> i) & (x >> j) & 1)
                 for x in range(32))


def quadratic_closure(points):
    basis = [0] * 16

    def reduce(v):
        while v:
            row = basis[v.bit_length() - 1]
            if not row:
                break
            v ^= row
        return v

    for x in points:
        rest = reduce(FEATURES[x])
        if rest:
            basis[rest.bit_length() - 1] = rest
    return sum(1 << x for x in range(32) if not reduce(FEATURES[x]))


def verify_witness(table, witness, size, minority):
    pts = tuple(x for x in range(32) if witness >> x & 1)
    assert len(pts) >= size and quadratic_closure(pts) == witness
    assert min((witness & table).bit_count(), (witness & ~table).bit_count()) <= minority


def boundary_passes(table, size, minority):
    """Look for all size-row seeds that could lie in a bad variety of size >= size."""
    tests = 0
    for color in (0, 1):
        majority = tuple(x for x in range(32) if (table >> x & 1) == color)
        other = tuple(x for x in range(32) if (table >> x & 1) != color)
        forbidden = table if color == 0 else FULL ^ table
        for nrare in range(minority + 1):
            for majors in combinations(majority, size - nrare):
                for rare in combinations(other, nrare):
                    closure = quadratic_closure(majors + rare)
                    tests += 1
                    if (closure & forbidden).bit_count() <= minority:
                        return False, tests
    return True, tests


def evaluate_anf(anf):
    if anf == "0":
        return 0
    masks = []
    for term in anf.split("+"):
        assert all(v in "abcde" for v in term) and len(set(term)) == len(term)
        masks.append(sum(1 << "abcde".index(v) for v in term))
    return sum((sum((x & mask) == mask for mask in masks) % 2) << x for x in range(32))


def verify_dataset(filename, expected_rows, has_anf):
    path = Path(__file__).with_name(filename)
    with path.open(encoding="ascii", newline="") as source:
        rows = list(csv.DictReader(source))
    assert [int(row["class"]) for row in rows] == list(range(1, expected_rows + 1))
    assert len({row["word_hex"] for row in rows}) == expected_rows
    total = 0
    counts = [0, 0, 0]
    classes = [[], [], []]
    for row in rows:
        table = int(row["word_hex"], 16)
        mult = int(row["orbit_size"])
        if has_anf:
            assert evaluate_anf(row["anf"]) == table
            stabilizer = int(row["stabilizer"])
            assert stabilizer > 0 and AFFINE_GROUP_SIZE % stabilizer == 0
            assert mult == 2 * (AFFINE_GROUP_SIZE // stabilizer)
        total += mult
        passed = []
        for col, size, rare in (("mono_variety_hex", 13, 0),
                                ("minority_one_variety_hex", 14, 1)):
            mask = int(row[col], 16)
            verify_witness(table, mask, size, rare)
            # A witness already exceeding the universal baseline proves failure
            # at the next cutoff. Otherwise positivity is checked by complete search.
            ok = mask.bit_count() == size and boundary_passes(table, size + 1, rare)[0]
            passed.append(ok)
        for i, ok in enumerate((passed[0], passed[1], all(passed))):
            if ok:
                classes[i].append(int(row["class"]))
                counts[i] += mult
    assert total == 1 << 32
    assert [len(c) for c in classes] == [4, 12, 3]
    assert counts == [63678464, 303873408, 63662592]
    label = "Langevin orbits" if has_anf else "CTCrypt source rows"
    print(f"Verified {2*len(rows)} variety witnesses over {len(rows)} {label}; "
          f"sum of multiplicities={total}.")
    for name, ids, count in zip(("b=1", "b=2", "both"), classes, counts):
        print(f"Optimal for {name}: weight {count}, {label} {ids}.")
    return classes


def main():
    ctcrypt = verify_dataset("five_bit_orbit_certificates.csv", 210, False)
    assert ctcrypt[2] == [188, 203, 209]
    langevin = verify_dataset("five_bit_langevin_certificates.csv", 206, True)
    assert langevin[2] == [29, 56, 114]
    for word in (0xE25CCF42, 0xBEA56C44):
        test_counts = []
        for size, rare in ((14, 0), (15, 1)):
            passed, calls = boundary_passes(word, size, rare)
            assert passed
            test_counts.append(calls)
        print(f"{word:#010x} attains both optima (subset checks {test_counts}).")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round4-disperser-check-five-bit-symmetry-py"></a>

<details>
<summary>round4/disperser/check_five_bit_symmetry.py</summary>

<!-- master-source round4/disperser/check_five_bit_symmetry.py 20204bb61745823f31eae1d8f0f2bd27554bbd77190cda04fb81ae27c6fb5b52 -->
~~~~~~~python
"""Independently count five-bit affine/complement orbits and check CSV representatives."""

from collections import Counter, defaultdict
import csv
from functools import lru_cache
from math import prod
from pathlib import Path


N = 5
POINTS = 1 << N
FULL = (1 << POINTS) - 1


def bits(mask):
    while mask:
        one = mask & -mask
        yield one.bit_length() - 1
        mask ^= one


def shift(mask, vector):
    return sum(1 << (x ^ vector) for x in bits(mask))


def poly_rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def invariant_factors(remaining, previous=1):
    if not remaining:
        yield ()
    for degree in range(1, remaining + 1):
        for polynomial in range((1 << degree) + 1, 1 << (degree + 1), 2):
            if poly_rem(polynomial, previous) == 0:
                for rest in invariant_factors(remaining - degree, polynomial):
                    yield (polynomial,) + rest


def companion_action(factors):
    offset = 0
    columns = []
    for polynomial in factors:
        degree = polynomial.bit_length() - 1
        columns.extend(1 << (offset + j + 1) for j in range(degree - 1))
        columns.append((polynomial ^ (1 << degree)) << offset)
        offset += degree
    assert offset == N
    action = [0] * POINTS
    for x in range(1, POINTS):
        one = x & -x
        action[x] = action[x ^ one] ^ columns[one.bit_length() - 1]
    assert len(set(action)) == POINTS
    return action


@lru_cache(None)
def sum_spaces(left, right):
    return sum(shift(left, v) for v in bits(right))  # disjoint cosets for direct sums


def centralizer(factors, action):
    states = {1: 1}  # mask of the zero subspace, with one choice so far
    for polynomial in factors:
        cyclic = Counter()
        degree = polynomial.bit_length() - 1
        for generator in range(1, POINTS):
            span, image, rhs = 1, generator, 0
            for j in range(degree):
                if (span >> image) & 1:
                    break
                span |= shift(span, image)
                if polynomial & (1 << j):
                    rhs ^= image
                image = action[image]
            else:
                if image == rhs:  # f(A) v = 0 and all degree-many vectors independent
                    cyclic[span] += 1
        next_states = Counter()
        for span, count in states.items():
            for new, choices in cyclic.items():
                if span & new == 1:
                    next_states[sum_spaces(span, new)] += count * choices
        states = next_states
    assert set(states) == {FULL}
    return states[FULL]


def cycle_lengths(action, translation):
    seen = 0
    lengths = []
    for start in range(POINTS):
        if (seen >> start) & 1:
            continue
        x, length = start, 0
        while not (seen >> x) & 1:
            seen |= 1 << x
            x = action[x] ^ translation
            length += 1
        assert x == start
        lengths.append(length)
    return lengths


def burnside():
    gl = prod(POINTS - (1 << i) for i in range(N))
    count = ordinary = swapped = classes = 0
    for factors in invariant_factors(N):
        action = companion_action(factors)
        cent = centralizer(factors, action)
        assert gl % cent == 0
        class_size = gl // cent
        count += class_size
        classes += 1
        for translation in range(POINTS):
            lengths = cycle_lengths(action, translation)
            fixed = 1 << len(lengths)
            ordinary += class_size * fixed
            if all(l % 2 == 0 for l in lengths):
                swapped += class_size * fixed
    group_size = 2 * POINTS * gl
    assert count == gl and (ordinary + swapped) % group_size == 0
    assert ordinary % (POINTS * gl) == 0
    return gl, classes, ordinary, swapped, group_size, (ordinary + swapped) // group_size


def affine_flats():
    spaces = {1}
    flats = []
    for dimension in range(1, N):
        spaces = {
            old | shift(old, v) for old in spaces for v in range(1, POINTS)
            if not (old >> v) & 1
        }
        if dimension >= 2:
            level = {shift(space, t) for space in spaces for t in range(POINTS)}
            flats.append([tuple(flat for flat in level if (flat >> x) & 1)
                          for x in range(POINTS)])
    return flats


def profiles(table, flats):
    # A pointed invariant: the bit, then the weight histograms of all incident flats.
    result = [[] for _ in range(POINTS)]
    for x in range(POINTS):
        result[x].append((table >> x) & 1)
        for dimension, level in enumerate(flats, 2):
            histogram = [0] * ((1 << dimension) + 1)
            for flat in level[x]:
                histogram[(table & flat).bit_count()] += 1
            result[x].extend(histogram)
    return tuple(tuple(row) for row in result)


def frame_matches(source, target):
    """Generate all affine bijections preserving the full pointed profiles."""
    labels = {p: i for i, p in enumerate(set(source + target))}
    source = tuple(labels[p] for p in source)
    target = tuple(labels[p] for p in target)

    def extend(images, anchor):
        size = len(images)
        if size == POINTS:
            yield images
            return
        used = {image ^ anchor for image in images}
        for vector in range(1, POINTS):
            if vector in used:
                continue
            translated = [image ^ vector for image in images]
            if all(source[size + j] == target[v] for j, v in enumerate(translated)):
                yield from extend(images + translated, anchor)

    for anchor in range(POINTS):
        if source[0] == target[anchor]:
            yield from extend([anchor], anchor)


def representatives():
    path = Path(__file__).with_name("five_bit_orbit_certificates.csv")
    with path.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    words = [int(row["word_hex"], 16) for row in rows]
    assert len(words) == len(set(words)) and all(0 <= word <= FULL for word in words)
    return rows, words


def inequivalence(words):
    flats = affine_flats()
    by_key = defaultdict(list)
    detailed = {}
    canonical = {}
    for word in words:
        options = []
        for table in (word, FULL ^ word):
            specific = profiles(table, flats)
            key = tuple(sorted(specific))
            detailed[table] = specific
            canonical[table] = key
            options.append(key)
        by_key[min(options)].append(word)
    pairs = attempts = 0
    parent = {w: w for w in words}

    def find(w):
        while w != parent[w]:
            w = parent[w]
        return w

    duplicates = []
    for group in by_key.values():
        for i, first in enumerate(group):
            for second in group[i + 1:]:
                pairs += 1
                for target in (second, FULL ^ second):
                    if canonical[first] == canonical[target]:
                        attempts += 1
                        frame = next(frame_matches(detailed[first], detailed[target]), None)
                        if frame is not None:
                            assert len(set(frame)) == POINTS
                            assert all(((first >> x) ^ (target >> frame[x])) & 1 == 0
                                       for x in range(POINTS))
                            basis_images = [frame[0]] + [frame[1 << i] ^ frame[0] for i in range(N)]
                            duplicates.append((first, second, second != target, basis_images))
                            parent[find(second)] = find(first)
                            break
    distinct = {find(w) for w in words}
    return len(by_key), pairs, attempts, duplicates, distinct, detailed, canonical


def optimal_orbits(rows, distinct, detailed, canonical, group_size):
    # The reported orbit_size column is deliberately absent from these calculations.
    from quad_audit import evaluations, in_span, largest_bad, make_basis

    features = evaluations(N)
    counts, class_ids = [0, 0, 0], [[], [], []]
    emitted = []
    for row in rows:
        word = int(row["word_hex"], 16)
        passes = []
        for field, minimum, minority in (("mono_variety_hex", 13, 0),
                                         ("minority_one_variety_hex", 14, 1)):
            mask = int(row[field], 16)
            subset = tuple(bits(mask))
            pivots = make_basis(subset, features, 16)
            assert mask == sum(1 << x for x in range(POINTS) if in_span(features[x], pivots))
            assert len(subset) >= minimum
            assert min((word & mask).bit_count(), ((FULL ^ word) & mask).bit_count()) <= minority
            if word in distinct:
                # A larger displayed counterexample already excludes this orbit.
                passes.append(len(subset) == minimum and
                              largest_bad(N, word, minority, N)["M"] == minimum)
        if word not in distinct or not any(passes):
            continue
        stabilizer = 0
        for table in (word, FULL ^ word):
            if canonical[word] == canonical[table]:
                stabilizer += sum(1 for _ in frame_matches(detailed[word], detailed[table]))
        assert group_size % stabilizer == 0
        orbit = group_size // stabilizer
        class_id = int(row["class"])
        emitted.append((class_id, word, stabilizer, orbit, tuple(passes)))
        for i, passed in enumerate((passes[0], passes[1], all(passes))):
            if passed:
                counts[i] += orbit
                class_ids[i].append(class_id)
    return emitted, counts, class_ids


if __name__ == "__main__":
    size, classes, ordinary, swapped, group, number = burnside()
    print(f"GL order {size}, rational canonical classes {classes}.")
    print(f"Burnside numerator {ordinary}+{swapped}={ordinary+swapped}, "
          f"symmetry group order {group}, orbits {number}.")
    print(f"Input-affine group alone has {ordinary // (group // 2)} Boolean-function orbits.")
    rows, words = representatives()
    groups, pairs, attempts, duplicates, distinct, detailed, canonical = inequivalence(words)
    print(f"{len(words)} words, {groups} pointed-profile groups, {pairs} residual pairs, "
          f"{attempts} signed frame searches, {len(distinct)} distinct signed-affine orbits.")
    for first, second, flip, frame in duplicates:
        print(f"  {first:08x} = {second:08x} after output flip {int(flip)}, "
              f"affine origin and ordered image columns {frame}")
    assert number == len(distinct) == 206
    optimal, counts, classes = optimal_orbits(rows, distinct, detailed, canonical, group)
    for cid, word, stabilizer, orbit, passes in optimal:
        print(f"  optimum class {cid}, word {word:08x}, signed stabilizer {stabilizer}, "
              f"orbit {orbit}, b=1/b=2 optimal {int(passes[0])}/{int(passes[1])}")
    for label, count, ids in zip(("b=1", "b=2", "both"), counts, classes):
        print(f"Optimal for {label}: {count} truth tables across {len(ids)} orbits {ids}")
~~~~~~~

</details>

<a id="src-round4-disperser-five-bit-langevin-certificates-csv"></a>

<details>
<summary>round4/disperser/five_bit_langevin_certificates.csv</summary>

<!-- master-source round4/disperser/five_bit_langevin_certificates.csv 0df5a84eb2fbdd95c195461eb3de93f8b69d1dbe28f379cd20fecc1c7684cffe -->
~~~~~~~csv
class,word_hex,orbit_size,mono_variety_hex,minority_one_variety_hex,stabilizer,anf
1,00000000,2,0000ffff,0000ffff,319979520,0
2,aaaaaaaa,62,55555555,55555555,10321920,a
3,88888888,1240,00037777,00077777,516096,ab
4,78787878,8680,87878787,87878787,73728,ab+c
5,6ac06ac0,27776,000f953f,003f953f,23040,bc+ad
6,953f6ac0,27776,0ac0953f,6ac0953f,23040,bc+ad+e
7,80808080,2480,00033f3f,000f3f3f,258048,abc
8,2a2a2a2a,17360,0055d5d5,00d5d5d5,36864,a+abc
9,7f807f80,59520,803f803f,803f803f,10752,abc+d
10,2a802a80,104160,000f953f,003f953f,6144,abc+ad
11,e64ce64c,312480,19b319b3,19b319b3,2048,b+abc+ad
12,d580d580,416640,003f2a3f,003f2a3f,1536,abc+d+ad
13,d57f2a80,833280,2a80953f,2a80953f,768,abc+ad+e
14,e62a4c80,1666560,0095333f,1195333f,384,abc+bd+ae
15,16dabc70,1666560,6125438f,6125438f,384,c+abc+bd+ae
16,7f808080,634880,00033f3f,000f3f3f,1008,abc+de
17,d52a2a2a,4444160,0055d5d5,00d5d5d5,144,a+abc+de
18,2888a000,55552,00030fff,00330fff,11520,acd+abe
19,82220aaa,55552,0055f555,5555f555,11520,a+acd+abe
20,e4446ccc,1666560,03bb8333,03bb8333,384,b+acd+abe
21,e84860c0,3333120,00330f3f,03330f3f,192,bc+acd+abe
22,42e2ca6a,3333120,151d3595,151d3595,192,a+bc+acd+abe
23,17489fc0,19998720,2833603f,08b7607b,32,bc+d+acd+abe
24,d8885000,555520,00030fff,00330fff,1152,cd+acd+abe
25,7222faaa,555520,05dd0555,0ddd0555,1152,a+cd+acd+abe
26,14449ccc,6666240,03bb4333,03bb4333,96,b+cd+acd+abe
27,e4b46c3c,9999360,1b0b13c3,130bd3c3,64,b+c+cd+acd+abe
28,e4789c00,5332992,030303ff,010366ff,120,bd+cd+acd+abe+ce
29,4ed236aa,5332992,012dc955,012dc957,120,a+bd+cd+acd+abe+ce
30,80008000,992,00030fff,000f0fff,645120,abcd
31,2aaa2aaa,14880,5555d555,5555d555,43008,a+abcd
32,7fff8000,15872,80000fff,0000ffff,40320,abcd+e
33,08880888,34720,00037777,00077777,18432,ab+abcd
34,a222a222,104160,00dd0ddd,00dd0ddd,6144,a+ab+abcd
35,f878f878,416640,78787878,78787878,1536,ab+c+abcd
36,f7770888,555520,00887777,88887777,1152,ab+abcd+e
37,eac0eac0,277760,003f153f,003f153f,2304,bc+ad+abcd
38,406a406a,166656,00953f95,3f953f95,3840,a+bc+ad+abcd
39,153feac0,444416,2ac0153f,6ac0953f,1440,bc+ad+abcd+e
40,2aaa8000,238080,00050fff,00550fff,2688,abcd+ae
41,e6664ccc,1666560,1119b333,1119b337,384,b+abcd+ae
42,d5558000,238080,000a0fff,00aa0fff,2688,abcd+e+ae
43,19994ccc,1666560,2226b333,a226b333,384,b+abcd+e+ae
44,ea6a40c0,6666240,00053f3f,00153f3f,96,bc+abcd+ae
45,156abfc0,6666240,2a95403f,6a95c03f,96,bc+d+abcd+ae
46,159540c0,1666560,000a3f3f,002a3f3f,384,bc+abcd+e+ae
47,d9598c0c,4999680,00a633f3,22a633f3,128,b+bc+abcd+e+ae
48,ea95bfc0,6666240,0a953fc0,6a953fc0,96,bc+d+abcd+e+ae
49,08888000,69440,00030fff,00330fff,9216,abcd+abe
50,a2222aaa,208320,005dd555,555dd555,3072,a+abcd+abe
51,f87870f0,833280,03838f0f,03838f1f,768,c+abcd+abe
52,f7778000,1111040,00880fff,08880fff,576,abcd+e+abe
53,a82820a0,1249920,00035f5f,00135f5f,512,ac+abcd+abe
54,64e4ec6c,1249920,131b1393,131b1397,512,b+ac+abcd+abe
55,58d8d050,2499840,03230faf,03230faf,256,c+ac+abcd+abe
56,5728dfa0,4999680,2893205f,a8c3203f,128,ac+d+abcd+abe
57,57d720a0,9999360,00285f5f,28285f5f,64,ac+abcd+e+abe
58,6248eac0,4999680,1133153f,1933153f,128,bc+ad+abcd+abe
59,6db8e530,1666560,92031acf,92031acf,384,c+bc+d+ad+abcd+abe
60,9db7eac0,6666240,9427eac0,1db7e248,96,bc+ad+abcd+e+abe
61,f8887000,4444160,00030fff,00330fff,144,cd+abcd+abe
62,5222daaa,13332480,05dd2555,05dd2555,48,a+cd+abcd+abe
63,07777000,4444160,00880fff,08880fff,144,cd+abcd+e+abe
64,f78780f0,13332480,08583f0f,0818ff0f,48,c+cd+abcd+e+abe
65,a2228000,833280,00050fff,00550fff,768,abcd+ae+abe
66,08882aaa,833280,0057d555,5557d555,768,a+abcd+ae+abe
67,6eee4ccc,1666560,0eee0ccc,0eee0ccc,384,b+abcd+ae+abe
68,52d270f0,9999360,05258f0f,89298f0f,64,c+abcd+ae+abe
69,5ddd8000,3333120,00220fff,02220fff,192,abcd+e+ae+abe
70,ad2d70f0,9999360,50528f0f,50528f1f,64,c+abcd+e+ae+abe
71,62e240c0,9999360,00053f3f,00153f3f,64,bc+abcd+ae+abe
72,c848ea6a,9999360,15371595,15371595,64,a+bc+abcd+ae+abe
73,9de2bfc0,19998720,15623fc0,1cc2afc1,32,bc+d+abcd+ae+abe
74,9d1d40c0,9999360,00223f3f,00623f3f,64,bc+abcd+e+ae+abe
75,6dedb030,9999360,82120fcf,1212cfcf,64,c+bc+abcd+e+ae+abe
76,621dbfc0,19998720,9562403f,9562403f,32,bc+d+abcd+e+ae+abe
77,52227000,3333120,00050fff,00550fff,192,cd+abcd+ae+abe
78,f888daaa,3333120,05772555,07772555,192,a+cd+abcd+ae+abe
79,9eeebccc,6666240,06663ccc,96663ccc,96,b+cd+abcd+ae+abe
80,a2d280f0,19998720,05253f0f,05253f0f,32,c+cd+abcd+ae+abe
81,6e1e4c3c,19998720,916133c3,91a1f3c3,32,b+c+cd+abcd+ae+abe
82,addd7000,53329920,00220fff,02220fff,12,cd+abcd+e+ae+abe
83,f8788000,13332480,00030fff,03030fff,48,abcd+abe+ce
84,52d22aaa,39997440,052dd555,052dd555,16,a+abcd+abe+ce
85,07787f00,53329920,f08180ff,f08180ff,12,d+abcd+abe+ce
86,07878000,6666240,00180fff,08180fff,96,abcd+e+abe+ce
87,ad2d2aaa,19998720,50d2d555,50d2d555,32,a+abcd+e+abe+ce
88,f77770f0,6666240,333330f0,f33330f0,96,c+abcd+e+abe+ce
89,5dddda5a,19998720,051dda5a,051dda5a,32,a+c+abcd+e+abe+ce
90,f8877f00,53329920,07788077,036980ff,12,d+abcd+e+abe+ce
91,52782a00,39997440,000355ff,010355ff,16,ad+abcd+abe+ce
92,f8d280aa,39997440,05055f55,052d7755,16,a+ad+abcd+abe+ce
93,9eb4e6cc,79994880,0ab466cc,94b4a6ce,8,b+ad+abcd+abe+ce
94,ad78d500,159989760,12030aff,52851abe,4,d+ad+abcd+abe+ce
95,ad872a00,79994880,001855ff,021855ff,8,ad+abcd+e+abe+ce
96,614be6cc,79994880,96341933,96341933,8,b+ad+abcd+e+abe+ce
97,5287d500,79994880,09180aff,a5500aff,8,d+ad+abcd+e+abe+ce
98,9e4b19cc,79994880,41b46633,61b4a63b,8,b+d+ad+abcd+e+abe+ce
99,eac08000,8888320,00030fff,000f0fff,72,abcd+bce+ade
100,406a2aaa,53329920,0785d555,0785d555,12,a+abcd+bce+ade
101,8ca6e666,79994880,73591119,53d91199,8,a+b+abcd+bce+ade
102,153f8000,8888320,00c00fff,c0c00fff,72,abcd+e+bce+ade
103,bf952aaa,53329920,af050aaa,1f952a2a,12,a+abcd+e+bce+ade
104,7359e666,79994880,1351e666,1351e666,8,a+b+abcd+e+bce+ade
105,2a0040c0,888832,00033f3f,000f3f3f,720,bc+abcd+bce+ade
106,80aaea6a,13332480,1f151595,1f151595,48,a+bc+abcd+bce+ade
107,d5ff40c0,8888320,0a003f3f,2a003f3f,72,bc+abcd+e+bce+ade
108,7f55ea6a,5332992,15156a6a,1f152a6a,120,a+bc+abcd+e+bce+ade
109,a288c848,39997440,084707b7,444733b7,16,ab+bc+abcd+bce+ade
110,c4eeae2e,13332480,c02e2e2e,c4ca8e6e,48,a+b+ab+bc+abcd+bce+ade
111,527838b8,159989760,a8074747,0d07c74d,4,ab+c+bc+abcd+bce+ade
112,5d77c848,79994880,a20833b7,0288b7b7,8,ab+bc+abcd+e+bce+ade
113,f7dd62e2,79994880,621d62e2,b39562e2,8,a+ab+bc+abcd+e+bce+ade
114,5287c7b8,53329920,84783847,8c38384f,12,ab+c+bc+d+abcd+e+bce+ade
115,8660eca0,53329920,100f135f,7997124e,12,ac+bd+abcd+bce+ade
116,ba5cd09c,31997952,40a32f63,40a32f63,20,b+c+ac+bd+abcd+bce+ade
117,799feca0,79994880,618beca0,699f8ca1,8,ac+bd+abcd+e+bce+ade
118,10098536,5332992,01367ac9,c8b27ac9,120,a+b+c+ac+d+bd+abcd+e+bce+ade
119,80000000,64,0000ffff,0000ffff,9999360,abcde
120,2aaaaaaa,1984,55555555,55555555,322560,a+abcde
121,08888888,9920,00037777,00077777,64512,ab+abcde
122,a2222222,29760,0005dddd,000ddddd,21504,a+ab+abcde
123,f8787878,277760,78787878,78787878,2304,ab+c+abcde
124,eac06ac0,555520,000f953f,003f953f,1152,bc+ad+abcde
125,406ac06a,333312,00953f95,3f953f95,1920,a+bc+ad+abcde
126,153f6ac0,888832,0ac0953f,6ac0953f,720,bc+ad+e+abcde
127,00808080,9920,00033f3f,000f3f3f,64512,abc+abcde
128,aa2a2a2a,69440,0055d5d5,00d5d5d5,9216,a+abc+abcde
129,ff807f80,238080,3f803f80,cf803f81,2688,abc+d+abcde
130,88080808,69440,00037777,00077777,9216,ab+abc+abcde
131,22a2a2a2,208320,005d5d5d,005d5d5d,3072,a+ab+abc+abcde
132,78f8f8f8,277760,00f8f8f8,00f8f8f8,2304,ab+c+abc+abcde
133,7708f708,1666560,08770877,88c308ff,384,ab+abc+d+abcde
134,aa802a80,833280,000f953f,003f953f,768,abc+ad+abcde
135,002a802a,833280,005557d5,00d557d5,768,a+abc+ad+abcde
136,664ce64c,4999680,19b319b3,19b319b3,128,b+abc+ad+abcde
137,5580d580,1666560,003f2a3f,003f2a3f,384,abc+d+ad+abcde
138,994c194c,4999680,00b3a6b3,2233a6b3,128,b+abc+d+ad+abcde
139,557f2a80,13332480,2a80953f,aa0055ff,48,abc+ad+e+abcde
140,6a40ea40,3333120,003f153f,003f153f,192,bc+abc+ad+abcde
141,c0ea40ea,3333120,3f153f15,3f153f15,192,a+bc+abc+ad+abcde
142,95401540,1666560,000f6a3f,003f6a3f,384,bc+abc+d+ad+abcde
143,598cd98c,4999680,26732673,26732673,128,b+bc+abc+d+ad+abcde
144,95bfea40,13332480,153f6a40,94abea41,48,bc+abc+ad+e+abcde
145,662a4c80,19998720,0095333f,1195333f,32,abc+bd+ae+abcde
146,cc80e62a,19998720,115719d5,135719d5,32,a+abc+bd+ae+abcde
147,96dabc70,39997440,129abc70,965a3cf0,16,c+abc+bd+ae+abcde
148,66d5b380,13332480,192a0c3f,990a0cff,48,abc+d+bd+e+ae+abcde
149,96254370,13332480,209a9c8f,695a3c0f,48,c+abc+d+bd+e+ae+abcde
150,ff808080,634880,00033f3f,000f3f3f,1008,abc+de+abcde
151,552a2a2a,4444160,0055d5d5,00d5d5d5,144,a+abc+de+abcde
152,00807f80,1904640,013f803f,053f803f,336,abc+d+de+abcde
153,aa2ad52a,13332480,11d50ad5,55d502d5,48,a+abc+d+de+abcde
154,77080808,4444160,00037777,00077777,144,ab+abc+de+abcde
155,dda2a2a2,13332480,005d5d5d,005d5d5d,48,a+ab+abc+de+abcde
156,87f8f8f8,17776640,00f8f8f8,00f8f8f8,36,ab+c+abc+de+abcde
157,8808f708,13332480,01770877,03770877,48,ab+abc+d+de+abcde
158,22a25da2,39997440,055d225d,8d5d225d,16,a+ab+abc+d+de+abcde
159,78f807f8,53329920,50f803f8,10f80ff8,12,ab+c+abc+d+de+abcde
160,a888a000,555520,00030fff,00330fff,1152,acd+abe+abcde
161,02220aaa,555520,0055f555,5555f555,1152,a+acd+abe+abcde
162,64446ccc,6666240,03bb8333,03bb8333,96,b+acd+abe+abcde
163,94b49c3c,9999360,2b0b23c3,434b6347,64,b+c+acd+abe+abcde
164,20002888,333312,00778777,00778777,1920,ab+acd+abe+abcde
165,8aaa8222,333312,00552ddd,05552ddd,1920,a+ab+acd+abe+abcde
166,eccce444,6666240,03330bbb,03330bbb,96,b+ab+acd+abe+abcde
167,1c3c14b4,3333120,8343ab4b,8343ab4b,192,b+ab+c+acd+abe+abcde
168,684860c0,19998720,00330f3f,03330f3f,32,bc+acd+abe+abcde
169,c2e2ca6a,19998720,151d3595,151d3595,32,a+bc+acd+abe+abcde
170,a484ac0c,19998720,033303f3,193351f3,32,b+bc+acd+abe+abcde
171,0e2e06a6,19998720,91d13959,91d13959,32,a+b+bc+acd+abe+abcde
172,97489fc0,79994880,2833603f,08b7607b,8,bc+d+acd+abe+abcde
173,5b84530c,79994880,24590cf3,8433a4f3,8,b+bc+d+acd+abe+abcde
174,68b79fc0,79994880,60359fc0,28969fc1,8,bc+d+acd+e+abe+abcde
175,58885000,4444160,00030fff,00330fff,144,cd+acd+abe+abcde
176,f222faaa,4444160,3222faaa,3222faaa,144,a+cd+acd+abe+abcde
177,94449ccc,26664960,03bb4333,03bb4333,24,b+cd+acd+abe+abcde
178,a878a0f0,13332480,03835f0f,03835f0f,48,c+cd+acd+abe+abcde
179,02d20a5a,13332480,0505f5a5,5505f5a5,48,a+c+cd+acd+abe+abcde
180,64b46c3c,79994880,1b0b13c3,8b4b9343,8,b+c+cd+acd+abe+abcde
181,d000d888,13332480,00770777,00770777,48,ab+cd+acd+abe+abcde
182,7aaa7222,13332480,05550ddd,05550ddd,48,a+ab+cd+acd+abe+abcde
183,1ccc1444,26664960,00334bbb,03334bbb,24,b+ab+cd+acd+abe+abcde
184,20f02878,39997440,07075787,07075787,16,ab+c+cd+acd+abe+abcde
185,8a5a82d2,39997440,05255d2d,75055d2d,16,a+ab+c+cd+acd+abe+abcde
186,ec3ce4b4,79994880,642ce4b4,243ce4bc,8,b+ab+c+cd+acd+abe+abcde
187,2fffd888,53329920,28d7d888,0fff1888,12,ab+cd+acd+e+abe+abcde
188,df0f2878,159989760,dd0d0878,1f0f08f8,4,ab+c+cd+acd+e+abe+abcde
189,68e2cac0,13332480,1515153f,1515153f,48,bc+ad+acd+ae+abe+abcde
190,c248606a,13332480,19931f95,19931f95,48,a+bc+ad+acd+ae+abe+abcde
191,97e235c0,39997440,60154a3f,60154a3f,16,bc+d+ad+acd+ae+abe+abcde
192,6712c530,39997440,10651acf,00ed2ade,16,c+bc+d+ad+acd+ae+abe+abcde
193,94445000,888832,00030fff,00330fff,720,cd+acd+be+abe+abcde
194,3eeefaaa,888832,2226faaa,3226faaa,720,a+cd+acd+be+abe+abcde
195,58889ccc,13332480,03774333,03774333,48,b+cd+acd+be+abe+abcde
196,f2223666,13332480,09dd4999,0ddd4999,48,a+b+cd+acd+be+abe+abcde
197,548490c0,13332480,00330f3f,03330f3f,48,bc+cd+acd+be+abe+abcde
198,fe2e3a6a,13332480,2a2e3a6a,2a2e3a6a,48,a+bc+cd+acd+be+abe+abcde
199,98485c0c,39997440,033303f3,659503f3,16,b+bc+cd+acd+be+abe+abcde
200,32e2f6a6,39997440,3222f2a6,22a276e6,16,a+b+bc+cd+acd+be+abe+abcde
201,ab846fc0,159989760,1433903f,407b907b,4,bc+d+cd+acd+be+abe+abcde
202,012ec56a,159989760,a2d13a95,a2d13a95,4,a+bc+d+cd+acd+be+abe+abcde
203,64789c00,63995904,030303ff,990503ff,10,bd+cd+acd+abe+ce+abcde
204,ced236aa,63995904,ccd016aa,ccd016aa,10,a+bd+cd+acd+abe+ce+abcde
205,a8b450cc,106659840,15490f33,074b8b37,6,b+bd+cd+acd+abe+ce+abcde
206,021efa66,106659840,cce10599,bd610799,6,a+b+bd+cd+acd+abe+ce+abcde
~~~~~~~

</details>

<a id="src-round4-disperser-five-bit-orbit-certificates-csv"></a>

<details>
<summary>round4/disperser/five_bit_orbit_certificates.csv</summary>

<!-- master-source round4/disperser/five_bit_orbit_certificates.csv 5d7c9a4350201b4b2196514f4b1ffcc84ee215fa1f9903d1cf29dbc4162735e7 -->
~~~~~~~csv
class,word_hex,orbit_size,mono_variety_hex,minority_one_variety_hex
1,00000000,2,0000ffff,0000ffff
2,00000001,64,0017177e,8117177e
3,00000003,992,00033ffc,000f3ffc
4,00000007,9920,000f1ff8,001f1ff8
5,0000000f,2480,0003fff0,000ffff0
6,00000017,69440,031717e8,171717e8
7,0000001f,69440,007777e0,007777e0
8,00000117,333312,00177ee8,81177ee8
9,0000003f,34720,000fffc0,00ffffc0
10,0000011f,833280,01177ee0,0e177ee0
11,00000356,55552,000ffca9,003ffca9
12,00010117,888832,007e7ee8,007e7ee8
13,0000007f,9920,00ffff80,00ffff80
14,0000013f,833280,81177ec0,3c177ec0
15,00000357,555520,003ffca8,003ffca8
16,0001011f,4444160,007e7ee0,007e7ee0
17,00010356,888832,0056fca9,0356fca9
18,000000ff,1240,00ffff00,00ffff00
19,0000017f,238080,07177e80,03e77e80
20,0000033f,104160,003ffcc0,033ffcc0
21,0000035f,1249920,003ffca0,053ffca0
22,0001013f,6666240,007e7ec0,037e7ec0
23,00010357,8888320,0156fca8,5456fca8
24,00030355,555520,553c3caa,553c3caa
25,00030356,3333120,003cfca9,00fcfca9
26,000001ff,29760,17177e00,e7177e00
27,0000037f,833280,013ffc80,143ffc80
28,00000777,555520,111ff888,87777888
29,0001017f,1904640,017e7e80,067e7e80
30,0001033f,1666560,0556fcc0,9556fcc0
31,0001035f,19998720,0356fca0,f056fca0
32,00030357,13332480,00fcfca8,00fcfca8
33,00030567,13332480,019cfa98,629cfa98
34,00031556,4444160,00fc6aa9,3ffc6aa9
35,000003ff,104160,033ffc00,0f3ffc00
36,0000077f,833280,321ff880,f21ff880
37,0000177e,55552,1e17e881,7e17e881
38,000101ff,238080,037e7e00,077e7e00
39,0001037f,13332480,1556fc80,fc16fc80
40,00010777,8888320,8536f888,ee1e7888
41,0003033f,166656,00fcfcc0,03fcfcc0
42,0003035f,9999360,00fcfca0,01fcfca0
43,0003056f,3333120,059cfa90,f09cfa90
44,00030577,39997440,059cfa88,aa9cfa88
45,00031557,4444160,15fc6aa8,15fc6aa8
46,0003155b,39997440,819ceaa4,4eb4eaa4
47,00035556,634880,15fc2aa9,15fc2aa9
48,0003555a,1666560,033caaa5,333caaa5
49,00071356,5332992,2978eca9,2978eca9
50,000007ff,208320,0f1ff800,1f1ff800
51,0000177f,333312,3e17e880,fc3f6880
52,000103ff,1666560,0f56fc00,3f56fc00
53,0001077f,13332480,9336f880,0ff2f880
54,0001177e,888832,037ee881,177ee881
55,0003037f,3333120,01fcfc80,05fcfc80
56,0003057f,19998720,199cfa80,fa1cfa80
57,00030777,26664960,295cf888,bbb47888
58,0003155f,39997440,199ceaa0,abb4eaa0
59,0003156f,39997440,859cea90,f0fc6a90
60,00035557,634880,3ffc2aa8,3ffc2aa8
61,0003555b,13332480,133caaa4,7770aaa4
62,0007133d,19998720,8378ecc2,8b78ecc2
63,00071357,63995904,8178eca8,a9b8eca8
64,0007333c,333312,1558ccc3,0ff0ccc3
65,00073356,13332480,2178cca9,3f48cca9
66,00000fff,17360,03fff000,0ffff000
67,000017ff,208320,e717e800,e7e7e800
68,000107ff,3333120,1f36f800,1ff2f800
69,0001177f,5332992,077ee880,7e7e6880
70,000303ff,416640,03fcfc00,0ffcfc00
71,000305ff,2499840,0f9cfa00,5f9cfa00
72,0003077f,19998720,355cf880,0ff4f880
73,0003157f,53329920,879cea80,ff0caa80
74,0003177d,6666240,cb7ce882,cb7ce882
75,0003177e,6666240,077ce881,bdd4e881
76,0003555f,6666240,333caaa0,bbb4aaa0
77,0003556f,19998720,0f3caa90,ff0caa90
78,00070777,4444160,21f8f888,77787888
79,0007133f,9999360,0778ecc0,3778ecc0
80,0007135f,79994880,8978eca0,f1f8aca0
81,0007137d,79994880,1978ec82,ff18cc82
82,0007333d,6666240,0778ccc2,3770ccc2
83,00073357,79994880,89b8cca8,cf98cca8
84,00073567,53329920,21f8ca98,fff08218
85,000f333c,27776,03f0ccc3,0ff0ccc3
86,000f3355,1666560,09f0ccaa,69f0ccaa
87,000f3356,4999680,41f0cca9,ff50cc09
88,00171b56,5332992,09e8e4a9,13c8e4ab
89,00001fff,69440,7777e000,7777e000
90,00010fff,277760,0ff6f000,9ff6f000
91,000117ff,3333120,177ee800,e77ee800
92,000307ff,4999680,1f5cf800,1ff4f800
93,000315ff,6666240,579cea00,3ffc6a00
94,0003177f,26664960,177ce880,3ffc6880
95,0003557f,13332480,af1caa80,ff0caa80
96,0003567f,13332480,15fca980,fcfc2980
97,0007077f,4444160,0ff8f880,0ff8f880
98,0007137f,79994880,1d78ec80,ff18cc80
99,00071777,53329920,e178e888,fff02888
100,0007177e,17776640,1778e881,7ee8e881
101,0007333f,3333120,3778ccc0,3778ccc0
102,0007335f,39997440,9978cca0,ff18cca0
103,00073377,19998720,2d78cc88,edb8cc88
104,0007337d,39997440,9978cc82,ff18cc82
105,0007356f,13332480,23f8ca90,fff04210
106,00073577,159989760,89f8ca88,fff04288
107,000f333d,555520,3770ccc2,3770ccc2
108,000f3357,19998720,29f0cca8,ff50cc28
109,000f3567,13332480,ac70ca98,fff08218
110,0017173d,13332480,25e8e8c2,bde8e842
111,00171b3d,39997440,1b68e4c2,d7c0e4c3
112,00171b57,106659840,a1e8e4a8,5788e4aa
113,00003fff,14880,0fffc000,ffffc000
114,00011fff,1111040,e77ee000,e77ee000
115,00030fff,416640,0ffcf000,3ffcf000
116,000317ff,9999360,c77ce800,3ffc6800
117,000355ff,1666560,ff3caa00,ff3caa00
118,000356ff,1666560,0ffca900,3ffca900
119,0003577f,13332480,0ffca880,3ffca880
120,000707ff,1666560,0ff8f800,1ff8f800
121,000713ff,9999360,3778ec00,fff0cc00
122,0007177f,53329920,6778e880,fff02880
123,0007337f,39997440,dd38cc80,ff18cc80
124,0007357f,79994880,53f8ca80,fff04280
125,00073777,53329920,a9f8c888,fff04888
126,0007377d,53329920,65f8c882,fff04882
127,000f1777,13332480,77706888,fff02888
128,000f177e,4444160,6770e881,fff02881
129,000f333f,277760,0ff0ccc0,3ff0ccc0
130,000f335f,9999360,99f0cca0,ff90cca0
131,000f337d,4999680,55f0cc82,ff50cc82
132,000f356f,3333120,53f0ca90,fff04210
133,000f3577,39997440,69f0ca88,fff04288
134,0017173f,19998720,17e8e8c0,7ee8e881
135,0017177e,6666240,1ee8e881,7ee8e881
136,00171b3f,19998720,17e8e4c0,cbe8e4c4
137,00171b5f,159989760,a3e8e4a0,bce8e4b0
138,00171b7d,79994880,8de8e482,ff88a582
139,00171f3d,159989760,c5e8e0c2,d7c8e0c3
140,00173d3d,13332480,e8e8c2c2,3de882c3
141,00173d5b,79994880,17e8c2a4,ff8882a5
142,011717bc,6666240,a4e8e843,7ee8e881
143,00007fff,1984,ffff8000,ffff8000
144,00013fff,238080,e77ec000,e77ec001
145,00031fff,1666560,3ffc6000,f3fc6001
146,000357ff,6666240,3ffca800,3ffca800
147,00070fff,277760,1ff8f000,fff0f000
148,000717ff,13332480,e7e8e800,fff02801
149,000733ff,4999680,7778cc00,fff0cc00
150,000735ff,9999360,1ff8ca00,fff04201
151,0007377f,79994880,1ff8c880,fff04880
152,00077777,4444160,8ff88888,fff00888
153,0007777b,13332480,1ff88884,fff08884
154,000f177f,13332480,e770e880,fff02880
155,000f337f,4999680,dd70cc80,ff50cc80
156,000f357f,19998720,f3f04a80,fff04280
157,000f3777,13332480,3ff04888,fff04888
158,000f377d,13332480,d770c882,fff04882
159,0017177f,13332480,67e8e880,7ee8e881
160,00171b7f,79994880,3de8e480,ff28a580
161,00171f3f,79994880,c7e8e0c0,dbe8e0d0
162,00171f77,159989760,7768e088,ff28f088
163,00171f7e,53329920,3ee8e081,7ee8e881
164,00173d3f,79994880,e5e8c2c0,e7e8c3c0
165,00173d5f,159989760,67e8c2a0,ff48c3a0
166,00173d7e,39997440,e7e88281,ff48c301
167,001f373d,13332480,d5e0c8c2,d7e0c8c3
168,001f3757,106659840,97e0c8a8,ff6048aa
169,0117177e,888832,1ee8e881,7ee8e881
170,011717bd,39997440,3ce8e842,bde8e842
171,01171bd7,63995904,d8e8e428,d8e8e428
172,01171bfc,39997440,d4e8e403,d4e8e403
173,0000ffff,62,ffff0000,ffff0000
174,00017fff,15872,e77e8000,ffff8000
175,00033fff,59520,3ffcc000,3ffcc000
176,00035fff,833280,3ffca000,f3fca001
177,00071fff,555520,fff06000,fff0f000
178,000737ff,9999360,fff04800,fff04801
179,0007777f,8888320,fff08880,fff08880
180,000f0fff,8680,3ff0f000,fff0f000
181,000f17ff,1666560,fff02800,fff02801
182,000f33ff,312480,3ff0cc00,fff0cc00
183,000f35ff,1249920,9ff0ca00,fff04201
184,000f377f,9999360,5ff0c880,fff04880
185,000f7777,555520,fff00888,fff00888
186,000f777b,1666560,3ff08884,fff08884
187,001717ff,833280,e7e8e800,e7e8e800
188,00171bff,4999680,c7e8e400,7ce8e401
189,00171f7f,53329920,7ee8e080,ff28f080
190,00173d7f,39997440,00173d3d,ff48c380
191,00173f3f,9999360,e7e8c0c0,ff6940c0
192,00173f5f,39997440,ff28c0a0,ff69c0a0
193,00173f7d,9999360,ff48c082,ff69c002
194,00173f7e,19998720,bde8c081,ff69c081
195,00177e7e,1666560,00037e7e,ff690181
196,001f1f77,13332480,77e0e088,ff20f088
197,001f373f,9999360,d7e0c8c0,dde0ccc0
198,001f375f,79994880,ff6048a0,ff60cca0
199,001f377d,39997440,7de0c882,ff60cc82
200,0117177f,444416,3ee8e880,7ee8e881
201,011717bf,19998720,3ee8e840,3ee8e840
202,011717fe,6666240,3ee8e801,7ee8e881
203,01171bdf,53329920,2ee8e420,1ee8e421
204,01171bfd,79994880,7ce8e402,7ce8e402
205,01171ff6,39997440,7ee8e001,00139ff6
206,01173ded,31997952,e6e8c212,e6e8c212
207,011f377c,1666560,f660c883,f660c883
208,011f37bc,1666560,f660c843,f660c843
209,011f37d6,5332992,aae0c829,d4e0c82b
210,033f566a,27776,3cc0a995,fcc0a995
~~~~~~~

</details>

<a id="src-round4-disperser-quad-audit-py"></a>

<details>
<summary>round4/disperser/quad_audit.py</summary>

<!-- master-source round4/disperser/quad_audit.py 7a7bf164646aa46f3bf4a33e91354be07172672e2214071c400931f7b0663b14 -->
~~~~~~~python
"""Exact small-arity audits of the Lean quadratic disperser and count-extractor definitions.

Quadratic systems use the canonical monomials 1, x_i, x_i*x_j in that order.
The exhaustive algorithm supports K >= n. Run --help for custom tables.
"""

import argparse
from itertools import combinations
import json
from math import comb


def evaluations(n):
    pairs = tuple(combinations(range(n), 2))
    return tuple(1 | (x << 1) | sum(
        1 << (1 + n + j) for j, (a, b) in enumerate(pairs)
        if (x >> a) & (x >> b) & 1
    ) for x in range(1 << n))


def make_basis(points, features, dimension):
    pivots = [0] * dimension
    for x in points:
        value = features[x]
        while value:
            i = value.bit_length() - 1
            if not pivots[i]:
                pivots[i] = value
                break
            value ^= pivots[i]
    return pivots


def in_span(value, pivots):
    while value:
        pivot = pivots[value.bit_length() - 1]
        if not pivot:
            return False
        value ^= pivot
    return True


def mask_equations(points, features, n, K):
    pivots = make_basis(points, features, 1 + n + comb(n, 2))
    equations = []
    for j in range(len(pivots)):
        if pivots[j]:
            continue
        mask = 1 << j
        for i, row in enumerate(pivots):
            if row and (mask & row).bit_count() % 2:
                mask ^= 1 << i
        equations.append(mask)
    while len(equations) > K:
        outside = {sum(((v & p).bit_count() % 2) << j for j, p in enumerate(equations))
                   for v in features}
        missing = next(a for a in range(1, 2 + len(features)) if a not in outside)
        i = missing.bit_length() - 1
        equations = [p ^ (equations[i] if (missing >> j) & 1 else 0)
                     for j, p in enumerate(equations) if j != i]
    verified = [x for x, v in enumerate(features)
                if all((v & p).bit_count() % 2 == 0 for p in equations)]
    assert verified == sorted(points)
    return equations


def largest_bad(n, table, minority, K):
    if K < n:
        raise ValueError("The exhaustive closure characterization used here requires K >= n.")
    features = evaluations(n)
    dim = 1 + n + comb(n, 2)
    colors = [tuple(x for x in range(1 << n) if (table >> x) & 1 == bit) for bit in (0, 1)]
    if minority < 0:
        raise ValueError("Minority must be nonnegative.")
    tested = 0
    for size in range(min(len(features), max(map(len, colors)) + minority), 0, -1):
        for majority in range(2):
            mainstream, rare = colors[majority], colors[1 - majority]
            for j in range(minority + 1):
                if not 0 <= size - j <= len(mainstream) or j > len(rare):
                    continue
                for exception in combinations(rare, j):
                    forbid = tuple(x for x in rare if x not in exception)
                    for major in combinations(mainstream, size - j):
                        tested += 1
                        pts = major + exception
                        pivots = make_basis(pts, features, dim)
                        if any(in_span(features[x], pivots) for x in forbid):
                            continue
                        closure = [x for x, v in enumerate(features) if in_span(v, pivots)]
                        assert len(closure) == size
                        equations = mask_equations(closure, features, n, K)
                        counts = [sum(((table >> x) & 1) == b for x in closure) for b in range(2)]
                        assert min(counts) <= minority and len(equations) <= K
                        return {"M": size, "minimum_s_for_all_varieties": size + 1,
                                "color_counts": counts, "equations_hex": [hex(p) for p in equations],
                                "point_mask_hex": hex(sum(1 << x for x in closure)),
                                "subsets_tested": tested}
    raise AssertionError("A single point is always a monochromatic quadratic variety.")


FIELDS = {3: 0b1011, 4: 0b10011, 5: 0b100101}


def gf_mul(a, b, modulus, n):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a >> n:
            a ^= modulus
    return result


def gf_pow(a, power, modulus, n):
    value = 1
    while power:
        if power & 1:
            value = gf_mul(value, a, modulus, n)
        a = gf_mul(a, a, modulus, n)
        power >>= 1
    return value


def trace(value, modulus, n):
    result = 0
    for _ in range(n):
        result ^= value
        value = gf_mul(value, value, modulus, n)
    assert result in (0, 1)
    return result


def field_table(n, name):
    modulus = FIELDS[n]
    result = 0
    for x in range(1 << n):
        if name == "inverse":
            y = gf_pow(x, (1 << n) - 2, modulus, n)
        elif name == "x7":
            y = gf_pow(x, 7, modulus, n)
        elif name == "x7_plus_ax3_plus_x":
            y = gf_pow(x, 7, modulus, n) ^ gf_mul(2, gf_pow(x, 3, modulus, n), modulus, n) ^ x
        else:
            raise ValueError(name)
        result |= trace(y, modulus, n) << x
    return result


def brute_three(features, n, table, j):
    """Independent closure lattice via arbitrary intersections of individual quadratic zero sets."""
    size = 1 << n
    everything = (1 << size) - 1
    systems = {everything}
    for mask in range(1 << (1 + n + comb(n, 2))):
        zeros = sum(1 << x for x, v in enumerate(features) if not (mask & v).bit_count() % 2)
        systems.update(zeros & v for v in tuple(systems))
    return max(a.bit_count() for a in systems if min((a & table).bit_count(),
               (a & (everything ^ table)).bit_count()) <= j)


def self_test():
    n = 3
    for table in (0, 1, 0x33, 0x69, 0x71, 0x96, 0xff):
        for j in (0, 1):
            got = largest_bad(n, table, j, n)
            assert got["M"] == brute_three(evaluations(n), n, table, j)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, help="Input arity. Defaults to 4 and 5 for field examples.")
    parser.add_argument("--table", type=lambda s: int(s, 0), help="Custom truth word. Bit x is f(x).")
    parser.add_argument("--candidate", choices=("inverse", "x7", "x7_plus_ax3_plus_x"))
    parser.add_argument("--minority", type=int, help="Largest allowed minority on a counterexample. Defaults to 0 and 1.")
    parser.add_argument("--K", type=int, help="Equation cap, at least n. Default is the Lean 3.05n cap.")
    args = parser.parse_args()
    self_test()
    if args.table is not None and args.n is None:
        parser.error("Supply --n with --table.")
    for n in ([args.n] if args.n is not None else [4, 5]):
        if n < 1 or (args.table is None and n not in FIELDS):
            parser.error("Use n=3,4,5 for built-in field examples; positive custom arities take --table.")
        if args.table is not None and not 0 <= args.table < (1 << (1 << n)):
            parser.error("Truth word does not fit the requested arity.")
        K = args.K if args.K is not None else (102 * n + 99) // 50
        names = ["custom"] if args.table is not None else ([args.candidate] if args.candidate else
                ["inverse", "x7", "x7_plus_ax3_plus_x"])
        for name in names:
            table = args.table if name == "custom" else field_table(n, name)
            for j in ([args.minority] if args.minority is not None else [0, 1]):
                result = largest_bad(n, table, j, K)
                print(json.dumps({"n": n, "K": K, "name": name, "table_hex": hex(table),
                                  "b": j + 1, **result}), flush=True)


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round4-record-attempt-potentialbounds-lean"></a>

<details>
<summary>round4/record_attempt/PotentialBounds.lean</summary>

<!-- master-source round4/record_attempt/PotentialBounds.lean 094fd567b5a5ba6946b1bd1a52eb284117afc049d44bd9934939d4fd74a7ec9d -->
~~~~~~~lean
import Std.Tactic

/-! Arithmetic of the reported case estimates in both versions of ECCC TR26-260.
    A positive integer gate weight permits all rational weights after rescaling.
    These lemmas concern the estimates and do not postulate a gate rewrite. -/
namespace McspLean.PotentialBounds

/-- I has weight u, a pair has weight p, and a gate has weight w.
The two inequalities are the published creation and release estimates. -/
theorem revised_cap (w u p c : Int)
    (hcreate : c ≤ 2*w + 2*u - p) (hrelease : u ≤ 2*w + p) :
    c - u ≤ 4*w := by omega

/-- In the first version, h is the discount on an unpaired degree-one
parameter. The rows come from Cases 3, 8 (two parents of degree two and
k=1, k₁=0), and 10, respectively. -/
theorem first_version_cap (w u p h c : Int)
    (hrelease : u ≤ 2*w + p) (hchild : c ≤ 3*w + u + h)
    (hpair : c ≤ 2*w + 2*u - h - p) : 2*(c-u) ≤ 7*w := by omega

/-- The listed gate weights attain all binding estimates in the two caps. -/
theorem optimal_binding_rows :
    (10 : Int) = 2*1 + 2*6 - 4 ∧ (6 : Int) = 2*1 + 4 ∧
    (7 : Int) = 2*2 + 3 ∧ (14 : Int) = 3*2 + 7 + 1 ∧
    (14 : Int) = 2*2 + 2*7 - 1 - 3 := by decide

structure Stage where
  active : Int
  potential : Int

def stepSlack (x y : Stage) : Int :=
  x.potential - y.potential - 10*(x.active - y.active)

def lastStage (x : Stage) : List Stage → Stage
  | [] => x
  | y :: ys => lastStage y ys

def totalSlack (x : Stage) : List Stage → Int
  | [] => 0
  | y :: ys => stepSlack x y + totalSlack y ys

theorem slack_telescopes (x : Stage) (xs : List Stage) :
    totalSlack x xs =
      x.potential - (lastStage x xs).potential - 10*(x.active - (lastStage x xs).active) := by
  induction xs generalizing x with
  | nil => simp [totalSlack, lastStage]
  | cons y ys ih =>
    simp only [totalSlack, lastStage, stepSlack, ih y]
    omega

/-- Exact accounting along any trace starting at potential gates + 6*used.
On a correct complete disperser trace the terms beyond the leading bound
are nonnegative under the paper's step and stopping hypotheses. -/
theorem surplus_identity (n d gates used : Int) (xs : List Stage) :
    let start : Stage := ⟨n, gates + 6*used⟩
    let finish := lastStage start xs
    gates = 4*n - 10*d + 6*(n-used) + 10*(d-finish.active)
      + finish.potential + totalSlack start xs := by
  dsimp only
  rw [slack_telescopes]
  dsimp only
  omega

end McspLean.PotentialBounds
~~~~~~~

</details>

<a id="src-round4-record-attempt-check-masked-tight-py"></a>

<details>
<summary>round4/record_attempt/check_masked_tight.py</summary>

<!-- master-source round4/record_attempt/check_masked_tight.py 4c67fb260e14e84d0a635ba469cc6db327a96c399cf5122f85e9ada2cdc47381 -->
~~~~~~~python
"""Check the wire-masking construction with exhaustive promise semantics."""

from check_tight_circuit import Circuit


AND, XOR = 0b1000, 0b0110


def zero_based(inputs, gates, output):
    """Compile arbitrary binary operations to AND/XOR on zero-at-zero wires."""
    rep = {x: (x, 0) for x in inputs}
    emitted = {}

    def make(op, l, r):
        if l == r:
            return l if op == "and" else "0"
        if "0" in (l, r):
            return "0" if op == "and" else r if l == "0" else l
        name = f"w{len(emitted)}"
        emitted[name] = (op, l, r)
        return name

    for name, (fn, l, r) in gates.items():
        l, cl = rep[l]
        r, cr = rep[r]
        def val(x, y):
            return fn >> (2 * (x ^ cl) + (y ^ cr)) & 1
        c = val(0, 0)
        acc = "0"
        if val(1, 0) ^ c:
            acc = make("xor", acc, l)
        if val(0, 1) ^ c:
            acc = make("xor", acc, r)
        if val(1, 1) ^ val(1, 0) ^ val(0, 1) ^ c:
            acc = make("xor", acc, make("and", l, r))
        rep[name] = acc, c
    out, c = rep[output]
    needed = {out}
    for n, (_, l, r) in reversed(emitted.items()):
        if n in needed:
            needed.update((l, r))
    return ([x for x in inputs if x in needed], {k: v for k, v in emitted.items() if k in needed},
            out, c)


def mask_core(k, inputs, logic, output):
    inputs, gates, out, complement = zero_based(inputs, logic, output)
    assert out != "0"
    c = Circuit(k)
    all_wires = inputs + list(gates)
    seed_count = 1 + (len(all_wires) - 1).bit_length()
    seeds = [f"seed{i}" for i in range(seed_count)]
    c.parameters += seeds
    forms = {}

    def gate(op, l, r):
        name = f"z{len(c.gates)}"
        c.gates[name] = (op, l, r)
        return name

    def mask(bits):
        assert bits
        if bits not in forms:
            terms = [s for i, s in enumerate(seeds) if (bits >> i) & 1]
            acc = terms[0]
            for t in terms[1:]:
                acc = gate("xor", acc, t)
            forms[bits] = acc
        return forms[bits]

    for z in seeds:
        c.output = gate("xor", c.output, z)
        c.output = gate("xor", c.output, z)
    labels = {v: (j << 1) | 1 for j, v in enumerate(all_wires)}
    ph = {x: gate("xor", x, mask(labels[x])) for x in inputs}
    for n, (op, l, r) in gates.items():
        p, q = ph[l], ph[r]
        a, b, t = labels[l], labels[r], labels[n]
        assert len({a, b, t}) == 3 and a ^ b ^ t != 0
        if op == "xor":
            ph[n] = gate("xor", gate("xor", p, q), mask(a ^ b ^ t))
        else:
            ma, mb, acc = mask(a), mask(b), mask(t)
            for left, right in ((p, q), (p, mb), (q, ma), (ma, mb)):
                acc = gate("xor", acc, gate("and", left, right))
            ph[n] = acc
    c.output = gate("xor", c.output, ph[out])
    c.output = gate("xor", c.output, mask(labels[out]))
    return c, complement


def check(k, inputs, gates, out, guarded_d=None):
    c, complement = mask_core(k, inputs, gates, out)
    assert not c.d1_candidates()
    n = len(c.parameters)
    vals, full = c.values()
    originals = list(c.parameters)
    original = vals[c.output]
    ref = dict(vals)
    for tag, (op, l, r) in gates.items():
        result = 0
        for lo in (0, 1):
            for hi in (0, 1):
                if op >> (2 * lo + hi) & 1:
                    result |= (ref[l] if lo else ~ref[l]) & (ref[r] if hi else ~ref[r])
        ref[tag] = result & full
    target = ref[out] ^ (full if complement else 0) ^ (vals["t"] & vals["u"])
    for i in range(k):
        target ^= vals[f"x{i}"] & vals[f"y{i}"]
    assert original == target
    size = len(c.gates)
    c.prepare()
    count4 = count1 = 0
    for i in range(k):
        before = c.counters()
        assert guarded_d is None or before[3] > guarded_d
        c.create_pair(i)
        c.check_output(original, originals)
        mid = c.counters()
        assert tuple(b-a for a,b in zip(before,mid)) == (0,-2,1,-1,-2,-10)
        count4 += 1
        if guarded_d is not None and mid[3] <= guarded_d:
            assert i == k - 1
            break
        c.resolve_pair(i)
        c.check_output(original, originals)
        after = c.counters()
        assert tuple(b-a for a,b in zip(mid,after)) == (-1,-2,-1,0,1,0)
        count1 += 1
    print(f"masked k={k}, n={n}, s0={size}, dimension guard={guarded_d}, "
          f"creations={count4}, resolutions={count1}, complement={complement}")
    return n


if __name__ == "__main__":
    # This is majority on a0,a1,b0.  The logical signal a1+b0 becomes
    # identically zero on the final x=0 slice.  The separate six-input audit
    # certifies dimension four before the independent mask seeds are added.
    inputs = ["a0", "a1", "b0"]
    majority = {"same": (XOR,"a1","b0"), "dup": (AND,"same","same"),
                "noop": (XOR,"a0","a0"), "left": (AND,"a0","dup"),
                "right": (AND,"a1","b0"), "ans": (XOR,"left","right"),
                "last": (XOR,"ans","noop")}
    tmp, _ = mask_core(2,inputs,majority,"last")
    check(2, inputs, majority, "last", 4 + len(tmp.parameters) - 6)
    # Covers NAND, output complementation, binary fan-out, and repeated operands.
    second = {"n": (0b0111,"a0","b0"), "t": (0b1011,"a1","n"),
              "r": (XOR,"n","t"), "s": (0b0111,"r","t")}
    check(3, inputs, second, "s")
~~~~~~~

</details>

<a id="src-round4-record-attempt-check-measure-rows-py"></a>

<details>
<summary>round4/record_attempt/check_measure_rows.py</summary>

<!-- master-source round4/record_attempt/check_measure_rows.py 27ee38a873803043294cd56053b5f792bf86cecf52874e7f68acdefa65ab3243 -->
~~~~~~~python
"""Exact certificates for the binding inequalities of ECCC TR26-260, versions 0 and 1."""

from argparse import ArgumentParser
from fractions import Fraction as F


def revised(creation, release):
    # Choose u large enough to satisfy both versions of Case 5.
    used = max(release, creation + 3 * release - 2, F(0))
    pair = used - release
    drop = used + creation + release
    margins = {
        "1a": pair, "1b and 3": release + pair - used,
        "2": 1 + pair, "4": creation + 2 * used - pair - drop,
        "5 (one pair)": 2 + pair + used - drop,
        "5 (two pairs)": 2 + 2 * pair - drop,
    }
    assert min(margins.values()) >= 0
    # Sum the two binding rows to eliminate p and one u.
    assert margins["1b and 3"] + margins["4"] == creation + release - (drop - used) == 0
    print(f"Revised case estimates: creation={creation}, release={release}, coefficient={drop-used}.")
    print(f"  gate=1, used={used}, pair={pair}, drop={drop}; nonnegative row margins={margins}.")


def original():
    used, pair, isolated_discount, drop = F(7, 2), F(3, 2), F(1, 2), F(7)
    margins = [
        2 + pair - used,                         # Case 3, release
        3 + used + isolated_discount - drop,    # Case 8, one ordinary child
        2 + 2 * used - isolated_discount - pair - drop,  # Case 10, bottleneck
    ]
    # The three binding margins sum to 7 - 2*(drop-used) for arbitrary weights.
    assert sum(margins) == 7 - 2*(drop-used) == 0 and min(margins) >= 0
    print(f"Original cases 3/8/10: coefficient={drop-used}, individual margins={margins}.")


def branch_counts():
    leaves = [1, 1, 1]
    for b in range(3, 101):
        leaves.append(leaves[b-2] + leaves[b-3])
        assert leaves[b] <= 2 ** (b // 2)
    print("Disjoint-flat recurrence L(B), for B=0,5,10,20,50,100:",
          [leaves[b] for b in [0, 5, 10, 20, 50, 100]])


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--creation", type=F, default=F(2), help="Hypothetical Case 4 gate saving")
    p.add_argument("--release", type=F, default=F(2), help="Gate saving guaranteed in both release cases")
    args = p.parse_args()
    if min(args.creation, args.release) < 0:
        p.error("Gate savings must be nonnegative.")
    original()
    revised(args.creation, args.release)
    branch_counts()
~~~~~~~

</details>

<a id="src-round4-record-attempt-check-tight-circuit-py"></a>

<details>
<summary>round4/record_attempt/check_tight_circuit.py</summary>

<!-- master-source round4/record_attempt/check_tight_circuit.py 846e430502170b0d059e7aeef4367507b3210485b2bb5db637126b12512547b2 -->
~~~~~~~python
"""Simulate tight Mishra--Santhanam steps and exhaust the finite D1 promise tests."""

from itertools import combinations


class Circuit:
    def __init__(self, k, bundles=()):
        self.k = k
        self.parameters = ["t", "u"] + [p for i in range(k) for p in (f"x{i}", f"y{i}")]
        self.equations = {}
        self.gates = {}
        self.pair = None

        # A plain XOR-gate realization of the later affine system.
        for i in range(k):
            self.gates[f"a{i}"] = ("xor", f"x{i}", f"y{i}")
            self.gates[f"b{i}"] = ("xor", f"x{i}", f"y{(i + 1) % k}")
        for i in range(k):
            self.gates[f"g{i}"] = ("and", f"x{i}", f"y{i}")
            self.gates[f"h{i}"] = ("xor", f"g{i}", f"b{i}")
        self.gates["anchor"] = ("and", "t", "u")
        terms = [p for i in range(k) for p in (f"a{i}", f"h{i}")]
        for j, bundle in enumerate(bundles):
            factors = []
            for h, form in enumerate(bundle):
                # form is ordered with distinct final y labels in the first two slots.
                prev = form[0]
                for l, v in enumerate(form[1:]):
                    name = f"L{j}_{h}_{l}"
                    self.gates[name] = ("xor", prev, v)
                    prev = name
                factors.append(prev)
            prev = factors[0]
            for l, v in enumerate(factors[1:]):
                name = f"M{j}_{l}"
                self.gates[name] = ("and", prev, v)
                prev = name
            terms.append(prev)
        self.output = "anchor"
        for j, term in enumerate(terms):
            name = f"r{j}"
            self.gates[name] = ("xor", self.output, term)
            self.output = name

    def prepare(self):
        for name, (op, left, right) in list(self.gates.items()):
            if op == "xor" and left not in self.gates and right not in self.gates:
                self.equations[name] = (left, right)
                del self.gates[name]

    def children(self):
        children = {x: set() for x in self.parameters + list(self.gates) + list(self.equations)}
        for lhs, rhs in self.equations.items():
            for x in (lhs,) + rhs:
                if x != "0":
                    children[x].add(("eq", lhs))
        for name, (_, l, r) in self.gates.items():
            for x in {l, r} - {"0"}:
                children[x].add(("gate", name))
        return children

    def counters(self):
        children = self.children()
        m = len(self.parameters)
        s = len(self.gates) + len(self.equations)
        q = int(self.pair is not None)
        used = sum(bool(children[x]) and x not in (self.pair or ()) for x in self.parameters)
        return m, s, q, m - q, used, s + 4 * q + 6 * used

    def values(self):
        # One truth bit per remaining parameter assignment.
        count = 1 << len(self.parameters)
        full = (1 << count) - 1
        values = {"0": 0}
        for j, name in enumerate(self.parameters):
            step = 1 << j
            block = ((1 << step) - 1) << step
            values[name] = block * (full // ((1 << (2 * step)) - 1))
        for name, (l, r) in self.equations.items():
            values[name] = values[l] ^ values[r]
        for name, (op, l, r) in self.gates.items():
            values[name] = (values[l] ^ values[r]) if op == "xor" else (values[l] & values[r])
        if self.pair:
            x, y = self.pair
            full &= ~(values[x] & values[y])
        return values, full

    def d1_candidates(self):
        values, full = self.values()
        bad = set()
        for name, (_, l, r) in self.gates.items():
            v = values[name] & full
            for z in (0, values[l], values[r]):
                if v == z & full or v == ~z & full:
                    bad.add(name)
                    break
        return bad

    def check_normal(self):
        assert not self.d1_candidates()
        assert self.gates[self.output][0] == "xor"
        children = self.children()
        for name in self.gates:
            assert name == self.output or children[name]  # D2
        for lhs, (l, r) in self.equations.items():
            assert len({lhs, l, r} - {"0"}) == 3  # D3
            assert len(children[lhs]) >= 2
        for x in self.parameters:
            if x not in (self.pair or ()) and len(children[x]) == 1:
                assert next(iter(children[x]))[0] == "gate"  # D4
        for op, l, r in self.gates.values():
            assert op == "and" or l in self.gates or r in self.gates
        assert all(children[x] for x in self.parameters)

    def reroute(self, old, new):
        def sub(v):
            return new if v == old else v
        for name, (l, r) in list(self.equations.items()):
            self.equations[name] = (sub(l), sub(r))
        for name, (op, l, r) in list(self.gates.items()):
            self.gates[name] = op, sub(l), sub(r)

    def create_pair(self, i):
        self.check_normal()
        g, h = f"g{i}", f"h{i}"
        x, y = f"x{i}", f"y{i}"
        assert self.pair is None and next(iter(self.gates)) == g
        assert self.children()[x] == {("gate", g), ("eq", f"a{i}"), ("eq", f"b{i}")}
        self.pair = (x, y)
        assert self.d1_candidates() == {g, h}
        del self.gates[g]
        self.reroute(g, "0")
        del self.gates[h]
        self.reroute(h, f"b{i}")
        self.check_normal()

    def resolve_pair(self, i):
        x, y = self.pair
        assert self.children()[x] == {("eq", f"a{i}"), ("eq", f"b{i}")}
        self.parameters.remove(x)
        self.reroute(x, "0")
        self.pair = None
        assert not self.d1_candidates()
        for name in (f"a{i}", f"b{i}"):
            l, r = self.equations.pop(name)
            assert l == "0" and r in (y, f"y{(i + 1) % self.k}")
            self.reroute(name, r)
        self.check_normal()

    def check_output(self, original, source_parameters):
        values, full = self.values()
        # All resolved x's have value zero in the original circuit.
        loc = [(i, self.parameters.index(p)) for i, p in enumerate(source_parameters)
               if p in self.parameters]
        for row in range(1 << len(self.parameters)):
            if (full >> row) & 1:
                point = sum(((row >> j) & 1) << i for i, j in loc)
                assert ((values[self.output] >> row) & 1) == ((original >> point) & 1)


def check_path(k, bundles=(), stop_dim=None):
    c = Circuit(k, bundles)
    initial, full = c.values()
    original = initial[c.output]
    source_parameters = list(c.parameters)
    if not bundles:
        predicted = initial["t"] & initial["u"]
        for i in range(k):
            predicted ^= initial[f"x{i}"] & initial[f"y{i}"]
        assert original == predicted and len(c.gates) == 6 * k + 1
    c.prepare()
    n = len(c.parameters)
    d = k + 2 if stop_dim is None else stop_dim
    complete = creations = 0
    for i in range(k):
        before = c.counters()
        assert before[3] > d
        c.create_pair(i)
        c.check_output(original, source_parameters)
        mid = c.counters()
        assert tuple(b-a for a, b in zip(before, mid)) == (0, -2, 1, -1, -2, -10)
        creations += 1
        if mid[3] <= d:
            assert i == k - 1 and mid[3] == d
            break
        c.resolve_pair(i)
        c.check_output(original, source_parameters)
        after = c.counters()
        assert tuple(b-a for a, b in zip(mid, after)) == (-1, -2, -1, 0, 1, 0)
        complete += 1
    print(f"n={n}, bundles={len(bundles)}, s0={6*k+1 if not bundles else len(initial)-n-1}, "
          f"d={d}, tight creations={creations}, full cycles={complete}, final a={c.counters()[3]}")
    return original


def all_small_flats(n, d, word):
    """Exhaust every affine d-flat via reduced row-echelon generators and shifts."""
    count = 0
    for pivots in combinations(range(n), d):
        free = [i for i in range(n) if i not in pivots]
        slots = [(i, j) for i, p in enumerate(pivots) for j in free if j > p]
        for mask in range(1 << len(slots)):
            basis = [1 << p for p in pivots]
            for l, (i, j) in enumerate(slots):
                if (mask >> l) & 1:
                    basis[i] ^= 1 << j
            linear = [0]
            for row in basis:
                linear += [a ^ row for a in linear]
            for sm in range(1 << len(free)):
                shift = sum(((sm >> h) & 1) << j for h, j in enumerate(free))
                val = (word >> shift) & 1
                assert any(((word >> (p ^ shift)) & 1) != val for p in linear)
                count += 1
    print(f"n={n}: all {count} affine {d}-flats verified nonconstant")


if __name__ == "__main__":
    for k in range(1, 6):
        word = check_path(k)
        if k < 3:
            all_small_flats(2*k+2, k+2, word)
    # Finite normalization test for two products of rank-three projected forms.
    # The chosen small bundle is a test of the circuit, not a disperser certificate.
    sample = [
        [("a0", "a1", "b1"), ("a1", "b2"), ("b1", "a0")],
        [("a2", "b2", "a0"), ("a0", "a3"), ("b1", "a1")],
    ]
    check_path(4, sample, stop_dim=1)
    # On the three quotient coordinates this is Boolean majority.
    majority = [[("a0",), ("a1",)], [("a0", "a1"), ("b0",)]]
    h = sum((x.bit_count() >= 2) << x for x in range(8))
    all_small_flats(3, 2, h)
    word = check_path(2, majority, stop_dim=4)
    assert word == 0x8877777787787878
    all_small_flats(6, 4, word)
~~~~~~~

</details>
