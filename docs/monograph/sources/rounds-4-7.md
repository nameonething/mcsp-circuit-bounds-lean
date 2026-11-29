[Contents](../README.md) · [Verification ledger](../verification.md) · [All source pages](../README.md#embedded-sources-and-certificates)

# Embedded sources: Rounds 4 to 7

**`round4/`**

- [`round4/disperser/check_five_bit_optima.py`](#src-round4-disperser-check-five-bit-optima-py)
- [`round4/disperser/check_five_bit_symmetry.py`](#src-round4-disperser-check-five-bit-symmetry-py)
- [`round4/disperser/five_bit_langevin_certificates.csv`](#src-round4-disperser-five-bit-langevin-certificates-csv)
- [`round4/disperser/five_bit_orbit_certificates.csv`](#src-round4-disperser-five-bit-orbit-certificates-csv)
- [`round4/disperser/quad_audit.py`](#src-round4-disperser-quad-audit-py)
- [`round4/record_attempt/PotentialBounds.lean`](#src-round4-record-attempt-potentialbounds-lean)
- [`round4/record_attempt/check_masked_tight.py`](#src-round4-record-attempt-check-masked-tight-py)
- [`round4/record_attempt/check_measure_rows.py`](#src-round4-record-attempt-check-measure-rows-py)
- [`round4/record_attempt/check_tight_circuit.py`](#src-round4-record-attempt-check-tight-circuit-py)

**`round5/`**

- [`round5/excess/check_one_excess.py`](#src-round5-excess-check-one-excess-py)
- [`round5/native/b2_range.py`](#src-round5-native-b2-range-py)
- [`round5/native/fixed_mask.py`](#src-round5-native-fixed-mask-py)
- [`round5/native/one_seed_bit.py`](#src-round5-native-one-seed-bit-py)
- [`round5/native/pad_mcsp.py`](#src-round5-native-pad-mcsp-py)
- [`round5/native/tagged_range.py`](#src-round5-native-tagged-range-py)
- [`round5/records/AnchorRecovery.lean`](#src-round5-records-anchorrecovery-lean)
- [`round5/rigidity/check_code_rigidity.py`](#src-round5-rigidity-check-code-rigidity-py)

**`round6/`**

- [`round6/algebra/CutoffAlgebra.audit.txt`](#src-round6-algebra-cutoffalgebra-audit-txt)
- [`round6/algebra/CutoffAlgebra.lean`](#src-round6-algebra-cutoffalgebra-lean)
- [`round6/canonical/canonical_orbit.py`](#src-round6-canonical-canonical-orbit-py)
- [`round6/canonical/check_canonical_orbit.py`](#src-round6-canonical-check-canonical-orbit-py)

**`round7/`**

- [`round7/capacity/check_capacity.py`](#src-round7-capacity-check-capacity-py)
- [`round7/quadratic/check_quadratic.py`](#src-round7-quadratic-check-quadratic-py)
- [`round7/quadratic/quad_counterexample_cnf.py`](#src-round7-quadratic-quad-counterexample-cnf-py)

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

<a id="src-round5-excess-check-one-excess-py"></a>

<details>
<summary>round5/excess/check_one_excess.py</summary>

<!-- master-source round5/excess/check_one_excess.py 15efd1424bb3e7d833009cb40acb14abc85edf98f5d223a2469c1d2f41f97d9f -->
~~~~~~~python
"""Decide whether a scalar full-B2 table on p essential inputs costs at most p gates."""

from __future__ import annotations

import argparse
import importlib.util
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from random import Random


def full(n: int) -> int:
    return (1 << (1 << n)) - 1


def unsigned(word: int, mask: int) -> int:
    """Choose the representative whose row-zero bit is zero."""
    return word ^ mask if word & 1 else word


@lru_cache(maxsize=16384)
def offsets(group: int) -> tuple[int, ...]:
    """Scatter compact row numbers into the indicated variable positions."""
    if not group:
        return (0,)
    high = 1 << (group.bit_length() - 1)
    lower = offsets(group ^ high)
    return lower + tuple(row | high for row in lower)


@lru_cache(maxsize=32768)
def lift(n: int, group: int, column: int) -> int:
    word = 0
    for i, row in enumerate(offsets(group)):
        if column & (1 << i):
            word |= 1 << row
    for i in range(n):
        if not group & (1 << i):
            word |= word << (1 << i)
    return word


def restrict(word: int, rows: tuple[int, ...], outside: int = 0) -> int:
    result = 0
    for i, row in enumerate(rows):
        result |= ((word >> (row | outside)) & 1) << i
    return result


@lru_cache(maxsize=65536)
def essential(n: int, word: int) -> int:
    mask = full(n)
    variables = 0
    for i in range(n):
        coordinate = lift(n, 1 << i, 2)
        if (word ^ (word >> (1 << i))) & (mask ^ coordinate):
            variables |= 1 << i
    return variables


@lru_cache(maxsize=65536)
def columns(n: int, word: int, group: int) -> tuple[int, ...]:
    """Return up to three nonconstant restriction classes, modulo complement."""
    local_mask = full(group.bit_count())
    local_rows = offsets(group)
    seen = set()
    for outside in offsets(((1 << n) - 1) ^ group):
        column = unsigned(restrict(word, local_rows, outside), local_mask)
        if column:
            seen.add(column)
            if len(seen) == 3:
                break
    return tuple(sorted(seen))


def essential_gate_outputs(a: int, b: int, mask: int) -> tuple[int, ...]:
    """Represent the ten genuine binary operations modulo output inversion."""
    return (a & b, a & (mask ^ b), (mask ^ a) & b, a | b, a ^ b)


def subgroups(group: int):
    sub = group
    while True:
        yield sub
        if sub == 0:
            return
        sub = (sub - 1) & group


@lru_cache(maxsize=65536)
def read_once(n: int, word: int) -> bool:
    """Test read-once composition by both sides of each binary variable split."""
    mask = full(n)
    if word & 1:
        return read_once(n, word ^ mask)
    all_vars = (1 << n) - 1
    used = essential(n, word)
    if used != all_vars:
        return read_once(used.bit_count(), restrict(word, offsets(used)))
    if n <= 1:
        return True
    for left in subgroups(all_vars):
        right = left ^ all_vars
        if not left or not right or left > right:
            continue
        first = columns(n, word, left)
        second = columns(n, word, right)
        if len(first) != 1 or len(second) != 1:
            continue
        a, b = first[0], second[0]
        if word in essential_gate_outputs(lift(n, left, a), lift(n, right, b), mask):
            # Both factors are signed restrictions of this table. Any read-once
            # realization stays read-once under restriction, so this first
            # valid decomposition decides the question in both directions.
            return read_once(left.bit_count(), a) and read_once(right.bit_count(), b)
    return False


@lru_cache(maxsize=32768)
def port_pairs(arity: int, observed: tuple[int, ...]) -> tuple[tuple[int, int, int], ...]:
    """Enumerate read-once two-slice tables, with one external bit as the last input."""
    if len(observed) > 2:
        return ()
    mask = full(arity)
    choices = (0, mask) + tuple(x for col in observed for x in (col, col ^ mask))
    candidates = []
    privates = (1 << arity) - 1
    for lo in choices:
        if lo & 1:
            continue  # An output inversion is absorbed at the next gate or the final output.
        for hi in choices:
            word = lo | (hi << (1 << arity))
            variables = essential(arity + 1, word)
            if (variables & privates) != privates or not read_once(arity + 1, word):
                continue
            cost = max(0, variables.bit_count() - 1)
            candidates.append((lo, hi, cost))
    return tuple(candidates)


def multiplex(port: int, lo: int, hi: int) -> int:
    return lo ^ (port & (lo ^ hi))


@lru_cache(maxsize=65536)
def minimum_through_one_excess(n: int, word: int) -> int | None:
    """Return the exact minimum when it is at most the essential arity, else None."""
    if n < 0 or word < 0:
        raise ValueError("Expected an n-input table with row r stored in bit r.")
    if word == 0:
        return 0
    if word.bit_length() > 1 << n:
        raise ValueError("Expected an n-input table with row r stored in bit r.")
    mask = full(n)
    if word & 1:
        return minimum_through_one_excess(n, word ^ mask)
    all_vars = (1 << n) - 1
    used = essential(n, word)
    if used != all_vars:
        return minimum_through_one_excess(used.bit_count(), restrict(word, offsets(used)))
    if read_once(n, word):
        return max(0, n - 1)

    # From here every input is essential and a successful circuit costs exactly n.
    @lru_cache(maxsize=None)
    def modules(group: int) -> tuple[tuple[int, int, int], ...]:
        return tuple((lift(n, group, lo), lift(n, group, hi), cost)
                     for lo, hi, cost in port_pairs(group.bit_count(), columns(n, word, group)))

    @lru_cache(maxsize=None)
    def evaluated(group: int, shared: int) -> tuple[tuple[int, int], ...]:
        return tuple((multiplex(shared, lo, hi), cost) for lo, hi, cost in modules(group))

    for source in range(1, all_vars + 1):
        source_columns = columns(n, word, source)
        if len(source_columns) != 1 or not read_once(source.bit_count(), source_columns[0]):
            continue
        shared = lift(n, source, source_columns[0])
        source_cost = source.bit_count() - 1
        remaining = all_vars ^ source
        for outer in subgroups(remaining):
            outer_modules = modules(outer)
            if not outer_modules:
                continue
            branch_vars = remaining ^ outer
            for left in subgroups(branch_vars):
                right = branch_vars ^ left
                if left > right:
                    continue
                for left_word, left_cost in evaluated(left, shared):
                    for right_word, right_cost in evaluated(right, shared):
                        # A degenerate reunion removes one branch or the shared fan-out,
                        # yielding a read-once function already tested above.
                        cost = source_cost + left_cost + right_cost + 1
                        for middle in essential_gate_outputs(left_word, right_word, mask):
                            for sign in (0, mask):
                                value = middle ^ sign
                                for lo, hi, outer_cost in outer_modules:
                                    if cost + outer_cost <= n and unsigned(
                                            multiplex(value, lo, hi), mask) == word:
                                        return n
    return None


def load_oracle():
    path = Path(__file__).resolve().parents[1] / "rigidity" / "check_code_rigidity.py"
    spec = importlib.util.spec_from_file_location("independent_gate_enumeration", path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.gate_budget_tables


def four_bit_orbits():
    """Partition all four-input tables by signed input permutations and output polarity."""
    transforms = []
    for order in permutations(range(4)):
        for signs in range(16):
            transforms.append(tuple(1 << (signs ^ sum(
                ((x >> i) & 1) << order[i] for i in range(4))) for x in range(16)))
    unseen = set(range(65536))
    while unseen:
        representative = min(unseen)
        points = [i for i in range(16) if representative & (1 << i)]
        orbit = {sum(transform[i] for i in points) for transform in transforms}
        orbit.update(x ^ 65535 for x in tuple(orbit))
        unseen.difference_update(orbit)
        yield representative, orbit


def check_examples() -> None:
    oracle = load_oracle()
    for n in range(4):
        optimum = {}
        for gates in range(n + 1):
            for word in oracle(n, gates):
                optimum.setdefault(word, gates)
        for word in range(1 << (1 << n)):
            bound = essential(n, word).bit_count()
            expected = optimum.get(word)
            if expected is not None and expected > bound:
                expected = None
            assert minimum_through_one_excess(n, word) == expected, (n, word, expected)
        print(f"All {1 << (1 << n)} tables at displayed arity {n} match the exhaustive oracle.")

    optimum = {}
    for gates in range(5):
        for word in oracle(4, gates):
            optimum.setdefault(word, gates)
    rng = Random(2207)
    classes = calls = covered = accepted = 0
    for representative, orbit in four_bit_orbits():
        bound = essential(4, representative).bit_count()
        expected = optimum.get(representative)
        if expected is not None and expected > bound:
            expected = None
        # Check the oracle's optimum at every orbit point. Exercise the actual
        # decoder on its representative and several transformed truth words.
        assert all(optimum.get(x) == optimum.get(representative) for x in orbit)
        sample = {representative, representative ^ 65535,
                  *rng.sample(sorted(orbit), min(7, len(orbit)))}
        for word in sample:
            assert minimum_through_one_excess(4, word) == expected, (hex(word), expected)
        classes += 1
        calls += len(sample)
        covered += len(orbit)
        accepted += len(orbit) if expected is not None else 0
    assert classes == 222 and covered == 65536
    print(f"Four inputs: {calls:,} direct checks across all {classes} NPN classes "
          f"covering {covered:,} tables; {accepted:,} meet their essential-arity budget.")

    # Fixed extra variables in nonconsecutive positions. Also exercise constants.
    for base in range(256):
        padded = lift(7, 0b1010010, base)
        assert minimum_through_one_excess(7, padded) == minimum_through_one_excess(3, base)
    assert minimum_through_one_excess(7, 0) == minimum_through_one_excess(7, full(7)) == 0
    print("All 256 three-bit functions survived nonconsecutive padding to seven inputs.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arity", type=int, nargs="?")
    parser.add_argument("table", nargs="?", help="integer such as 0x6996, with row 0 in bit 0")
    args = parser.parse_args()
    if args.arity is None and args.table is None:
        check_examples()
    elif args.arity is None or args.table is None:
        parser.error("Supply both the input arity and the packed truth table.")
    else:
        word = int(args.table, 0)
        score = minimum_through_one_excess(args.arity, word)
        print(score if score is not None else "above essential arity")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round5-native-b2-range-py"></a>

<details>
<summary>round5/native/b2_range.py</summary>

<!-- master-source round5/native/b2_range.py c3b3380cac35a937da9ef7119c0f3723e04a78f5bf99ddc5e5b6e8d35c3bf1af -->
~~~~~~~python
"""Direct full-B2 truth-table generator. Run without arguments for regression checks."""

from __future__ import annotations

import argparse
import itertools
from dataclasses import dataclass
from functools import lru_cache
from random import Random


@dataclass(frozen=True)
class Circuit:
    gates: tuple[tuple[int, int, int], ...]  # (four operation bits, left, right)
    output: int | None  # None denotes the constant-zero output before polarity.
    negate: bool = False


def layout(n: int, slots: int) -> tuple[int, int]:
    """Return the wire-index width and the total number of payload bits."""
    if n < 1 or slots < 0:
        raise ValueError("The codec requires positive input arity and nonnegative slots.")
    width = (n + slots).bit_length()
    return width, slots * (2 * width + 4) + width + 1


def encode_payload(n: int, slots: int, circuit: Circuit) -> int:
    """Pack a circuit with at most slots gates; append unused constant-zero gates."""
    width, _ = layout(n, slots)
    if len(circuit.gates) > slots:
        raise ValueError("The circuit exceeds the gate budget.")
    code = 0
    for gate_index, (op, left, right) in enumerate(circuit.gates):
        if not (0 <= op < 16 and 0 <= left < n + gate_index and 0 <= right < n + gate_index):
            raise ValueError("A gate has an invalid operation or wire.")
        field = op | (left << 4) | (right << (4 + width))
        code |= field << (gate_index * (4 + 2 * width))
    output = circuit.output
    if output is None:
        output = n + slots
    elif not 0 <= output < n + len(circuit.gates):
        raise ValueError("The selected output wire does not exist.")
    suffix = output | (int(circuit.negate) << width)
    return code | (suffix << (slots * (4 + 2 * width)))


def decode_payload(n: int, slots: int, code: int) -> Circuit | None:
    """Decode the low-bit-first field layout. Return None for a malformed payload."""
    width, length = layout(n, slots)
    if code < 0 or code.bit_length() > length:
        return None
    index_mask = (1 << width) - 1
    gates = []
    for gate_index in range(slots):
        op = code & 15
        left = (code >> 4) & index_mask
        right = (code >> (4 + width)) & index_mask
        if left >= n + gate_index or right >= n + gate_index:
            return None
        gates.append((op, left, right))
        code >>= 4 + 2 * width
    output = code & index_mask
    if output > n + slots:
        return None
    return Circuit(tuple(gates), None if output == n + slots else output, bool(code >> width))


@lru_cache(maxsize=8)
def input_columns(n: int) -> tuple[int, ...]:
    """Each bit r is the input value on row r. Coordinate i is bit i of r."""
    rows = 1 << n
    columns = []
    for i in range(n):
        run = 1 << i
        word = ((1 << run) - 1) << run
        period = 2 * run
        while period < rows:
            word |= word << period
            period *= 2
        columns.append(word)
    return tuple(columns)


def table_bits(n: int, circuit: Circuit) -> int:
    """Evaluate a well-formed circuit, with output row r in bit r."""
    mask = (1 << (1 << n)) - 1
    if circuit.output is None:
        return mask if circuit.negate else 0
    wires = list(input_columns(n))
    for op, left, right in circuit.gates:
        a, b = wires[left], wires[right]
        value = 0
        if op & 1:
            value |= (mask ^ a) & (mask ^ b)
        if op & 2:
            value |= (mask ^ a) & b
        if op & 4:
            value |= a & (mask ^ b)
        if op & 8:
            value |= a & b
        wires.append(value)
    value = wires[circuit.output]
    return value ^ mask if circuit.negate else value


def generate(n: int, slots: int, seed: str) -> str:
    """Map a (2**n - 1)-bit seed to its full table in increasing row order."""
    if n < 2 or slots < 0 or slots > (1 << n) // (8 * n):
        raise ValueError("The generator requires n >= 2 and 0 <= slots <= 2**n // (8*n).")
    rows = 1 << n
    _, length = layout(n, slots)
    if len(seed) != rows - 1 or any(bit not in "01" for bit in seed):
        return "0" * rows
    circuit = decode_payload(n, slots, int(seed[-length:], 2))
    bits = 0 if circuit is None else table_bits(n, circuit)
    return format(bits, f"0{rows}b")[::-1]


def reference_range(n: int, slots: int) -> set[int]:
    """Enumerate reachable sets of wire functions using scalar row evaluation."""
    rows = 1 << n
    mask = (1 << rows) - 1
    inputs = frozenset(sum(((r >> i) & 1) << r for r in range(rows)) for i in range(n))
    states = {inputs}
    for _ in range(slots):
        extended = set()
        for available in states:
            for left, right, op in itertools.product(available, available, range(16)):
                val = 0
                for r in range(rows):
                    a = (left >> r) & 1
                    b = (right >> r) & 1
                    val |= ((op >> (2 * a + b)) & 1) << r
                extended.add(available | {val})
        states = extended
    answer = {0, mask}
    for available in states:
        answer.update(available)
        answer.update(mask ^ word for word in available)
    return answer


def check_ranges() -> None:
    for n, slots in ((2, 0), (3, 0), (2, 1), (3, 1), (6, 1), (2, 2), (3, 2)):
        width, length = layout(n, slots)
        attained = set()
        if slots <= 1:
            # Include every invalid input as well as every legal circuit.
            codes = range(1 << length)
        else:
            # Walk every legal two-gate program and every output. All invalid
            # payloads have the same all-zero fallback, checked separately.
            def gate_fields(i: int):
                for left, right, op in itertools.product(range(n + i), range(n + i), range(16)):
                    yield op + (left << 4) + (right << (4 + width))

            stride = 4 + 2 * width
            outputs = (w + (neg << width) for w in range(n + slots + 1) for neg in range(2))
            codes = (a + (b << stride) + (o << (2 * stride))
                     for a, b, o in itertools.product(gate_fields(0), gate_fields(1), outputs))
        count = 0
        for code in codes:
            circuit = decode_payload(n, slots, code)
            if circuit is not None:
                assert encode_payload(n, slots, circuit) == code
            attained.add(0 if circuit is None else table_bits(n, circuit))
            count += 1
        assert attained == reference_range(n, slots), (n, slots)
        print(f"n={n} G={slots}: {count:,} payloads, {len(attained)} distinct tables")


def check_public_generator() -> None:
    for n in range(2, 513):
        bound = (1 << n) // (8 * n)
        for slots in {0, bound // 2, bound}:
            width, length = layout(n, slots)
            assert (1 << (width - 1)) < n + slots + 1 <= 1 << width
            assert length <= (1 << n) - 1
    # Every public seed at arities 2 and 3, including every padding choice.
    for n in (2, 3):
        rows = 1 << n
        attained = set()
        for i in range(1 << (rows - 1)):
            seed = format(i, f"0{rows - 1}b")
            attained.add(int(generate(n, 0, seed)[::-1], 2))
        assert attained == reference_range(n, 0)

    # At the first arity allowing one gate, pass every payload through the
    # public seed interface, with high padding alternating between its extremes.
    _, length = layout(6, 1)
    one_gate_range = set()
    for payload in range(1 << length):
        fill = str(payload % 2) * (63 - length)
        low = format(payload, f"0{length}b")
        one_gate_range.add(int(generate(6, 1, fill + low)[::-1], 2))
    assert one_gate_range == reference_range(6, 1)

    n, slots = 7, 2
    rows = 1 << n
    width, length = layout(n, slots)
    surplus = rows - 1 - length
    def two_gate_value(r: int) -> int:
        return (r & 1) ^ (((r >> 2) & 1) & (1 ^ ((r >> 3) & 1)))

    gate_case = Circuit(((4, 2, 3), (6, 0, n)), n + 1)
    cases = [
        (gate_case, two_gate_value),
        (Circuit(gate_case.gates, n + 1, True), lambda r: 1 ^ two_gate_value(r)),
        (Circuit(((8, 1, 5),), n), lambda r: ((r >> 1) & (r >> 5)) & 1),
        (Circuit((), 6, True), lambda r: 1 ^ ((r >> 6) & 1)),
        (Circuit((), None), lambda _: 0),
        (Circuit((), None, True), lambda _: 1),
    ]
    for circuit, expected in cases:
        low = format(encode_payload(n, slots, circuit), f"0{length}b")
        answer = "".join(str(expected(r)) for r in range(rows))
        for fill in ("0" * surplus, "1" * surplus, ("10" * surplus)[:surplus]):
            assert generate(n, slots, fill + low) == answer

    # Invalid first or later operand, unused output index, and invalid text length.
    negate = 1 << (length - 1)
    stride = 4 + 2 * width
    for bad in (n << 4, (n + 1) << (stride + 4 + width),
                (n + slots + 1) << (2 * stride)):
        assert decode_payload(n, slots, bad | negate) is None
        assert generate(n, slots, format(bad | negate, f"0{rows - 1}b")) == "0" * rows
    for bad_text in ("0" * (rows - 2), "1" * rows, "x" + "0" * (rows - 2)):
        assert generate(n, slots, bad_text) == "0" * rows

    # Compare denser programs against a separate row-by-row evaluator.
    rng = Random(27)
    for n, slots in ((8, 4), (9, 7)):
        rows = 1 << n
        for _ in range(64):
            gates = tuple((rng.randrange(16), rng.randrange(n + i), rng.randrange(n + i))
                          for i in range(slots))
            circuit = Circuit(gates, n + slots - 1, bool(rng.randrange(2)))
            seed = format(encode_payload(n, slots, circuit), f"0{rows - 1}b")
            answer = generate(n, slots, seed)
            for row, bit in enumerate(answer):
                wires = [(row >> i) & 1 for i in range(n)]
                for op, left, right in gates:
                    wires.append((op >> (2 * wires[left] + wires[right])) & 1)
                assert int(bit) == (wires[-1] ^ int(circuit.negate))
    print("Public generator: 136 full seeds at n=2,3; all 16,384 payloads at n=6,G=1; "
          "128 multislot regressions; budget bounds through n=512; padding and errors passed.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    generate_parser = parser.add_subparsers(dest="command").add_parser("generate")
    generate_parser.add_argument("n", type=int)
    generate_parser.add_argument("slots", type=int)
    generate_parser.add_argument("seed")
    args = parser.parse_args()
    if args.command == "generate":
        print(generate(args.n, args.slots, args.seed))
    else:
        check_ranges()
        check_public_generator()
        print("All checks passed.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round5-native-fixed-mask-py"></a>

<details>
<summary>round5/native/fixed_mask.py</summary>

<!-- master-source round5/native/fixed_mask.py 7c3692df9c3ec883917b83abccd06c9285e9c39531c1fe942a60ecdbdc583adc -->
~~~~~~~python
"""A length-dependent mask for the unchanged tagged generator, with a distance gap."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
import json
from random import Random

import b2_range
import tagged_range


def poly_rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


@lru_cache(maxsize=None)
def field_modulus(h):
    for p in range((1 << h) + 1, 2 << h, 2):
        if all(poly_rem(p, d) for degree in range(1, h//2+1)
               for d in range(1 << degree, 2 << degree)):
            return p
    raise AssertionError("No irreducible polynomial found.")


def mul(a, b, h):
    value = 0
    for i in range(h):
        if (b >> i) & 1:
            value ^= a << i
    return poly_rem(value, field_modulus(h))


def encoding(data, length, h, a, b):
    result = 0
    mask = (1 << h)-1
    for i in reversed(range((length+h-1)//h)):
        result = mul(result, a, h) ^ ((data >> (i*h)) & mask)
    return (result & b).bit_count() & 1


def describe(clauses, variables):
    if not clauses or variables < 1:
        raise ValueError("Use at least one variable and one clause.")
    width = max(1, (variables-1).bit_length())
    data = 0
    pos = 0
    for c in clauses:
        if len(c) != 3 or any(type(lit) is not int or not 1 <= abs(lit) <= variables for lit in c):
            raise ValueError("Expected three signed variable indices per clause.")
        for lit in c:
            value = abs(lit) - 1 + ((lit < 0) << width)
            data |= value << pos
            pos += width + 1
    return data


class Builder:
    def __init__(self, arity, program_bits):
        self.arity = arity
        self.gates = [(0,0,0)] * program_bits
        self.zero = self.add(0,0,0)

    def add(self, op, left, right):
        self.gates.append((op,left,right))
        return self.arity + len(self.gates) - 1

    def xor(self, a, b):
        return self.add(6,a,b)

    def select(self, select, a, b):
        return self.xor(a, self.add(8,select,self.xor(a,b)))

    def lookup(self, address, values):
        values = list(values)
        for s in address:
            values = [self.select(s,values[i],values[i+1]) for i in range(0,len(values),2)]
        return values[0]

    def vector_mul(self, a, b, h):
        coeffs = [self.zero] * (2*h-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                coeffs[i+j] = self.xor(coeffs[i+j],self.add(8,x,y))
        modulus = field_modulus(h)
        for i in reversed(range(h,len(coeffs))):
            for j in range(h):
                if (modulus >> j) & 1:
                    coeffs[i-h+j] = self.xor(coeffs[i-h+j],coeffs[i])
        return coeffs[:h]


@dataclass(frozen=True)
class Template:
    arity: int
    variables: int
    clauses: int
    data_bits: int
    h: int
    gates: tuple
    guard_gate: int

    @property
    def free_bits(self):
        return self.data_bits + self.variables

    def mask(self):
        base = list(self.seed(0,0))
        w, _ = b2_range.layout(self.arity,len(self.gates))
        for i in range(self.free_bits):
            base[-1-i*(4+2*w)] = "?"
        return "".join(base)

    def seed(self, data, assignment, change_guard=False):
        if not 0 <= data < (1 << self.data_bits) or not 0 <= assignment < (1 << self.variables):
            raise ValueError("Free program values exceed the template width.")
        values = data | (assignment << self.data_bits)
        g = len(self.gates)
        circuit = b2_range.Circuit(self.gates, self.arity+g-1)
        code = b2_range.encode_payload(self.arity,g,circuit)
        w, _ = b2_range.layout(self.arity,g)
        stride = 4+2*w
        for i in range(self.free_bits):
            code |= ((values >> i) & 1) << (i*stride)
        if change_guard:
            code ^= 1 << (self.guard_gate*stride)
        return format(g,f"0{self.arity}b") + format(code,f"0{(1<<self.arity)-1}b")

    def body(self, data, accept):
        q = 1 << self.h
        period = "".join(str(int(not z and (accept if mode else encoding(data,self.data_bits,self.h,a,b))))
                         for b in range(q) for a in range(q) for mode in range(2) for z in range(2))
        return period * ((1 << self.arity)//len(period))

    def target(self, data):
        return tagged_range.pack_tag(self.arity,len(self.gates),self.body(data,True))


def build(variables, clauses, min_arity=0):
    if variables < 1 or clauses < 1:
        raise ValueError("Positive variable and clause counts are required.")
    width = max(1,(variables-1).bit_length())
    length = 3*clauses*(width+1)
    h = 2
    while (1 << h) < 2*((length+h-1)//h):
        h += 1

    def assemble(m):
        b = Builder(m,length+variables)
        data = list(range(m,m+length))
        witness = list(range(m+length,m+length+variables))
        witness.extend([witness[0]]*((1 << width)-variables))
        literals = []
        for i in range(0,length,width+1):
            variable = b.lookup(data[i:i+width],witness)
            literals.append(b.xor(variable,data[i+width]))
        passed = [b.add(14,b.add(14,x,y),z) for x,y,z in zip(literals[::3],literals[1::3],literals[2::3])]
        valid = passed[0]
        for wire in passed[1:]:
            valid = b.add(8,valid,wire)
        guard = len(b.gates)
        valid = b.add(14,valid,valid)
        point = range(2,2+h)
        mask = range(2+h,2+2*h)
        coeffs = [data[i:i+h] for i in range(0,length,h)]
        coeffs[-1] += [b.zero] * (h-len(coeffs[-1]))
        field_value = coeffs[-1]
        for value in reversed(coeffs[:-1]):
            field_value = [b.xor(x,y) for x,y in zip(b.vector_mul(field_value,point,h),value)]
        parity = b.zero
        for x,y in zip(field_value, mask):
            parity = b.xor(parity,b.add(8,x,y))
        selected = b.select(1,parity,valid)
        b.add(2,0,selected)  # (NOT z) AND selected
        return Template(m,variables,clauses,length,h,tuple(b.gates),guard)

    m = max(min_arity,2+2*h)
    trial = assemble(m)
    while (1 << m) < 8*m*len(trial.gates):
        m += 1
    return trial if m == trial.arity else assemble(m)


def reduce_cnf(clauses):
    """Return one mask and one tagged table. Renumber actual variables densely."""
    if any(len(c)>3 or any(type(x) is not int or x == 0 for x in c) for c in clauses):
        raise ValueError("Expected at most three nonzero signed variable numbers per clause.")
    if any(not c for c in clauses):
        clauses = [(1,1,1),(-1,-1,-1)]
    elif not clauses:
        clauses = [(1,1,1)]
    names = sorted({abs(x) for c in clauses for x in c})
    label = {v:i+1 for i,v in enumerate(names)}
    normalized = []
    for c in clauses:
        full = list(c) + [c[-1]]*(3-len(c))
        normalized.append(tuple(label[abs(x)]*(1 if x>0 else -1) for x in full))
    inst = build(len(names),len(normalized))
    return inst,inst.mask(),inst.target(describe(normalized,len(names)))


def test():
    rng = Random(174)
    count = 0
    for variables, clauses in ((1,1),(1,2),(2,2),(3,3)):
        inst = build(variables,clauses)
        base = list(inst.mask())
        assert base.count("?") == inst.free_bits
        candidates = [tuple(rng.choice((1,-1))*rng.randint(1,variables) for _ in range(3))
                      for _ in range(clauses)]
        data = describe(candidates,variables)
        target = inst.target(data)
        for a in range(1 << variables):
            valid = all(any(bool((a >> (abs(l)-1)) & 1) == (l>0) for l in c) for c in candidates)
            seed = inst.seed(data,a)
            assert all(s=="?" or s==t for s,t in zip(base,seed))
            assert tagged_range.generate(seed)[inst.arity:] == inst.body(data,valid)
            changed = inst.seed(data,a,True)
            assert sum(s!=t and s!="?" for s,t in zip(base,changed)) == 1
            assert tagged_range.generate(changed) == target
            count += 1
    inst = build(1,2)
    data = describe([(1,1,1),(-1,-1,-1)],1)
    # Exploit the proven period and linearity only for this exhaustive distance computation.
    q = 1 << inst.h
    weight = [sum(encoding(x,inst.data_bits,inst.h,a,b) for a,b in product(range(q),repeat=2))
              for x in range(1 << inst.data_bits)]
    distances = []
    for x in range(1 << inst.data_bits):
        outputs = []
        for w in range(2):
            literal_bits = [w ^ ((x >> i) & 1) for i in range(1,inst.data_bits,2)]
            valid = any(literal_bits[:3]) and any(literal_bits[3:])
            outputs.append(weight[x^data] + (0 if valid else q*q))
        distances += outputs
    nrows = 4*q*q
    assert min(distances)*16 >= nrows
    target_bits = int(inst.body(data,True)[::-1],2)
    for program in range(1 << inst.free_bits):
        data_choice = program & ((1 << inst.data_bits)-1)
        w = program >> inst.data_bits
        free_gates = tuple(((program >> i) & 1,0,0) for i in range(inst.free_bits))
        gates = free_gates + inst.gates[inst.free_bits:]
        circ = b2_range.Circuit(gates,inst.arity+len(gates)-1)
        actual = (b2_range.table_bits(inst.arity,circ) ^ target_bits).bit_count()
        assert actual*nrows == (1 << inst.arity)*distances[2*data_choice+w]
    for x in (0,data,(1 << inst.data_bits)-1, rng.randrange(1 << inst.data_bits)):
        for w in range(2):
            y = tagged_range.generate(inst.seed(x,w))[inst.arity:]
            actual = sum(a!=b for a,b in zip(y,inst.body(data,True)))
            assert actual*nrows == len(y)*distances[2*x+w]
    print(f"{count} native witness/guard pairs passed for four template shapes.")
    print(f"Contradiction fixture: all {len(distances)} allowed programs,"
          f" exact minimum mismatch {min(distances)}/{nrows} of the table rows.")
    for cnf in ([],[[]],[[1000003],[-3,1000003]]):
        template,pattern,destination = reduce_cnf(cnf)
        assert pattern.count("?") == template.free_bits
        assert len(pattern)+1 == len(destination)
    check_equal_cost_pair()


def check_equal_cost_pair():
    no = [(-3,1,-2),(3,2,-1),(1,-2,3),(-2,3,-1),(-1,2,-3),
          (2,3,1),(7,6,8),(6,5,4),(-3,-2,-1),(2,-3,1)]
    yes = [(7,-1,-6),(2,-8,4),(1,-2,-7),(2,5,-4),(3,2,-7),
           (-2,7,4),(4,1,5),(-1,5,4),(-4,2,-1),(4,-3,1)]
    def satisfies(formula,w):
        return all(any(bool(w >> (abs(lit)-1) & 1) == (lit>0) for lit in c) for c in formula)
    for formula in (no,yes):
        assert len({tuple(sorted(c)) for c in formula}) == 10
        assert all(len({abs(lit) for lit in c}) == 3 for c in formula)
        assert {abs(lit) for c in formula for lit in c} == set(range(1,9))
        assert sum(lit>0 for c in formula for lit in c) == 18
    assert not any(satisfies(no,w) for w in range(256))
    assert satisfies(yes,10)
    inst = build(8,10)
    assert (inst.h,inst.data_bits) == (6,120)
    left,right = (describe(f,8) for f in (no,yes))
    # On every evaluation point, the two polynomials differ only by X -> X+1.
    q = 1 << inst.h
    for a in range(q):
        for j in range(inst.h):
            assert encoding(left,120,inst.h,a^1,1<<j) == encoding(right,120,inst.h,a,1<<j)
    lhs,rhs = inst.body(left,True),inst.body(right,True)
    assert all(rhs[i] == lhs[i ^ 4] for i in range(len(lhs)))
    print(f"Strict 8-variable 3-CNF pair: opposite SAT answers, equal mask, "
          f"identical target tables after complementing address bit 2 on all {len(lhs)} rows.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formula",help="Emit the mask and tagged target for a JSON list of clauses.")
    args = parser.parse_args()
    if args.formula is None:
        test()
    else:
        template,mask,target = reduce_cnf(json.loads(args.formula))
        print(json.dumps({"mask": mask,"target": target,"address_bits": template.arity,
                          "gate_slots": len(template.gates),"free_bits": template.free_bits}))
~~~~~~~

</details>

<a id="src-round5-native-one-seed-bit-py"></a>

<details>
<summary>round5/native/one_seed_bit.py</summary>

<!-- master-source round5/native/one_seed_bit.py 3358725d9325d425a73dbddf2bfb6e923e151f87a7837bb06a7abf85432f9edf -->
~~~~~~~python
"""One-bit involutive re-encoding of U with NP-complete leading-one preimages."""

from __future__ import annotations

import argparse
from functools import lru_cache
import json
from random import Random

import fixed_mask
import b2_range
import tagged_range


@lru_cache(maxsize=16)
def shape(t):
    if t < 1:
        raise ValueError("Positive integer dimension exponent required.")
    # At most the previous arity plus one is needed for separation.
    minimum = 0 if t == 1 else shape(t-1).arity + 1
    return fixed_mask.build(1 << t,2 << t,min_arity=minimum)


@lru_cache(maxsize=32)
def pattern_for(m):
    t = 1
    while t <= m:
        template = shape(t)
        if template.arity >= m:
            return template.mask() if template.arity == m else None
        t += 1
    return None


def permute_seed(seed):
    if any(x not in "01" for x in seed):
        raise ValueError("Expected a binary word.")
    m = tagged_range.shape_arity(len(seed)+1)
    if m is None:
        return seed
    mask = pattern_for(m)
    if mask is None or any(x != "?" and x != y for x,y in zip(mask[1:],seed[1:])):
        return seed
    return ("1" if seed[0]=="0" else "0") + seed[1:]


def generate(seed):
    return tagged_range.generate(permute_seed(seed))


def canonical_formula(clauses):
    if any(len(c)>3 or any(type(x) is not int or x == 0 for x in c) for c in clauses):
        raise ValueError("Expected clauses of at most three signed, nonzero integers.")
    if any(not c for c in clauses):
        clauses = [(1,1,1),(-1,-1,-1)]
    elif not clauses:
        clauses = [(1,1,1)]
    names = sorted({abs(x) for c in clauses for x in c})
    number = {name:i+1 for i,name in enumerate(names)}
    # M variables and 2M clauses leave one unit clause per added variable.
    t = (max(2,len(names),len(clauses)-len(names))-1).bit_length()
    size = 1 << t
    normalized = []
    for c in clauses:
        full = list(c)+[c[-1]]*(3-len(c))
        normalized.append(tuple(number[abs(x)]*(1 if x>0 else -1) for x in full))
    normalized += [(-i,-i,-i) for i in range(len(names)+1,size+1)]
    normalized += [(1,-1,1)]*(2*size-len(normalized))
    return t,normalized


def reduce_cnf(clauses):
    t,cs = canonical_formula(clauses)
    template = shape(t)
    data = fixed_mask.describe(cs,template.variables)
    return template,data,template.target(data)


def flip_native_input(seed,coordinate):
    """Permute native seed descriptions to absorb negation of one primary input."""
    m=tagged_range.shape_arity(len(seed)+1)
    if m is None or not 0 <= coordinate < m:
        raise ValueError("This transform needs a native shape and a valid input coordinate.")
    g=int(seed[:m],2)
    if g > (1<<m)//(8*m):
        return seed
    _,length=b2_range.layout(m,g)
    circuit=b2_range.decode_payload(m,g,int(seed[-length:],2))
    if circuit is None:
        return seed
    gates=[]
    for op,l,r in circuit.gates:
        index_mask=2*(l==coordinate)+(r==coordinate)
        translated=sum(((op>>(u^index_mask)) & 1) << u for u in range(4))
        gates.append((translated,l,r))
    changed=b2_range.Circuit(tuple(gates),circuit.output,circuit.negate ^ (circuit.output==coordinate))
    return seed[:-length]+format(b2_range.encode_payload(m,g,changed),f"0{length}b")


def checks():
    checked = 0
    rng = Random(47)
    for t in range(1,4):
        inst = shape(t)
        pat = pattern_for(inst.arity)
        assert pat[0]=="0" and pat.count("?")==inst.free_bits
        for _ in range(5):
            native = inst.seed(rng.randrange(1<<inst.data_bits),rng.randrange(1<<inst.variables))
            altered = "1"+native[1:]
            assert permute_seed(altered)==native and permute_seed(native)==altered
            assert generate(altered)==tagged_range.generate(native)
            assert generate(native)=="0"*(len(native)+1)
            # Change a protected padding bit that is outside the native program.
            off = inst.arity
            assert pat[off] == "0"
            outside = altered[:off]+"1"+altered[off+1:]
            assert permute_seed(outside)==outside and generate(outside)=="0"*(len(outside)+1)
            checked += 3
    for length in range(13):
        for code in range(1 << length):
            seed = "" if length==0 else format(code,f"0{length}b")
            assert permute_seed(permute_seed(seed)) == seed
            assert generate(seed)==tagged_range.generate(seed)
    no = [(1,1,1),(-1,-1,-1),(2,2,2),(1,-1,2)]
    yes = [(1,1,-2),(-1,-2,-2),(2,2,-2),(2,-1,2)]
    ninst,ndata,ny = reduce_cnf(no)
    yinst,ydata,yy = reduce_cnf(yes)
    assert ninst==yinst and (ninst.arity,ninst.h)==(16,4)
    assert all(a==ny[ninst.arity+(i^4)] for i,a in enumerate(yy[ninst.arity:]))
    for c,data,target,wanted in ((no,ndata,ny,0),(yes,ydata,yy,1)):
        hits=0
        for w in range(4):
            native = ninst.seed(data,w)
            leading = "1"+native[1:]
            sat = all(any(bool((w>>(abs(x)-1))&1)==(x>0) for x in cl) for cl in c)
            assert (generate(leading)==target)==sat
            hits += int(sat)
            bypass=ninst.seed(data,w,True)
            assert bypass[0]=="0" and generate(bypass)==target
            partner=flip_native_input(bypass,2)
            assert flip_native_input(partner,2)==bypass
            assert tagged_range.generate(partner)==(yy if c==no else ny)
        assert hits == wanted
    for m,g in ((6,1),(8,3)):
        _,length=b2_range.layout(m,g)
        for i in range(30):
            if i%3==0:
                code=rng.randrange(1<<length)
            else:
                gates=tuple((rng.randrange(16),rng.randrange(m+j),rng.randrange(m+j)) for j in range(g))
                changed=b2_range.Circuit(gates,rng.choice([None,*range(m+g)]),bool(rng.randrange(2)))
                code=b2_range.encode_payload(m,g,changed)
            native=format(g,f"0{m}b")+"1"*((1<<m)-1-length)+format(code,f"0{length}b")
            j=rng.randrange(m)
            partner=flip_native_input(native,j)
            lhs,rhs=(tagged_range.generate(x)[m:] for x in (native,partner))
            assert flip_native_input(partner,j)==native and all(rhs[i]==lhs[i^(1<<j)] for i in range(1<<m))
    def count(formula,n):
        return sum(all(any(bool((w>>(abs(l)-1))&1)==(l>0) for l in c) for c in formula)
                   for w in range(1<<n))
    padding_cases = [[],[[]],[(1,-1,2)],[(1,)],[(1,),(2,),(3,)]]
    for _ in range(24):
        padding_cases.append([tuple(rng.randint(1,5)*rng.choice((-1,1)) for _ in range(3))
                              for _ in range(rng.randint(1,9))])
    for c in padding_cases:
        names=sorted({abs(l) for cl in c for l in cl})
        compact=[tuple((names.index(abs(l))+1)*(1 if l>0 else -1) for l in cl) for cl in c]
        t,normalized=canonical_formula(c)
        assert count(compact,len(names)) == count(normalized,1<<t)
    print("Verified the seed involution on all 8,191 words of length <=12 and "
          f"{checked} active/idle samples at three designated lengths.")
    print("Canonical two-variable/four-clause targets of equal ordinary cost have 1 and 0 "
          "leading-one preimages. Both have leading-zero preimages. "
          f"Assignment counts survived {len(padding_cases)} padding tests.")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest="command")
    sub.add_parser("generate").add_argument("seed")
    sub.add_parser("reduce").add_argument("formula",help="JSON list of clauses")
    args=p.parse_args()
    if args.command=="generate":
        print(generate(args.seed))
    elif args.command=="reduce":
        inst,_,target=reduce_cnf(json.loads(args.formula))
        print(json.dumps({"target": target,"address_bits": inst.arity}))
    else:
        checks()
~~~~~~~

</details>

<a id="src-round5-native-pad-mcsp-py"></a>

<details>
<summary>round5/native/pad_mcsp.py</summary>

<!-- master-source round5/native/pad_mcsp.py 8d2b7a9aa1db7e874b192f40309c3e118f374d3296b1def30e48bc355bbc5bff -->
~~~~~~~python
"""Reduce full-table MCSP to direct-generator range membership and back."""

from __future__ import annotations

import argparse


# AND has size one on two inputs and cannot be computed with zero gates.
NO_INSTANCE = "10 0 0001"


def parse_record(record: str) -> tuple[int, str, str] | None:
    """Validate 'binary-arity binary-cutoff rows' without trusting either integer."""
    fields = record.split(" ", 2)
    if len(fields) != 3:
        return None
    arity, cutoff, table = fields
    if not all(field and all(bit in "01" for bit in field) for field in fields):
        return None
    rows = len(table)
    if rows & (rows - 1):
        return None
    n = rows.bit_length() - 1
    if (arity.lstrip("0") or "0") != format(n, "b"):
        return None
    return n, cutoff.lstrip("0") or "0", table


def at_most(bits: str, limit: int) -> bool:
    """Compare a validated, normalized binary string with a small integer."""
    cap = format(limit, "b")
    return (len(bits), bits) <= (len(cap), cap)


def gate_cap(n: int) -> int:
    """Universal size caps proved in PaddedRange.md and LinearPadding.md."""
    rows = 1 << n
    if n <= 1:
        return 0
    if n <= 14:
        high_rows = rows // 4
        synthesis = 3 * (high_rows - 1) + min(high_rows, 16)
    elif n <= 63:
        low_rows = 8 if n <= 32 else 16
        high_rows = rows // low_rows
        synthesis = 3 * (high_rows - 1) + 3 * (low_rows - 1) * (1 << low_rows)
    else:
        synthesis = 2 * rows // (n + 4)
    cap = min(3 * (rows - 1), synthesis)
    if n >= 16:
        cap = min(cap, (18 * rows) // n)
    return cap


def padded_arity(n: int, gates: int) -> int:
    m = max(n, 2)
    while 8 * m * gates > 1 << m:
        m += 1
    return m


def forward(record: str) -> str:
    """Map an arbitrary source record to one valid direct-range instance."""
    parsed = parse_record(record)
    if parsed is None:
        return NO_INSTANCE
    n, cutoff, table = parsed
    cap = gate_cap(n)
    gates = int(cutoff, 2) if at_most(cutoff, cap) else cap
    m = padded_arity(n, gates)
    return f"{m:b} {gates:b} " + table * (1 << (m - n))


def reverse(record: str) -> str:
    """Keep valid generator parameters and route all invalid records to NO."""
    parsed = parse_record(record)
    if parsed is None:
        return NO_INSTANCE
    m, cutoff, table = parsed
    if m < 2 or not at_most(cutoff, len(table) // (8 * m)):
        return NO_INSTANCE
    return record


def check_reductions() -> None:
    from functools import lru_cache
    from b2_range import reference_range

    @lru_cache(maxsize=None)
    def exact_range(n: int, g: int) -> set[int]:
        return {0, 1} if n == 0 else reference_range(n, g)

    comparisons = 0
    for n in range(4):
        rows = 1 << n
        for s in (0, 1, 2):
            source_range = exact_range(n, s)
            for word in range(1 << rows):
                table = format(word, f"0{rows}b")[::-1]
                encoded = f"{n:b} {s:b} {table}"
                mapped = forward(encoded)
                assert reverse(mapped) == mapped
                m_text, g_text, target = mapped.split(" ")
                m, g = int(m_text, 2), int(g_text, 2)
                assert 8 * m * g <= len(target) == 1 << m
                assert m == max(n, 2) or 8 * (m - 1) * g > 1 << (m - 1)
                assert (word in source_range) == (int(target[::-1], 2) in exact_range(m, g))
                comparisons += 1
    # An instance already meeting the range budget can remain byte-for-byte fixed.
    for word in ("01" * 32, "01101001" * 8):
        instance = "110 1 " + word
        assert forward(instance) == reverse(instance) == instance
        expected = word == "01" * 32
        assert (int(word[::-1], 2) in exact_range(6, 1)) == expected
    print(f"{comparisons} exhaustive membership comparisons for n=0..3 and s=0..2 passed.")


def check_wire_maps() -> None:
    from random import Random
    from b2_range import Circuit, table_bits

    def rewire(circuit: Circuit, old: int, new: int) -> Circuit:
        def wire(i: int) -> int:
            if i >= old:
                return new + i - old
            return i if i < new else 0

        gates = tuple((op, wire(left), wire(right)) for op, left, right in circuit.gates)
        out = None if circuit.output is None else wire(circuit.output)
        return Circuit(gates, out, circuit.negate)

    rng = Random(812)
    for trial in range(256):
        n = rng.randrange(1, 5)
        m = rng.randrange(n + 1, n + 5)
        for old in (n, m):
            g = rng.randrange(6)
            gates = tuple((rng.randrange(16), rng.randrange(old + i), rng.randrange(old + i))
                          for i in range(g))
            index = rng.randrange(old + g + 1)
            c = Circuit(gates, None if index == old + g else index, bool(trial % 2))
            if old == n:
                lifted = rewire(c, n, m)
                assert rewire(lifted, m, n) == c
                source, target = table_bits(n, c), table_bits(m, lifted)
                for r in range(1 << m):
                    assert ((target >> r) & 1) == ((source >> (r % (1 << n))) & 1)
            else:
                projected = rewire(c, m, n)
                target, source = table_bits(m, c), table_bits(n, projected)
                for x in range(1 << n):
                    dummy = ((1 << m) - (1 << n)) if x & 1 else 0
                    assert ((source >> x) & 1) == ((target >> (x | dummy)) & 1)
    print("256 circuit lifts and 256 arbitrary-circuit projections passed row by row.")


def check_boundaries() -> None:
    for n in range(513):
        cap = gate_cap(n)
        m = padded_arity(n, cap)
        assert m <= n + (4 if n >= 64 else 7) and 8 * m * cap <= 1 << m
        assert m == max(n, 2) or 8 * (m - 1) * cap > 1 << (m - 1)
    huge = "1" * 100_000
    for bit in "01":
        assert forward("0 " + huge + " " + bit) == "10 0 " + bit * 4
    assert reverse("00010 0000 0001") == "00010 0000 0001"
    for bad in ("", "1 0", "1 0 1", "1 -1 01", "1 0 0x", "1 0 010",
                "1  0 01", huge + " 0 0", "1 " + huge + "x 01"):
        assert forward(bad) == reverse(bad) == NO_INSTANCE
    for bad_range in ("1 0 01", "10 1 0001", "10 " + huge + " 0000"):
        assert reverse(bad_range) == NO_INSTANCE
    # First arity using the stronger cap, including a gigantic legal binary cutoff.
    n = 16
    table = "0110" * (1 << (n - 2))
    mapped = forward("10000 " + huge + " " + table)
    m_text, g_text, output = mapped.split(" ")
    m, g = int(m_text, 2), int(g_text, 2)
    assert g == 3 * ((1 << 13) - 1) + 3 * 7 * (1 << 8) == gate_cap(n) == 29949
    assert len(output) == 1 << m <= 128 * len(table)
    assert output == table * (1 << (m - n))
    assert reverse(mapped) == mapped
    print(f"Budget bound through n=512; malformed records and a 100,000-bit cutoff passed "
          f"(n=16 maps to m={m}, G={g:,}).")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action")
    for name in ("forward", "reverse"):
        command = actions.add_parser(name)
        command.add_argument("arity", help="binary input arity")
        command.add_argument("cutoff", help="binary gate cutoff")
        command.add_argument("table", help="truth bits in increasing row order")
    args = parser.parse_args()
    if args.action:
        transform = forward if args.action == "forward" else reverse
        print(transform(" ".join((args.arity, args.cutoff, args.table))))
    else:
        check_reductions()
        check_wire_maps()
        check_boundaries()
        print("All padding checks passed.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round5-native-tagged-range-py"></a>

<details>
<summary>round5/native/tagged_range.py</summary>

<!-- master-source round5/native/tagged_range.py cecf21fdf3bcb57ad3d7150d23293a9396536cea87d2c68ee35a44d3b0bb0152 -->
~~~~~~~python
"""A single one-bit-stretch generator whose image is Karp-equivalent to full-basis MCSP."""

from __future__ import annotations

import argparse
from itertools import product

import b2_range
import pad_mcsp


YES = (2, 0, "0000")
NO = (2, 0, "0001")  # Two-input AND requires one gate.


def shape_arity(output_length: int) -> int | None:
    """Recognize L = 2**m + m, m >= 2, in time polynomial in the bit length of L."""
    if output_length <= 0:
        return None
    m = output_length.bit_length() - 1
    return m if m >= 2 and (1 << m) + m == output_length else None


def generate(seed: str) -> str:
    """Total on binary words, including the empty word; length strictly increases by one."""
    if any(c not in "01" for c in seed):
        raise ValueError("The generator's alphabet is binary.")
    out_length = len(seed) + 1
    m = shape_arity(out_length)
    if m is None:
        return "0" * out_length
    tag = seed[:m]
    budget = int(tag, 2)
    if budget > (1 << m) // (8*m):
        return "0" * out_length
    return tag + b2_range.generate(m, budget, seed[m:])


def pack_tag(m: int, budget: int, table: str) -> str:
    """Serialize a valid canonical query; bit zero of table is the value at row zero."""
    if (m < 2 or len(table) == 0 or len(table).bit_length() - 1 != m or
            len(table) & (len(table) - 1) or any(c not in "01" for c in table)):
        raise ValueError("Invalid arity or truth table.")
    if not 0 <= budget <= len(table) // (8*m):
        raise ValueError("This tagged format requires the short-seed gate budget.")
    return format(budget, f"0{m}b") + table


def mcsp_record_to_tagged(record: str) -> str:
    """Karp reduction on complete encoded inputs, including pad_mcsp's malformed cases."""
    padded = pad_mcsp.parse_record(pad_mcsp.forward(record))
    if padded is None:
        raise RuntimeError("The padding transform returned a malformed MCSP record.")
    m, budget_bits, table = padded
    return pack_tag(m, int(budget_bits, 2), table)


def mcsp_to_tagged(n: int, budget: int, table: str) -> str:
    """Typed convenience entry point; use the record interface for arbitrary numeric text."""
    return mcsp_record_to_tagged(f"{n:b} {budget:b} {table}")


def tagged_to_mcsp(word: str) -> tuple[int, int, str]:
    """Reverse Karp reduction, expressed as an ordinary arity, gate budget and truth table."""
    if not word or any(c not in "01" for c in word):
        return NO
    m = shape_arity(len(word))
    if m is None:
        return YES if "1" not in word else NO
    budget = int(word[:m], 2)
    if budget > (1 << m) // (8*m):
        return NO
    return m, budget, word[m:]


def tagged_to_record(word: str) -> str:
    n, budget, table = tagged_to_mcsp(word)
    return f"{n:b} {budget:b} {table}"


def binary_words(n: int):
    for row in product("01", repeat=n):
        yield "".join(row)


def exhaustive_small() -> None:
    known = {(n, 0): b2_range.reference_range(n, 0) for n in (2, 3)}
    seeds_tested = words_tested = 0
    for length in range(12):
        attained = set()
        if length > 0:
            for seed in binary_words(length - 1):
                value = generate(seed)
                assert len(value) == length
                attained.add(value)
                seeds_tested += 1
        for word in binary_words(length):
            instance = tagged_to_mcsp(word)
            n, budget, table = instance
            expected = int(table[::-1], 2) in known[n, budget]
            assert (word in attained) == expected, (length, word, instance)
            if length in (6, 11):
                m = 2 if length == 6 else 3
                tag = int(word[:m], 2)
                if tag:
                    assert instance == NO
                else:
                    assert instance == (m, 0, word[m:])
            elif length:
                assert instance == (YES if word == "0"*length else NO)
            else:
                assert instance == NO
            words_tested += 1
    print(f"Exhausted all {seeds_tested:,} seeds and all {words_tested:,} "
          "candidate outputs through output length 11.")


def nonzero_tags() -> None:
    m = 6
    rows = 1 << m
    tag = format(1, f"0{m}b")
    _, payload_bits = b2_range.layout(m, 1)
    attained = set()
    for code in range(1 << payload_bits):
        fill = str(code & 1) * (rows - 1 - payload_bits)
        seed = tag + fill + format(code, f"0{payload_bits}b")
        out = generate(seed)
        assert out[:m] == tag
        assert tagged_to_mcsp(out) == (m, 1, out[m:])
        attained.add(int(out[m:][::-1], 2))
    assert attained == b2_range.reference_range(m, 1)
    # A malformed native gate gets an all-zero table with the valid tag retained.
    bad_payload = m << 4
    assert generate(tag + format(bad_payload, f"0{rows-1}b")) == tag + "0"*rows
    invalid = format(2, "06b") + "1"*(rows-1)
    assert generate(invalid) == "0"*(m+rows)
    assert tagged_to_mcsp(format(2, "06b") + "0"*rows) == NO
    m, budget = 7, 2
    circ = b2_range.Circuit(((8, 1, 2), (6, 0, 7)), 8)
    seed = format(budget, "07b") + format(b2_range.encode_payload(m, budget, circ), "0127b")
    table = "".join(str((r & 1) ^ ((r >> 1) & (r >> 2) & 1)) for r in range(128))
    assert generate(seed) == pack_tag(m, budget, table)
    print(f"All {1 << payload_bits:,} one-gate payloads retain tag 1, with "
          f"{len(attained)} different tables; invalid tags and a two-gate tag passed.")


def reductions() -> None:
    for n in range(4):
        rows = 1 << n
        for table in binary_words(rows):
            for budget in (0, 1, 2, 10**10):
                tagged = mcsp_to_tagged(n, budget, table)
                m, g, padded_table = tagged_to_mcsp(tagged)
                assert g == min(budget, pad_mcsp.gate_cap(n))
                assert padded_table == table * (1 << (m-n))
                source = f"{n:b} {budget:b} {table}"
                assert tagged_to_record(tagged) == pad_mcsp.forward(source)
    for malformed in ("", "x", "10 0 000", "1 -1 00", "0 0 0 0"):
        assert tagged_to_mcsp(mcsp_record_to_tagged(malformed)) == NO
    # End-to-end witness after dummy padding, including the location of the output wire.
    tagged = mcsp_to_tagged(2, 1, "0001")
    m, g, _ = tagged_to_mcsp(tagged)
    assert (m, g) == (6, 1)
    lifted_and = b2_range.Circuit(((8, 0, 1),), m)
    code = b2_range.encode_payload(m, g, lifted_and)
    assert generate(format(g, f"0{m}b") + format(code, f"0{(1<<m)-1}b")) == tagged
    assert tagged_to_mcsp(mcsp_to_tagged(2, 0, "0001")) == NO
    assert tagged_to_mcsp("1x1") == NO
    print("Both reduction interfaces agree with the independent padding module on "
          "all tables at n=0,1,2,3 and multiple thresholds.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="command")
    subs.add_parser("generate").add_argument("seed")
    subs.add_parser("forward").add_argument("record")
    subs.add_parser("reverse").add_argument("word")
    args = parser.parse_args()
    if args.command == "generate":
        print(generate(args.seed))
    elif args.command == "forward":
        print(mcsp_record_to_tagged(args.record))
    elif args.command == "reverse":
        print(tagged_to_record(args.word))
    else:
        exhaustive_small()
        nonzero_tags()
        reductions()


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-round5-records-anchorrecovery-lean"></a>

<details>
<summary>round5/records/AnchorRecovery.lean</summary>

<!-- master-source round5/records/AnchorRecovery.lean 71918eb4a0f45f8ab186147e91ed730e5cc73a9bfcefc95bf9ec2ac95b5ade4f -->
~~~~~~~lean
import Std

/-!
# Exact recovery from XOR-consistency proofs on a one-cover star

Every edge consists of all the anchors and one leaf. A header assigns
amplifier coordinates and a ciphertext to each vertex. Only the vertices
on its designated edge are read. A query is built from one baseline bit
per vertex, the requested input, and the proposed bit. Its construction
never reads the requested raw key bit.

The final theorem assumes an exact proof verifier for the OR of an
auxiliary assertion and consistency. It proves the equivalence with a
bounded proof-existence test at one false auxiliary assertion. It does
not formalize computation time, cryptographic security, or the MCSP reduction.
-/

namespace RecordAnchor

abbrev Vertex (a l : Nat) := Sum (Fin (a + 1)) (Fin (l + 1))

def OnEdge {a l : Nat} (leaf : Fin (l + 1)) : Vertex a l → Prop
  | .inl _ => True
  | .inr i => i = leaf

def incident {a l : Nat} : Vertex a l → Fin (l + 1)
  | .inl _ => 0
  | .inr i => i

theorem oneVertexCover {a l : Nat} (leaf : Fin (l + 1)) :
    OnEdge (a := a) leaf (.inl 0) := trivial

private theorem self_on {a l : Nat} (v : Vertex a l) : OnEdge (incident v) v := by
  cases v <;> simp [OnEdge, incident]

private theorem other_on {a l : Nat} (v : Vertex a l) :
    ∃ w, OnEdge (incident v) w ∧ w ≠ v := by
  cases v with
  | inl i => exact ⟨.inr 0, rfl, by simp⟩
  | inr i => exact ⟨.inl 0, trivial, by simp⟩

def parityCopies : Nat → Bool → Bool
  | 0, _ => false
  | j + 1, b => b ^^ parityCopies j b

theorem parityCopies_even (j : Nat) (b : Bool) : parityCopies (2 * j) b = false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ]
    simp only [parityCopies, ih]
    cases b <;> rfl

theorem parityCopies_odd (j : Nat) (b : Bool) : parityCopies (2 * j + 1) b = b := by
  simp only [parityCopies, parityCopies_even]
  cases b <;> rfl

def xorPad {I : Type} (row : I → Bool) : List I → Bool
  | [] => false
  | i :: is => row i ^^ xorPad row is

private theorem pad_replicate {I : Type} (row : I → Bool) (j : Nat) (z : I) :
    xorPad row (List.replicate j z) = parityCopies j (row z) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, xorPad, parityCopies, ih]

structure Header (a l : Nat) (I : Type) where
  leaf : Fin (l + 1)
  seeds : Vertex a l → List I
  cipher : Vertex a l → Bool

def FullSeeds {a l : Nat} {I : Type} (t : Nat) (h : Header a l I) : Prop :=
  ∀ w, OnEdge h.leaf w → (h.seeds w).length = t

def decrypt {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (h : Header a l I) (w : Vertex a l) : Bool :=
  h.cipher w ^^ xorPad (key w) (h.seeds w)

def Consistent {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (h : Header a l I) : Prop :=
  ∃ color : Bool, ∀ w, OnEdge h.leaf w → decrypt key h w = color

def query {a l : Nat} {I : Type} (baseline : Vertex a l → Bool)
    (tail : Nat) (zero u : I) (v : Vertex a l) (b : Bool) : Header a l I where
  leaf := incident v
  seeds w := if w = v then u :: List.replicate tail zero else List.replicate (tail + 1) zero
  cipher w := if w = v then b ^^ parityCopies tail (baseline w)
              else parityCopies (tail + 1) (baseline w)

theorem query_fullSeeds {a l : Nat} {I : Type} (baseline : Vertex a l → Bool)
    (tail : Nat) (zero u : I) (v : Vertex a l) (b : Bool) :
    FullSeeds (tail + 1) (query baseline tail zero u v b) := by
  intro w _
  by_cases eq : w = v <;> simp [query, eq]

private theorem xor_cancel (b p c : Bool) : ((b ^^ p) ^^ (c ^^ p)) = (b ^^ c) := by
  cases b <;> cases p <;> cases c <;> rfl

private theorem xor_self (b : Bool) : (b ^^ b) = false := by cases b <;> rfl

private theorem xor_zero (b c : Bool) : (b ^^ c) = false ↔ c = b := by
  cases b <;> cases c <;> decide

theorem target_decrypt {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (baseline : Vertex a l → Bool) (tail : Nat) (zero u : I) (v : Vertex a l) (b : Bool)
    (correct : ∀ w, baseline w = key w zero) :
    decrypt key (query baseline tail zero u v b) v = (b ^^ key v u) := by
  simp only [decrypt, query, ite_true, xorPad, pad_replicate, correct]
  exact xor_cancel b (parityCopies tail (key v zero)) (key v u)

theorem other_decrypt {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (baseline : Vertex a l → Bool) (tail : Nat) (zero u : I) (v w : Vertex a l)
    (b : Bool) (correct : ∀ i, baseline i = key i zero) (different : w ≠ v) :
    decrypt key (query baseline tail zero u v b) w = false := by
  simp [decrypt, query, different, pad_replicate, correct]

theorem query_consistent_iff {a l : Nat} {I : Type} (key : Vertex a l → I → Bool)
    (baseline : Vertex a l → Bool) (tail : Nat) (zero u : I) (v : Vertex a l)
    (b : Bool) (correct : ∀ w, baseline w = key w zero) :
    Consistent key (query baseline tail zero u v b) ↔ key v u = b := by
  constructor
  · rintro ⟨color, all_color⟩
    obtain ⟨w, member, different⟩ := other_on v
    have h₀ := all_color w member
    rw [other_decrypt key baseline tail zero u v w b correct different] at h₀
    have ht := all_color v (self_on v)
    rw [target_decrypt key baseline tail zero u v b correct, ← h₀] at ht
    exact (xor_zero b (key v u)).mp ht
  · intro h
    refine ⟨false, fun w _ => ?_⟩
    by_cases eq : w = v
    · subst w
      rw [target_decrypt key baseline tail zero u v b correct, h, xor_self]
    · exact other_decrypt key baseline tail zero u v w b correct eq

/-- For a fixed false auxiliary assertion, the single query recognizes the
raw key's exact bit graph through existence of a q-bit proof. -/
theorem keyBit_iff_existsProof {a l q : Nat} {I Y : Type}
    (key : Vertex a l → I → Bool) (baseline : Vertex a l → Bool)
    (tail : Nat) (zero u : I) (v : Vertex a l) (b : Bool)
    (correct : ∀ w, baseline w = key w zero)
    (aux : Y → Prop) (y : Y) (outside : ¬aux y)
    (accept : Y → Header a l I → (Fin q → Bool) → Bool)
    (verifier : ∀ h, FullSeeds (tail + 1) h →
      ((∃ p, accept y h p = true) ↔ aux y ∨ Consistent key h)) :
    key v u = b ↔ ∃ p, accept y (query baseline tail zero u v b) p = true := by
  rw [verifier _ (query_fullSeeds baseline tail zero u v b),
      query_consistent_iff key baseline tail zero u v b correct]
  exact ⟨Or.inr, fun h => h.elim (fun ha => (outside ha).elim) id⟩

#print axioms parityCopies_even
#print axioms parityCopies_odd
#print axioms oneVertexCover
#print axioms query_consistent_iff
#print axioms keyBit_iff_existsProof

end RecordAnchor
~~~~~~~

</details>

<a id="src-round5-rigidity-check-code-rigidity-py"></a>

<details>
<summary>round5/rigidity/check_code_rigidity.py</summary>

<!-- master-source round5/rigidity/check_code_rigidity.py dfabceccced3b2d7df60cbb2702c57c42af80ea6f859ab502fe83e2582c8b4bf -->
~~~~~~~python
"""Finite checks of scalar circuit bounds for supports with no adjacent cube points."""

from itertools import combinations, permutations, product


def input_wires(n):
    return tuple(sum(1 << row for row in range(1 << n) if (row >> i) & 1)
                 for i in range(n))


def possible_gates(a, b, full):
    # All ten essential binary truth tables modulo output polarity.
    values = (a & b, a & (b ^ full), (a ^ full) & b, (a | b) ^ full, a ^ b)
    return {value ^ full if value & 1 else value for value in values}


def edge_free(table, inputs, full):
    return table != 0 and all(
        not (table & (table >> (1 << i)) & (variable ^ full))
        for i, variable in enumerate(inputs)
    )


def partitions(n):
    choices = [()]
    for i in range(n):
        extended = []
        for blocks in choices:
            extended.append(blocks + (1 << i,))
            for j, old in enumerate(blocks):
                extended.append(blocks[:j] + (old | (1 << i),) + blocks[j + 1:])
        choices = extended
    return choices


def partition_cells(n):
    tables = set()
    for blocks in partitions(n):
        cosets = [0] * (1 << len(blocks))
        for row in range(1 << n):
            syndrome = sum((((row & block).bit_count() & 1) << j)
                           for j, block in enumerate(blocks))
            cosets[syndrome] |= 1 << row
        tables.update(cosets)
    return tables


def read_once_tables(n):
    wires = input_wires(n)
    full = (1 << (1 << n)) - 1
    by_inputs = {1 << i: {wire} for i, wire in enumerate(wires)}
    for support in range(1, 1 << n):
        if support in by_inputs:
            continue
        results = set()
        left = (support - 1) & support
        while left:
            right = support ^ left
            if right and left < right:
                for a, b in product(by_inputs[left], by_inputs[right]):
                    results.update(possible_gates(a, b, full))
            left = (left - 1) & support
        by_inputs[support] = results
    return {truth for t in by_inputs[(1 << n) - 1] for truth in (t, t ^ full)}


def gate_budget_tables(n, bound):
    # An optimal circuit can omit any repeated or complemented wire function.
    # Constants, unary gates and output negation can all be absorbed.
    full = (1 << (1 << n)) - 1
    inputs = frozenset(input_wires(n))
    frontier = {inputs}
    covered = {0, *inputs}
    for count in range(1, bound + 1):
        next_frontier = set()
        for available in frontier:
            for a, b in combinations(available, 2):
                for result in possible_gates(a, b, full) - available - {0}:
                    covered.add(result)
                    if count < bound:
                        next_frontier.add(available | {result})
        frontier = next_frontier
    return {truth for t in covered for truth in (t, t ^ full)}


def check_low_excess():
    for n in range(1, 6):
        full = (1 << (1 << n)) - 1
        inputs = input_wires(n)
        observed = {t for t in read_once_tables(n) if edge_free(t, inputs, full)}
        expected = partition_cells(n)
        assert observed == expected
        print(f"{n} inputs: {len(observed)} nonempty edge-free read-once tables.")

    n = 4
    full = (1 << (1 << n)) - 1
    inputs = input_wires(n)
    cells = partition_cells(n)
    two_cells = cells | {a | b for a, b in combinations(cells, 2) if not (a & b)}
    all_small = gate_budget_tables(n, 4)
    observed = {t for t in all_small if edge_free(t, inputs, full)}
    assert observed <= two_cells
    # The indicator of {0000,1111} has a two-cell partition but requires ≥5 gates.
    all_equal = 1 | (1 << 15)
    assert all_equal in two_cells and all_equal not in all_small
    print(f"4 inputs: {len(observed)} nonempty edge-free tables at most 4 gates, "
          f"all unions of at most two disjoint cells.")


def path_permutation(x, d, steps):
    work = [(x >> i) & 1 for i in range(d)]
    for i in range(min(steps, d - 1)):
        work[i + 1] ^= work[i]
    if steps == d:
        work[0] ^= work[-1]
    return sum(bit << i for i, bit in enumerate(work))


def syndrome_components(points):
    unseen = set(points)
    classes = 0
    while unseen:
        todo = [unseen.pop()]
        while todo:
            x = todo.pop()
            near = {y for y in unseen if (x ^ y).bit_count() == 2}
            unseen.difference_update(near)
            todo.extend(near)
        classes += 1
    return classes


def check_permutations():
    for d in range(3, 8):
        for steps in range(d + 1):
            pi = [path_permutation(x, d, steps) for x in range(1 << d)]
            assert len(set(pi)) == 1 << d
            assert sum(pi[1 << i].bit_count() > 1 for i in range(d)) == steps
            graph = {x | (y << d) for x, y in enumerate(pi)}
            assert syndrome_components(graph) == 1 << steps
        print(f"Permutation graphs on 2 x {d} inputs: every exact cost "
              f"{2*d-1}..{3*d-1} witnessed.")

    # For three bits enumerate all invertible linear maps, separately from the path.
    tested = 0
    for cols in permutations(range(1, 8), 3):
        images = [0]
        for col in cols:
            images += [x ^ col for x in images]
        if len(set(images)) < 8:
            continue
        units = sum(c.bit_count() == 1 for c in cols)
        assert syndrome_components({x | (y << 3) for x, y in enumerate(images)}) == 1 << (3-units)
        tested += 1
    assert tested == 168
    print("All 168 invertible three-bit binary matrices satisfy the component formula.")


if __name__ == "__main__":
    check_low_excess()
    check_permutations()
~~~~~~~

</details>

<a id="src-round6-algebra-cutoffalgebra-audit-txt"></a>

<details>
<summary>round6/algebra/CutoffAlgebra.audit.txt</summary>

<!-- master-source round6/algebra/CutoffAlgebra.audit.txt 3b3f13dc28885100ca0a7812eb6d312f3e9ab18d0e707ed6cda89862804e9ec3 -->
~~~~~~~text
﻿Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
lake env lean ../../round6/algebra/CutoffAlgebra.lean
'CutoffAlgebra.powTwo_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.factor_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.supportProduct_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.localBlock_invariant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.envelope_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.Coefficients.eval_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.Coefficients.completed_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.weightedSum_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.packed_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.native_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.canonical_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.exponent_lt' depends on axioms: [propext, Quot.sound]
'CutoffAlgebra.exponent_injective_at_width' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.different_supports_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.choice_exists' depends on axioms: [propext, Quot.sound]
'CutoffAlgebra.exponent_positive' depends on axioms: [propext, Quot.sound]
'CutoffAlgebra.exponents_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.expanded_supports_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutoffAlgebra.supportProduct_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit status 0
~~~~~~~

</details>

<a id="src-round6-algebra-cutoffalgebra-lean"></a>

<details>
<summary>round6/algebra/CutoffAlgebra.lean</summary>

<!-- master-source round6/algebra/CutoffAlgebra.lean 777374096d4ae55f6a96c1e912a256336c7ffa7b560efaafedadf4338ed8ebe9 -->
~~~~~~~lean
import Std

/-!
Algebraic identities for the native and canonical signed-orbit cutoffs.
The coefficient ring, its operations, the commutative ring laws and the
characteristic-two assumption are parameters. No field inverse is needed.
-/

namespace CutoffAlgebra

open Lean.Grind

variable {R : Type u} [CommRing R] [IsCharP R 2]

/-- Invariance under translation by the multiplicative identity. -/
def Invariant (F : R → R) : Prop := ∀ x, F (x + 1) = F x

/-- Frobenius additivity, using repeated squaring with ordinary natural powers. -/
theorem powTwo_add (j : Nat) (x y : R) :
    (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
  induction j with
  | zero => simp only [Nat.pow_zero, Semiring.pow_one]
  | succ j ih =>
    have split : (2 : Nat) ^ (j + 1) = 2 ^ j + 2 ^ j := by
      rw [Nat.pow_succ]
      omega
    simp only [split, Semiring.pow_add, ih]
    grind

theorem powTwo_shift (j : Nat) (x : R) :
    (x + 1) ^ (2 ^ j) = x ^ (2 ^ j) + 1 := by
  rw [powTwo_add, Semiring.one_pow]

private theorem fourPower (j : Nat) : 4 ^ j = 2 ^ (2 * j) := by
  rw [Nat.pow_mul]

private theorem twiceFourPower (j : Nat) : 2 * 4 ^ j = 2 ^ (2 * j + 1) := by
  rw [Nat.pow_succ, ← fourPower, Nat.mul_comm]

/-- A selected base-four position contributes either its low or its high monomial. -/
def factor (j : Nat) (x : R) : R := x ^ (4 ^ j) + x ^ (2 * 4 ^ j)

theorem factor_invariant (j : Nat) : Invariant (factor (R := R) j) := by
  intro x
  unfold factor
  rw [twiceFourPower j, fourPower j, powTwo_shift, powTwo_shift]
  grind

/-- The product over the selected base-four positions, including the empty product. -/
def supportProduct : List Nat → R → R
  | [], _ => 1
  | j :: rest, x => factor j x * supportProduct rest x

theorem supportProduct_invariant (positions : List Nat) :
    Invariant (supportProduct (R := R) positions) := by
  induction positions with
  | nil => intro x; rfl
  | cons j rest ih =>
    intro x
    simp only [supportProduct, factor_invariant j x, ih x]

/-- Translation of the local polynomial on its first three field words and an
arbitrary choice of the correction word at coefficient 4. -/
def localBlock (a b c e x : R) : R := a + b*x + c*x^2 + e*x^4

theorem localBlock_shift (a b c e x : R) :
    localBlock a b c e (x + 1) = localBlock a b c e x + (b + c + e) := by
  simp only [localBlock]
  grind

theorem localBlock_invariant_iff (a b c e : R) :
    Invariant (localBlock a b c e) ↔ e = b + c := by
  constructor
  · intro h
    have h0 := h 0
    rw [localBlock_shift] at h0
    grind
  · intro h x
    rw [localBlock_shift, h]
    grind

def correctedBlock (a b c : R) : R → R := localBlock a b c (b + c)

theorem correctedBlock_invariant (a b c : R) :
    Invariant (correctedBlock a b c) :=
  (localBlock_invariant_iff a b c (b + c)).2 rfl

/-- The same block with its first coefficient toggled by the pin difference. -/
theorem correctedBlock_pin (a b c r x : R) :
    correctedBlock (a + r) b c x = correctedBlock a b c x + r := by
  simp only [correctedBlock, localBlock]
  grind

/-- Q is arbitrary, and the exponent on the envelope is a power of two. -/
def envelope (Q : R → R) (p : Nat) (x : R) : R :=
  Q x + x ^ (2 ^ p) * (Q x + Q (x + 1))

theorem envelope_invariant (Q : R → R) (p : Nat) :
    Invariant (envelope Q p) := by
  intro x
  have twice : x + 1 + 1 = x := by grind
  simp only [envelope, twice, powTwo_shift]
  grind

/-- A tree of height h holds the 2^h consecutive coefficients of a polynomial.
The left subtree holds the low half and the right subtree the high half. -/
inductive Coefficients (R : Type u) : Nat → Type u where
  | leaf : R → Coefficients R 0
  | join {h : Nat} : Coefficients R h → Coefficients R h → Coefficients R (h + 1)

namespace Coefficients

def eval {h : Nat} : Coefficients R h → R → R
  | .leaf c, _ => c
  | @join _ k lo hi, x => lo.eval x + x ^ (2 ^ k) * hi.eval x

def add {h : Nat} : Coefficients R h → Coefficients R h → Coefficients R h
  | .leaf a, .leaf b => .leaf (a + b)
  | .join l₁ h₁, .join l₂ h₂ => .join (add l₁ l₂) (add h₁ h₂)

theorem eval_add {h : Nat} (a b : Coefficients R h) (x : R) :
    (a.add b).eval x = a.eval x + b.eval x := by
  induction a with
  | leaf a => cases b; rfl
  | join lo hi hl hr =>
    cases b with
    | join lo' hi' =>
      simp only [add, eval, hl, hr]
      grind

/-- Recursive coefficient transform for X -> X+1. After transforming both
halves, add the high half entrywise to the low half. -/
def translate {h : Nat} : Coefficients R h → Coefficients R h
  | .leaf c => .leaf c
  | .join lo hi =>
    let high := translate hi
    .join ((translate lo).add high) high

theorem eval_translate {h : Nat} (a : Coefficients R h) (x : R) :
    a.translate.eval x = a.eval (x + 1) := by
  induction a with
  | leaf c => rfl
  | join lo hi hl hr =>
    simp only [translate, eval, eval_add, hl, hr, powTwo_shift]
    grind

/-- Complete a low coefficient block by the high block Q + translate(Q). -/
def completed {h : Nat} (a : Coefficients R h) : Coefficients R (h + 1) :=
  .join a (a.add a.translate)

theorem eval_completed {h : Nat} (a : Coefficients R h) (x : R) :
    a.completed.eval x = envelope a.eval h x := by
  simp only [completed, eval, eval_add, eval_translate, envelope]

theorem completed_invariant {h : Nat} (a : Coefficients R h) : Invariant a.completed.eval := by
  intro x
  rw [eval_completed, eval_completed, envelope_invariant a.eval h x]

end Coefficients

/-- A product may be weighted by a constant clause word or by the invariant
local coefficient polynomial of a canonical clause block. -/
structure Term (R : Type u) [CommRing R] where
  weight : R → R
  positions : List Nat
  weight_invariant : Invariant weight

def Term.constant (a : R) (positions : List Nat) : Term R :=
  ⟨fun _ => a, positions, fun _ => rfl⟩

def Term.corrected (a b c : R) (positions : List Nat) : Term R :=
  ⟨correctedBlock a b c, positions, correctedBlock_invariant a b c⟩

/-- Block stride is \(2^{blockLog}\). The native construction takes blockLog = 0. -/
def weightedSum (blockLog : Nat) : List (Term R) → R → R
  | [], _ => 0
  | t :: rest, x =>
    t.weight x * supportProduct t.positions (x ^ (2 ^ blockLog)) +
    weightedSum blockLog rest x

theorem weightedSum_invariant (blockLog : Nat) (terms : List (Term R)) :
    Invariant (weightedSum blockLog terms) := by
  induction terms with
  | nil => intro x; rfl
  | cons t rest ih =>
    intro x
    simp only [weightedSum, t.weight_invariant x, powTwo_shift,
      supportProduct_invariant t.positions (x ^ (2 ^ blockLog)), ih x]

/-- Append the switch monomial with coefficient r. -/
def packed (base : R → R) (blockLog switchLog : Nat) (ts : List (Term R)) (r x : R) : R :=
  base x + weightedSum blockLog ts x + r * x ^ (2 ^ switchLog)

theorem packed_shift (base : R → R) (hbase : Invariant base)
    (blockLog switchLog : Nat) (ts : List (Term R)) (r x : R) :
    packed base blockLog switchLog ts r (x + 1) =
      packed base blockLog switchLog ts r x + r := by
  simp only [packed, hbase x, weightedSum_invariant blockLog ts x, powTwo_shift]
  grind

/-- In the native pair the two pins differ by r. Its switch exponent is 4^d. -/
theorem native_pair (pin r x : R) (d : Nat) (ts : List (Term R)) :
    packed (fun _ => pin + r) 0 (2*d) ts r x =
      packed (fun _ => pin) 0 (2*d) ts r (x + 1) := by
  rw [packed_shift (fun _ => pin) (fun _ => rfl)]
  simp only [packed]
  grind

/-- The canonical base contains the naming envelope and the corrected pin block. -/
def canonicalBase (Q : R → R) (p : Nat) (a b c x : R) : R :=
  envelope Q p x + correctedBlock a b c x

theorem canonicalBase_invariant (Q : R → R) (p : Nat) (a b c : R) :
    Invariant (canonicalBase Q p a b c) := by
  intro x
  simp only [canonicalBase, envelope_invariant Q p x, correctedBlock_invariant a b c x]

/-- Equality of the canonical fields at translated arguments. Its switch exponent
may be any power of two, in particular the block stride times 4^d. -/
theorem canonical_pair (Q : R → R) (p blockLog switchLog : Nat)
    (ts : List (Term R)) (a b c r x : R) :
    packed (canonicalBase Q p (a + r) b c) blockLog switchLog ts r x =
      packed (canonicalBase Q p a b c) blockLog switchLog ts r (x + 1) := by
  rw [packed_shift _ (canonicalBase_invariant Q p a b c)]
  simp only [packed, canonicalBase, correctedBlock_pin]
  grind

/-! Ordinary integer exponents, independent of field evaluation. A digit word of
fixed width records the monomial chosen in each factor, least significant first. -/

inductive Digit where
  | absent | low | high
deriving DecidableEq

def Digit.value : Digit → Nat
  | .absent => 0
  | .low => 1
  | .high => 2

def Digit.selected : Digit → Bool
  | .absent => false
  | .low | .high => true

def exponent : List Digit → Nat
  | [] => 0
  | d :: ds => d.value + 4 * exponent ds

theorem exponent_lt (ds : List Digit) : exponent ds < 4 ^ ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    simp only [exponent, List.length_cons, Nat.pow_succ]
    cases d <;> simp only [Digit.value] <;> omega

theorem exponent_injective_at_width (a b : List Digit) (hwidth : a.length = b.length)
    (hvalue : exponent a = exponent b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons v vs => simp at hwidth
  | cons u us ih =>
    cases b with
    | nil => simp at hwidth
    | cons v vs =>
      simp only [exponent] at hvalue
      have huv : u = v := by
        cases u <;> cases v <;> simp_all only [Digit.value] <;> omega
      subst v
      have htail : exponent us = exponent vs := by omega
      have hlen : us.length = vs.length := by simpa using hwidth
      rw [ih vs hlen htail]

theorem different_supports_disjoint (a b : List Digit) (hwidth : a.length = b.length)
    (hs : a.map Digit.selected ≠ b.map Digit.selected) : exponent a ≠ exponent b :=
  fun h => hs (congrArg (List.map Digit.selected) (exponent_injective_at_width a b hwidth h))

/-- Every selected position contributes a choice of digits 1 and 2. -/
def digitChoices : List Bool → List (List Digit)
  | [] => [[]]
  | false :: bs => (digitChoices bs).map (Digit.absent :: ·)
  | true :: bs =>
    (digitChoices bs).map (Digit.low :: ·) ++ (digitChoices bs).map (Digit.high :: ·)

theorem digitChoices_selected {ds : List Digit} {mask : List Bool}
    (h : ds ∈ digitChoices mask) : ds.map Digit.selected = mask := by
  induction mask generalizing ds with
  | nil =>
    simp only [digitChoices, List.mem_cons, List.not_mem_nil, or_false] at h
    subst ds
    rfl
  | cons bit mask ih =>
    cases bit with
    | false =>
      obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp h
      simp only [List.map_cons, Digit.selected, ih hz]
    | true =>
      rcases List.mem_append.mp h with hl | hr
      · obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp hl
        simp only [List.map_cons, Digit.selected, ih hz]
      · obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp hr
        simp only [List.map_cons, Digit.selected, ih hz]

theorem choice_exists (mask : List Bool) : ∃ ds, ds ∈ digitChoices mask := by
  induction mask with
  | nil => exact ⟨[], by simp [digitChoices]⟩
  | cons b mask ih =>
    obtain ⟨ds, h⟩ := ih
    cases b with
    | false => exact ⟨_, List.mem_map.mpr ⟨ds, h, rfl⟩⟩
    | true => exact ⟨_, List.mem_append.mpr (.inl (List.mem_map.mpr ⟨ds, h, rfl⟩))⟩

theorem exponent_positive (ds : List Digit) (h : true ∈ ds.map Digit.selected) : 0 < exponent ds := by
  induction ds with
  | nil => simp at h
  | cons d ds ih =>
    cases d with
    | absent =>
      have htail : true ∈ ds.map Digit.selected := by simpa [Digit.selected] using h
      have hpos := ih htail
      simp only [exponent, Digit.value]
      omega
    | low => simp only [exponent, Digit.value]; omega
    | high => simp only [exponent, Digit.value]; omega

private theorem consMap_nodup (d : Digit) {ws : List (List Digit)} (h : ws.Nodup) :
    (ws.map (d :: ·)).Nodup :=
  List.pairwise_map.mpr (h.imp (fun hne heq => hne (List.cons.inj heq).2))

private theorem digitChoices_nodup (mask : List Bool) : (digitChoices mask).Nodup := by
  induction mask with
  | nil => simp [digitChoices]
  | cons bit mask ih =>
    cases bit with
    | false => exact consMap_nodup .absent ih
    | true =>
      refine List.nodup_append.mpr ⟨consMap_nodup .low ih, consMap_nodup .high ih, ?_⟩
      intro u hu v hv huv
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      cases huv

/-- The monomials in one product all occur with coefficient one before weighting. -/
theorem exponents_nodup (mask : List Bool) : ((digitChoices mask).map exponent).Nodup := by
  apply List.pairwise_map.mpr
  apply (digitChoices_nodup mask).imp_of_mem
  intro a b ha hb hab heq
  apply hab
  apply exponent_injective_at_width a b _ heq
  simpa using congrArg List.length ((digitChoices_selected ha).trans (digitChoices_selected hb).symm)

/-- Distinct masks of common width have disjoint formal monomial support. -/
theorem expanded_supports_disjoint {u v : List Bool} (hwidth : u.length = v.length)
    (hne : u ≠ v) {e : Nat} (hu : e ∈ (digitChoices u).map exponent) :
    e ∉ (digitChoices v).map exponent := by
  intro hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  obtain ⟨b, hb, heq⟩ := List.mem_map.mp hv
  have hva := digitChoices_selected ha
  have hvb := digitChoices_selected hb
  have hab : a.length = b.length := by
    simpa using (congrArg List.length hva).trans (hwidth.trans (congrArg List.length hvb).symm)
  have hab' := exponent_injective_at_width a b hab heq.symm
  exact hne (hva.symm.trans ((congrArg (List.map Digit.selected) hab').trans hvb))

/-- Read a selection mask in least-significant first order. -/
def selectedPositions (start : Nat) : List Bool → List Nat
  | [] => []
  | false :: bs => selectedPositions (start + 1) bs
  | true :: bs => start :: selectedPositions (start + 1) bs

/-- Evaluate the formal monomial sum after shifting its base-four positions. -/
def digitSum (start : Nat) : List (List Digit) → R → R
  | [], _ => 0
  | word :: rest, x => x ^ (4 ^ start * exponent word) + digitSum start rest x

private theorem digitSum_append (start : Nat) (u v : List (List Digit)) (x : R) :
    digitSum start (u ++ v) x = digitSum start u x + digitSum start v x := by
  induction u with
  | nil => simp only [List.nil_append, digitSum]; grind
  | cons a u ih => simp only [List.cons_append, digitSum, ih]; grind

private theorem digitSum_prepend (start : Nat) (d : Digit) (ws : List (List Digit)) (x : R) :
    digitSum start (ws.map (d :: ·)) x =
      x ^ (4 ^ start * d.value) * digitSum (start + 1) ws x := by
  induction ws with
  | nil => simp only [List.map_nil, digitSum]; grind
  | cons w ws ih =>
    have split : 4 ^ start * exponent (d :: w) =
        4 ^ start * d.value + 4 ^ (start + 1) * exponent w := by
      simp only [exponent, Nat.mul_add, Nat.pow_succ, Nat.mul_assoc]
    simp only [List.map_cons, digitSum, split, Semiring.pow_add, ih]
    grind

/-- Evaluating the actual selected product equals evaluation of its base-four expansion. -/
theorem supportProduct_expansion (start : Nat) (mask : List Bool) (x : R) :
    supportProduct (selectedPositions start mask) x = digitSum start (digitChoices mask) x := by
  induction mask generalizing start with
  | nil =>
    simp only [selectedPositions, supportProduct, digitChoices, digitSum, exponent, Nat.mul_zero,
      Semiring.pow_zero, AddCommMonoid.add_zero]
  | cons bit mask ih =>
    cases bit with
    | false =>
      simp only [selectedPositions, digitChoices, digitSum_prepend, Digit.value, Nat.mul_zero,
        Semiring.pow_zero, Semiring.one_mul, ih]
    | true =>
      simp only [selectedPositions, supportProduct, digitChoices, digitSum_append, digitSum_prepend,
        Digit.value, Nat.mul_one, ih, factor]
      rw [Nat.mul_comm (4 ^ start) 2]
      grind

#print axioms powTwo_add
#print axioms factor_invariant
#print axioms supportProduct_invariant
#print axioms localBlock_invariant_iff
#print axioms envelope_invariant
#print axioms Coefficients.eval_translate
#print axioms Coefficients.completed_invariant
#print axioms weightedSum_invariant
#print axioms packed_shift
#print axioms native_pair
#print axioms canonical_pair
#print axioms exponent_lt
#print axioms exponent_injective_at_width
#print axioms different_supports_disjoint
#print axioms choice_exists
#print axioms exponent_positive
#print axioms exponents_nodup
#print axioms expanded_supports_disjoint
#print axioms supportProduct_expansion

end CutoffAlgebra
~~~~~~~

</details>

<a id="src-round6-canonical-canonical-orbit-py"></a>

<details>
<summary>round6/canonical/canonical_orbit.py</summary>

<!-- master-source round6/canonical/canonical_orbit.py af4bfce20284b504916a1b8e1fd625e99849c8f4e88f1924c8f967ca83c9f9fb -->
~~~~~~~python
"""Construct two canonical 3-CNFs whose native RS-Hadamard targets differ by one input flip."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json


@dataclass(frozen=True)
class Layout:
    B: int

    @property
    def L(self):
        return 3 * self.B

    @property
    def w(self):
        return self.L - 1

    @property
    def h(self):
        return self.L + 3

    @property
    def M(self):
        return 1 << self.w

    @property
    def P(self):
        return 2 * self.M

    @property
    def names(self):
        # First two literals per clause, excluding the one intersecting the last word.
        return tuple(i for i in range(self.B - 1) if i % 3 != 2)

    @property
    def guards(self):
        return tuple(divmod(i * self.L + bit, self.h)
                     for i in range(2, self.B + 1, 3) for bit in (0, self.w))


def controlled_core(left, right):
    """Use real even labels for selector, false wire, source variables and split variables."""
    core = [(-2, -2, -2)]
    fresh = 4
    for formula, guard in ((left, -4), (right, 4)):
        formula = [tuple(c) for c in formula]
        if any(len(c) > 3 or any(type(x) is not int or x == 0 for x in c) for c in formula):
            raise ValueError("Expected clauses of at most three nonzero signed integers.")
        labels = {}
        for name in sorted({abs(lit) for clause in formula for lit in clause}):
            fresh += 2
            labels[name] = fresh
        for clause in formula:
            guarded = (guard, *(labels[abs(lit)] * (1 if lit > 0 else -1) for lit in clause))
            if len(guarded) <= 3:
                core.append(guarded + (guarded[-1],) * (3 - len(guarded)))
            else:
                fresh += 2
                core.extend(((guarded[0], guarded[1], fresh), (-fresh, guarded[2], guarded[3])))
    return tuple(core), fresh


def select_layout(count, largest_label):
    switch = 1 << (2 * count.bit_length())
    B = 8
    while True:
        layout = Layout(B)
        if layout.M >= largest_label and B * (switch + 1) <= layout.P // 8:
            return layout, switch
        B *= 4


def pack_literals(literals, layout):
    return sum(((abs(lit) - 1) | ((lit < 0) << layout.w)) << (i * layout.L)
               for i, lit in enumerate(literals))


def split_words(value, layout):
    mask = (1 << layout.h) - 1
    return [(value >> (i * layout.h)) & mask for i in range(layout.B)]


def unpack_block(words, layout):
    packed = sum(word << (j * layout.h) for j, word in enumerate(words))
    literals = []
    for i in range(layout.B + 1):
        raw = packed >> (i * layout.L)
        name = (raw & (layout.M - 1)) + 1
        literals.append(-name if (raw >> layout.w) & 1 else name)
    return list(zip(literals[::3], literals[1::3], literals[2::3]))


def subset_transform(words):
    """In-place coefficient transformation for X -> X+1 for a power-of-two length."""
    assert len(words) > 0 and len(words) & (len(words) - 1) == 0
    stride = 1
    while stride < len(words):
        for start in range(0, len(words), 2 * stride):
            for i in range(start, start + stride):
                words[i] ^= words[i + stride]
        stride *= 2


def naming_block(labels, layout):
    if len(labels) > len(layout.names) or any(not 1 <= label <= layout.M for label in labels):
        raise ValueError("Too many names or a name outside the chosen arity.")
    raw = sum((label - 1) << (slot * layout.L) for slot, label in zip(layout.names, labels))
    block = split_words(raw, layout)
    transformed = block.copy()
    subset_transform(transformed)
    for j, lane in layout.guards:
        block[-1] |= transformed[j] & (1 << lane)
    return block


def clause_block(clause, layout):
    words = split_words(pack_literals(clause, layout), layout)
    words[4] = words[1] ^ words[2]
    return words


def support(index):
    result = [0]
    power = 1
    while index:
        if index & 1:
            result = [i + delta for i in result for delta in (power, 2 * power)]
        power *= 4
        index >>= 1
    return result


@dataclass(frozen=True)
class CanonicalPair:
    layout: Layout
    core: tuple
    switch: int  # Index in units of B coefficients.

    def core_blocks(self, side):
        if side not in (0, 1):
            raise ValueError("Select side 0 or 1.")
        layout = self.layout
        pin = (4 if side == 0 else -4, 2, 2)
        blocks = {0: clause_block(pin, layout)}
        blocks[self.switch] = [1 << layout.w, *([0] * (layout.B - 1))]
        for i, clause in enumerate(self.core, 1):
            block = clause_block(clause, layout)
            for j in support(i):
                assert 0 < j < self.switch and j not in blocks
                blocks[j] = block
        return blocks

    def dense_coefficients(self, side):
        """Polynomial-size reference materializer. Use the compact recipe for large arities."""
        layout = self.layout
        low = [0] * layout.P
        per_block = len(layout.names)
        for index, first in enumerate(range(1, layout.M + 1, per_block)):
            start = layout.P // 8 + index * layout.B
            assert start + layout.B <= layout.P
            low[start:start + layout.B] = naming_block(range(first, min(first + per_block, layout.M + 1)), layout)
        high = low.copy()
        subset_transform(high)
        for i in range(layout.P):
            high[i] ^= low[i]
        for index, block in self.core_blocks(side).items():
            start = index * layout.B
            low[start:start + layout.B] = block
        return low + high

    def clauses(self, side):
        layout = self.layout
        words = self.dense_coefficients(side)
        printed = 0
        for j in range(0, len(words), layout.B):
            for clause in unpack_block(words[j:j + layout.B], layout):
                yield clause
                printed += 1
        assert printed <= 2 * layout.M
        for _ in range(printed, 2 * layout.M):
            yield (1, 1, 1)


def construct(left, right):
    core, largest_label = controlled_core(left, right)
    layout, switch = select_layout(len(core), largest_label)
    return CanonicalPair(layout, core, switch)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", help="JSON list of clauses")
    parser.add_argument("right", help="JSON list of clauses")
    parser.add_argument("--emit-side", type=int, choices=(0, 1), help="Print each of 2M clauses as one JSON array.")
    args = parser.parse_args()
    pair = construct(json.loads(args.left), json.loads(args.right))
    if args.emit_side is None:
        layout = pair.layout
        print(json.dumps(dict(variables=layout.M, clauses=2 * layout.M, w=layout.w, h=layout.h,
                              core_clauses=len(pair.core), switch_coefficient=layout.B * pair.switch)))
    else:
        for clause in pair.clauses(args.emit_side):
            print(json.dumps(clause))
~~~~~~~

</details>

<a id="src-round6-canonical-check-canonical-orbit-py"></a>

<details>
<summary>round6/canonical/check_canonical_orbit.py</summary>

<!-- master-source round6/canonical/check_canonical_orbit.py a0a543e85f07078b7907805d4a6a024b93148f0016006d37464f621780660b6f -->
~~~~~~~python
"""Replay canonical-pair components. Add --full for all coefficients and names at w=23."""

from __future__ import annotations

import argparse
from itertools import product
from random import Random

import canonical_orbit as orbit


def direct_translation(words):
    # Lucas' theorem in characteristic two, implemented independently of the butterfly.
    result = [0] * len(words)
    for k, value in enumerate(words):
        j = k
        while True:
            result[j] ^= value
            if j == 0:
                break
            j = (j - 1) & k
    return result


def is_guarded(words, layout):
    return all(row[2] > 0 and row[2] % 2 == 1 for row in orbit.unpack_block(words, layout))


def satisfies(clauses):
    labels = sorted({abs(x) for c in clauses for x in c})
    for values in product((False, True), repeat=len(labels)):
        assignment = dict(zip(labels, values))
        if all(any(assignment[abs(x)] == (x > 0) for x in c) for c in clauses):
            return True
    return False


def direct_h(w):
    length = 6 * (1 << w) * (w + 1)
    h = 2
    while (1 << h) < 2 * ((length + h - 1) // h):
        h += 1
    return h


def check_small():
    rng = Random(719409)
    guard_blocks = 0
    for B in (8, 32, 128):
        layout = orbit.Layout(B)
        assert len(set(lane for _, lane in layout.guards)) == len(layout.guards)
        assert layout.h == direct_h(layout.w)
        assert layout.B * layout.h == (layout.B + 1) * layout.L
        assert len(layout.names) == (2 * B - 1) // 3
        assert (7 * layout.P // (8 * B)) * len(layout.names) >= layout.M
        for trial in range(40):
            names = [rng.randrange(1, layout.M + 1) for _ in layout.names]
            # Exercise each source-ID bit at the first width by passing standard basis inputs.
            if trial < layout.w and B == 8:
                names = [1 + (1 << trial)] * len(names)
            q = orbit.naming_block(names, layout)
            flat = [lit for clause in orbit.unpack_block(q, layout) for lit in clause]
            assert [flat[i] for i in layout.names] == names
            assert is_guarded(q, layout) and is_guarded(direct_translation(q), layout)
            clause = tuple(rng.randrange(1, layout.M + 1) * rng.choice((-1, 1)) for _ in range(3))
            unit = orbit.clause_block(clause, layout)
            rows = orbit.unpack_block(unit, layout)
            assert rows[0] == clause and all(1 in c for c in rows[1:])
            assert direct_translation(unit) == unit
            guard_blocks += 1
        # Assemble the invariant envelope on a manageable grid of genuine-width blocks.
        q = []
        for b in range(8):
            names = [rng.randrange(1, layout.M + 1) for _ in layout.names]
            q.extend(orbit.naming_block(names, layout) if b else [0] * B)
        translated = direct_translation(q)
        high = [x ^ y for x, y in zip(q, translated)]
        envelope = q + high
        assert direct_translation(envelope) == envelope
        assert all(is_guarded(envelope[i:i + B], layout) for i in range(0, len(envelope), B))

    samples = [[], [[]], [(799999,)], [(9,), (-9,)], [(1, 2, 3), (-1,), (-2,), (-3,)]]
    cases = list(product(samples[:4], repeat=2)) + [(samples[4], [(-7, 5, 1)]), ([(1,)], samples[4])]
    for left, right in cases:
        pair = orbit.construct(left, right)
        layout = pair.layout
        assert (layout.B, layout.w, layout.h, layout.M) == (8, 23, 27, 8388608)
        transformed = []
        for side, formula in enumerate((left, right)):
            sparse = pair.core_blocks(side)
            words = [0] * (layout.B * (pair.switch + 1))
            nonpadding = set()
            for i, unit in sparse.items():
                words[i * layout.B:(i + 1) * layout.B] = unit
                rows = orbit.unpack_block(unit, layout)
                assert all(1 in c for c in rows[1:])
                if i == pair.switch:
                    assert rows[0] == (-1, 1, 1)
                else:
                    nonpadding.add(rows[0])
            assert nonpadding == set(pair.core) | {(4 if side == 0 else -4, 2, 2)}
            assert all(abs(x) % 2 == 0 for c in nonpadding for x in c)
            assert satisfies(formula) == satisfies(nonpadding)
            transformed.append(words)
        assert direct_translation(transformed[0]) == transformed[1]
        assert direct_translation(transformed[1]) == transformed[0]
    print(f'{guard_blocks} named block/translated guard and invariant clause fixtures, '
          f'3 full small envelopes, {len(cases)} paired source SAT decisions passed.')


def check_full():
    import numpy as np

    pair = orbit.construct([(1,)], [[]])
    layout = pair.layout
    B, L, h, M, P = layout.B, layout.L, layout.h, layout.M, layout.P
    assert (B, L, h, M) == (8, 24, 27, 8388608)
    field_mask = (1 << h) - 1
    words = np.zeros(2 * P, dtype=np.uint32)
    low, high = words[:P], words[P:]
    blocks = low.reshape(-1, B)
    slots = layout.names
    first_block = P // (8 * B)
    named_count = (M + len(slots) - 1) // len(slots)
    assert first_block + named_count <= len(blocks)

    def transform(array):
        step = 1
        while step < len(array):
            pairs = array.reshape(-1, 2 * step)
            np.bitwise_xor(pairs[:, :step], pairs[:, step:], out=pairs[:, :step])
            step *= 2

    def check_guards(array):
        rows = array.reshape(-1, B)
        for j, lane in layout.guards:
            assert int(np.bitwise_or.reduce(rows[:, j])) & (1 << lane) == 0

    batch = 1 << 14
    for start in range(0, named_count, batch):
        stop = min(start + batch, named_count)
        out = blocks[first_block + start:first_block + stop]
        base = np.arange(start, stop, dtype=np.uint32) * len(slots)
        for i, literal in enumerate(slots):
            j, offset = divmod(literal * L, h)
            ids = base + i
            ids[ids >= M] = 0
            out[:, j] |= (ids << offset) & field_mask
            if offset + L > h:
                out[:, j + 1] |= ids >> (h - offset)
        for j, lane in layout.guards:
            parity = np.zeros(stop - start, dtype=np.uint32)
            for k in range(B):
                if k & j == j:
                    parity ^= out[:, k] & (1 << lane)
            out[:, -1] |= parity

        # Read back all M names, including their sign lanes, from the serialized bits.
        for i, literal in enumerate(slots):
            j, offset = divmod(literal * L, h)
            value = out[:, j] >> offset
            if offset + L > h:
                value |= (out[:, j + 1] & ((1 << (offset + L - h)) - 1)) << (h - offset)
            value &= (1 << L) - 1
            expected = base + i
            expected[expected >= M] = 0
            assert np.array_equal(value, expected)
        for index in (start, stop - 1):
            first = index * len(slots) + 1
            labels = range(first, min(first + len(slots), M + 1))
            assert list(blocks[first_block + index]) == orbit.naming_block(labels, layout)

    assert not np.any(low[:P // 8])
    high[:] = low
    transform(high)
    high ^= low
    check_guards(low)
    check_guards(high)

    # Compare translations of two independently patched copies of the physical vector.
    other = words.copy()
    for side, vector in enumerate((words, other)):
        for j, block in pair.core_blocks(side).items():
            vector[j * B:(j + 1) * B] = block
    transform(words)
    for start in range(0, len(words), 1 << 19):
        assert np.array_equal(words[start:start + (1 << 19)], other[start:start + (1 << 19)])

    native_coeffs = (6 * M * L + h - 1) // h
    tail = 2 * M - (len(words) // B) * ((B + 1) // 3)
    assert tail > 0 and native_coeffs > len(words)
    print(f'Full w={layout.w} mixed fixture passed. {M:,} distinct positive names read back; '
          f'{2*M:,} clauses including {tail:,} all-one tail clauses; '
          f'all {len(words):,} stored coefficients verified under X -> X+1; '
          f'{native_coeffs-len(words):,} zero high coefficients implicit.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='Check all w=23 coefficients; requires NumPy and ~280 MiB.')
    args = parser.parse_args()
    check_small()
    if args.full:
        check_full()
~~~~~~~

</details>

<a id="src-round7-capacity-check-capacity-py"></a>

<details>
<summary>round7/capacity/check_capacity.py</summary>

<!-- master-source round7/capacity/check_capacity.py cc54982a7d22a8bb5b3ee291976c3c261719557cc3e3dab5c4ef9f7eef08fb56 -->
~~~~~~~python
"""Exact finite checks for incident-record recovery and vertex-cover recovery."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def covers(vertices, edges):
    return [c for c in subsets(vertices) if all(any(v in edge for v in c) for edge in edges)]


def local_support_fits(records, edges, key_bits):
    # Necessity and sufficiency: independently index the different incident tuples at each party.
    for v, b in enumerate(key_bits):
        incident = [i for i, e in enumerate(edges) if v in e]
        patterns = {tuple(y[i] for i in incident) for y in records}
        if len(patterns) > 1 << b:
            return False
    return True


def triangle():
    vertices = (0, 1, 2)
    edges = ((0, 1), (1, 2), (0, 2))
    authorize = covers(vertices, edges)
    binary = tuple(product(range(2), repeat=3))
    all_supports = [set(s) for s in subsets(binary) if s]
    local = [s for s in all_supports if local_support_fits(s, edges, [1] * 3)]
    assert len(all_supports) == 255 and len(local) == 36 and max(map(len, local)) == 2

    # Pick one joint key word per file. Every cover must distinguish all chosen words.
    pooled = [s for s in all_supports
              if all(len({tuple(x[v] for v in c) for x in s}) == len(s) for c in authorize)]
    maximal = [s for s in pooled if len(s) == 4]
    assert max(map(len, pooled)) == 4 and len(maximal) == 2
    assert {w for w in binary if sum(w) % 2 == 0} in maximal
    for u, v in product(range(2), repeat=2):
        keys, records = (u, v, u ^ v), (u, v, u ^ v)
        for c in authorize:
            hits = [(a, b, a ^ b) for a, b in product(range(2), repeat=2)
                    if all((a, b, a ^ b)[i] == keys[i] for i in c)]
            assert hits == [records]

    # At scale 2, one independent bit per record with an unused zero bit.
    scale2 = {tuple(2 * bit for bit in w) for w in binary}
    assert len(scale2) == 8 and local_support_fits(scale2, edges, [2] * 3)
    assert all(0 <= y < 4 for w in scale2 for y in w)
    packing = []
    for t in (1, 2):
        options = [rates for rates in product(range(t + 1), repeat=3)
                   if all(sum(rates[i] for i, e in enumerate(edges) if v in e) <= t for v in vertices)]
        packing.append(max(map(sum, options)))
    assert packing == [1, 3]
    print('Triangle: all 255 binary record supports checked; 36 allow local recovery, max support 2. '
          'All 255 nonempty joint-key codebooks checked for cover recovery; max 4, attained by two codes. '
          'Scale-two local code recovers 3 independent bits in 8 states.')


def multiply(a, b, modulus):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
    while value.bit_length() >= modulus.bit_length():
        value ^= modulus << (value.bit_length() - modulus.bit_length())
    return value


def evaluate(poly, a, modulus):
    result = 0
    for coefficient in reversed(poly):
        result = multiply(result, a, modulus) ^ coefficient
    return result


def rs_test(b, edges, lengths, q, modulus):
    family = covers(range(len(b)), edges)
    k = min(sum(b[v] for v in c) for c in family)
    L = min(k, sum(lengths))
    assert q >= sum(b) and q == 1 << (modulus.bit_length() - 1)
    selectors = []
    for c in family:
        selectors.append(tuple(i for v in c for i in range(sum(b[:v]), sum(b[:v + 1])))[:L])
    dictionaries = [dict() for _ in family]
    for file in product(range(q), repeat=L):
        record_stream = file + (0,) * (sum(lengths) - L)
        records = tuple(record_stream[sum(lengths[:i]):sum(lengths[:i + 1])] for i in range(len(edges)))
        assert sum(records, ())[:L] == file
        evaluations = tuple(evaluate(file, a, modulus) for a in range(sum(b)))
        for selector, decode in zip(selectors, dictionaries):
            view = tuple(evaluations[i] for i in selector)
            assert view not in decode
            decode[view] = records
    assert all(len(decode) == q ** L for decode in dictionaries)
    return k, L, len(family), q ** L * len(family)


def complete_hypergraphs():
    for r in range(2, 7):
        n = 2 * r - 1
        edges = tuple(combinations(range(n), r))
        degree = comb(n - 1, r - 1)
        local_rate = Fraction(len(edges), degree)
        global_rate = min(map(len, covers(range(n), edges)))
        assert local_rate == Fraction(n, r) and global_rate == r
        assert Fraction(global_rate, local_rate) == Fraction(r * r, 2 * r - 1)
        assert all(sum(v in e for e in edges) == degree for v in range(n))
    examples = [
        ((1, 1, 1), ((0, 1), (1, 2), (0, 2)), (1, 1, 1), 4, 0b111),
        ((1,) * 5, tuple(combinations(range(5), 3)), (1,) * 10, 8, 0b1011),
        ((2, 1, 0, 2), ((0, 1), (0, 2), (1, 3), (2, 3)), (1, 0, 0, 0), 8, 0b1011),
        ((0, 0), ((0, 1),), (1,), 2, 0b11),
    ]
    results = [rs_test(*e) for e in examples]
    assert results == [(2, 2, 4, 64), (3, 3, 16, 8192), (1, 1, 7, 56), (0, 0, 3, 3)], results
    # A separate record-limited instance, with k=2 but L=1.
    limited = rs_test((1, 1, 1), ((0, 1), (1, 2), (0, 2)), (1, 0, 0), 4, 0b111)
    assert limited == (2, 1, 4, 16)
    print('Complete r-uniform families r=2..6: exact fractional rate and all vertex covers checked. '
          f'Five Reed-Solomon cases: {sum(x[-1] for x in [*results, limited]):,} file/cover reconstructions, '
          'including the record cap and zero rate.')


if __name__ == '__main__':
    triangle()
    complete_hypergraphs()
~~~~~~~

</details>

<a id="src-round7-quadratic-check-quadratic-py"></a>

<details>
<summary>round7/quadratic/check_quadratic.py</summary>

<!-- master-source round7/quadratic/check_quadratic.py 2968705757e44653d5c75ab11aa4388d6f19d114fae060b3d8ee20b69e2577b6 -->
~~~~~~~python
"""Check the closure amplification and the distinction between a fixed test suite and all systems."""

from itertools import combinations
from math import comb


def features(n):
    pairs = list(combinations(range(n), 2))
    return [1 | (x << 1) | sum(((x >> i) & (x >> j) & 1) << (1 + n + h)
                               for h, (i, j) in enumerate(pairs)) for x in range(1 << n)]


def bit_positions(mask):
    while mask:
        first = mask & -mask
        yield first.bit_length() - 1
        mask ^= first


def reduce(v, basis):
    while v and basis[v.bit_length() - 1]:
        v ^= basis[v.bit_length() - 1]
    return v


def independent(mask, rows, stop=None):
    basis = [0] * max(rows).bit_length()
    chosen = 0
    for x in bit_positions(mask):
        v = reduce(rows[x], basis)
        if v:
            basis[v.bit_length() - 1] = v
            chosen |= 1 << x
            if stop is not None and chosen.bit_count() == stop:
                break
    return chosen, basis


def dim2(k):
    return 1 + k + comb(k, 2)


def check_closure():
    rows = features(4)
    mask_all = (1 << 16) - 1
    closed = []
    closures = []
    for points in range(1 << 16):
        chosen, basis = independent(points, rows)
        hull = sum(1 << x for x, word in enumerate(rows) if not reduce(word, basis))
        assert hull & points == points
        if points:
            assert chosen.bit_count() >= dim2(points.bit_count().bit_length() - 1)
        closures.append(hull)
        if hull == points:
            closed.append(points)
    assert len(closed) == 43192
    table = 0x017f
    s = 1 + max(v.bit_count() for v in closed if not v & table or not v & (mask_all ^ table))
    max_out = 0
    for v in closed:
        for color in (table, mask_all ^ table):
            a = v & color
            missed = v & ~closures[a]
            max_out = max(max_out, missed.bit_count())
            assert missed.bit_count() <= 2 * (s - 1)
            retained = v.bit_count() - 2 * (s - 1)
            if retained > 0:
                assert a.bit_count() >= dim2(retained.bit_length() - 1)
    print(f'Four bits: {len(closures):,} subsets and {len(closed):,} closed sets; '
          f'table {table:#06x} first disperser threshold {s}, maximum outside a color closure {max_out}.')


def check_projection():
    # Every subset of F2^2 is a quadratic zero set. Test all clean-bucket choices
    # after projecting every colored legal F2^3 variety to two bits.
    rows = features(3)
    whole = (1 << 8) - 1
    legal = set()
    for v in range(1 << 8):
        _, basis = independent(v, rows)
        if all(bool(v & (1 << x)) == (reduce(word, basis) == 0) for x, word in enumerate(rows)):
            legal.add(v)
    maps = []
    for first in range(8):
        for second in range(8):
            fibers = [0] * 4
            for x in range(8):
                index = ((x & first).bit_count() & 1) + 2 * ((x & second).bit_count() & 1)
                fibers[index] |= 1 << x
            maps.append(fibers)
    count = pulls = 0
    for v in sorted(legal - {0}):
        best = min(maps, key=lambda fibers: sum((fiber & v) == 0 for fiber in fibers))
        empty = sum((fiber & v) == 0 for fiber in best)
        assert empty * v.bit_count() <= 16
        minority = v
        while True:
            clean = sum((1 << i) for i, f in enumerate(best) if f & v and not f & minority)
            assert clean.bit_count() >= 4 - empty - minority.bit_count()
            w = clean
            while True:
                lifted = v & sum(best[i] for i in bit_positions(w))
                assert lifted in legal and not lifted & minority and lifted.bit_count() >= w.bit_count()
                pulls += 1
                if not w:
                    break
                w = (w - 1) & clean
            count += 1
            if not minority:
                break
            minority = (minority - 1) & v
    print(f'Three-to-two-bit affine projection: {count:,} colored legal source varieties, '
          f'{pulls:,} clean-bucket pullbacks, all legal and all of the asserted color and size.')


def remainder(p, modulus):
    while p and p.bit_length() >= modulus.bit_length():
        p ^= modulus << (p.bit_length() - modulus.bit_length())
    return p


def field(m):
    for p in range((1 << m) + 1, 2 << m, 2):
        if all(remainder(p, d) for j in range(1, m // 2 + 1)
               for d in range(1 << j, 2 << j)):
            return p
    raise AssertionError('No irreducible modulus')


def multiply(a, b, modulus):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return remainder(out, modulus)


def small_bias_coefficients(D, r):
    m = 1
    while ((D + m - 1) // m - 1) * (1 << r) > 1 << m:
        m += 1
    modulus = field(m)
    q = 1 << m
    for alpha in range(q):
        # A packed coefficient mask v represents a polynomial over F_q, with its
        # m-bit chunks as coefficients. Compute the value on each binary unit.
        cols = []
        power = 1
        for j in range(D):
            if j and j % m == 0:
                power = multiply(power, alpha, modulus)
            cols.append(multiply(power, 1 << (j % m), modulus))
        translate = [sum(((value >> j) & 1) << i for i, value in enumerate(cols)) for j in range(m)]
        coefficients = [0]
        for unit in translate:
            coefficients += [mask ^ unit for mask in coefficients]
        for beta, mask in enumerate(coefficients):
            yield alpha, beta, mask


def test_list():
    n, s, r = 6, 20, 5
    rows = features(n)
    D = dim2(n)
    whole = (1 << len(rows)) - 1

    def table(coeff):
        return sum(((word & coeff).bit_count() & 1) << x for x, word in enumerate(rows))

    # Fix these systems independently of the seed. Both fibers of each linear form,
    # all one- and two-monomial checks, and two-equation products of the first checks.
    tests = {whole}
    for linear in range(1, 1 << n):
        word = table(linear << 1)
        tests.update((word, whole ^ word))
    checks = [table(1 << i) for i in range(1, D)]
    for left, right in combinations(checks, 2):
        word = left ^ right
        tests.update((word, whole ^ word, left & right, left & ~right,
                      ~left & right, whole & ~left & ~right))
    tests = sorted(v for v in tests if v.bit_count() >= s)
    k = (s // 2).bit_length() - 1
    assert r <= dim2(k)
    for v in tests:
        remain = v
        while remain.bit_count() >= 1 << k:
            chosen, _ = independent(remain, rows, r)
            assert chosen.bit_count() == r
            remain ^= chosen
        assert 2 * (v ^ remain).bit_count() >= v.bit_count()

    example = None
    passes = seeds = 0
    for a, b, coeff in small_bias_coefficients(D, r):
        seeds += 1
        qtable = table(coeff)
        majority = qtable if qtable.bit_count() >= len(rows) // 2 else whole ^ qtable
        assert majority.bit_count() >= s and (majority & qtable) in (0, majority)
        if all(16 * min((v & qtable).bit_count(), (v & ~qtable).bit_count()) >= v.bit_count()
               for v in tests):
            passes += 1
            if example is None:
                example = (a, b, coeff, majority.bit_count())
    assert passes > 0 and example is not None
    a, b, c, size = example
    print(f'Six bits: {passes:,} of {seeds:,} seeds achieve both 1/16 shares on all '
          f'{len(tests)} predeclared legal sets of size ≥{s}. First seed ({a},{b}), '
          f'quadratic coefficient mask {c:#x}, monochromatic one-equation fiber of size {size}.')


def arithmetic():
    n, s = 1024, 1024 ** 3
    k = (s // 2).bit_length() - 1
    r = dim2(k)
    # Exact integer version of 8*2^(-(3/16)*r) times 2^J_exponent < 1.
    exponent = max(j for j in range(r) if 16 * (3 + j) < 3 * r)
    assert (k, r, exponent) == (29, 436, 78)
    print(f'n={n}, s=n³: the conservative bound guarantees every fixed suite of '
          f'2^{exponent} tests has a common strongly splitting quadratic.')


if __name__ == '__main__':
    check_closure()
    check_projection()
    test_list()
    arithmetic()
~~~~~~~

</details>

<a id="src-round7-quadratic-quad-counterexample-cnf-py"></a>

<details>
<summary>round7/quadratic/quad_counterexample_cnf.py</summary>

<!-- master-source round7/quadratic/quad_counterexample_cnf.py 11285fad360641038de3f0ef3413e7f253a21714d436c00c533bbbdcc81e6467 -->
~~~~~~~python
"""Emit two DIMACS counterexample CNFs for the finite binary quadratic count-extractor predicate."""

from __future__ import annotations

import argparse
from io import StringIO
from itertools import combinations, product
from pathlib import Path


def monomials(n):
    """Square-free coefficient order: 1, x_i in order, then x_i*x_j for i<j."""
    return [0] + [1 << i for i in range(n)] + [
        (1 << i) | (1 << j) for i, j in combinations(range(n), 2)
    ]


class CircuitCNF:
    """Each non-input DIMACS variable has a unique value given the coefficient bits."""

    def __init__(self, input_count):
        self.input_count = input_count
        self.true = input_count + 1
        self.gates = []
        self.required = []

    @property
    def variables(self):
        return self.true + len(self.gates)

    def gate(self, op, a, b):
        if op == "and":
            if a == b or b == self.true:
                return a
            if a == self.true:
                return b
            if a == -b or a == -self.true or b == -self.true:
                return -self.true
        elif op == "xor":
            if a == b:
                return -self.true
            if a == -b:
                return self.true
            if abs(a) == self.true:
                return -b if a == self.true else b
            if abs(b) == self.true:
                return -a if b == self.true else a
        else:
            raise ValueError(f"Unknown operation {op}")
        self.gates.append((op, a, b))
        return self.variables

    def count(self, flags):
        """Little-endian binary sum, retaining the bit needed when all flags are one."""
        total = [-self.true] * len(flags).bit_length()
        for flag in flags:
            carry = flag
            for j, old in enumerate(total):
                total[j] = self.gate("xor", old, carry)
                if j + 1 < len(total):
                    carry = self.gate("and", old, carry)
        return total

    def at_least(self, flags, threshold):
        if threshold == 0:
            return self.true
        if threshold > len(flags):
            return -self.true
        comparison = self.true
        # When the next bit of the bound is zero, that bit being one suffices.
        for j, bit in enumerate(self.count(flags)):
            if threshold >> j & 1:
                comparison = self.gate("and", bit, comparison)
            else:
                comparison = -self.gate("and", -bit, -comparison)
        return comparison

    def clauses(self):
        yield (self.true,)
        for out, (op, a, b) in enumerate(self.gates, self.true + 1):
            if op == "and":
                yield (-out, a)
                yield (-out, b)
                yield (out, -a, -b)
            else:
                yield (a, b, -out)
                yield (-a, -b, -out)
                yield (a, -b, out)
                yield (-a, b, out)
        for lit in self.required:
            yield (lit,)

    def write(self, stream, description):
        clause_count = 1 + len(self.required) + sum(3 if op == "and" else 4 for op, _, _ in self.gates)
        stream.write(f"c {description}\n")
        stream.write("c first variables: equation-major, constant, singles, lexicographic i<j pairs\n")
        stream.write(f"p cnf {self.variables} {clause_count}\n")
        for clause in self.clauses():
            stream.write(" ".join(map(str, clause)) + " 0\n")

    def extend(self, coeff_word):
        values = [False] + [bool(coeff_word >> j & 1) for j in range(self.input_count)] + [True]
        for op, a, b in self.gates:
            x = values[abs(a)] != (a < 0)
            y = values[abs(b)] != (b < 0)
            values.append(x and y if op == "and" else x != y)
        return values


def validate(n, K, s, b, table):
    if any(type(v) is not int or v < 0 for v in (n, K, s, b)):
        raise ValueError("n, K, s and b must be nonnegative integers.")
    length = len(table)
    if not length or length & (length - 1) or length.bit_length() - 1 != n:
        raise ValueError("Table length must equal 2^n.")
    if any(bit not in "01" for bit in table):
        raise ValueError("The table must contain only 0 and 1 in increasing address order.")


def build(n, K, s, b, table, color):
    validate(n, K, s, b, table)
    if color not in (0, 1):
        raise ValueError("The deficient color must be 0 or 1.")
    slots = monomials(n)
    D = len(slots)
    cnf = CircuitCNF(K * D)
    members = [cnf.true] * len(table)
    for j in range(K):
        # Boolean subset/zeta transform: at row x, XOR all ANF coefficients
        # whose variable supports are subsets of x. Higher-degree coefficients vanish.
        evaluations = [-cnf.true] * len(table)
        for t, mask in enumerate(slots):
            evaluations[mask] = 1 + j * D + t
        for i in range(n):
            stride = 1 << i
            for start in range(0, len(table), 2 * stride):
                for x in range(start + stride, start + 2 * stride):
                    evaluations[x] = cnf.gate("xor", evaluations[x], evaluations[x - stride])
        for x, value in enumerate(evaluations):
            members[x] = cnf.gate("and", members[x], -value)
    colored = [flag for flag, bit in zip(members, table) if bit == str(color)]
    cnf.required = [cnf.at_least(members, s), -cnf.at_least(colored, b)]
    return cnf


def direct_counts(n, K, table, coeff_word):
    """Independently substitute each assignment in each displayed ANF, without a zeta transform."""
    counts = [0, 0]
    for x, color in enumerate(table):
        p = coeff_word
        present = True
        for _ in range(K):
            value = p & 1
            p >>= 1
            for i in range(n):
                value ^= (p & 1) * ((x >> i) & 1)
                p >>= 1
            for i, j in combinations(range(n), 2):
                value ^= (p & 1) * ((x >> i) & 1) * ((x >> j) & 1)
                p >>= 1
            if value:
                present = False
                break
        if present:
            counts[int(color)] += 1
    return counts


def parse_emitted(text):
    header = None
    clauses = []
    for line in text.splitlines():
        fields = line.split()
        if not fields or fields[0] == "c":
            continue
        if fields[0] == "p":
            assert header is None and fields[1] == "cnf"
            header = tuple(map(int, fields[2:]))
        else:
            literals = tuple(map(int, fields))
            assert literals[-1] == 0 and all(literals[:-1])
            clauses.append(literals[:-1])
    assert header is not None and len(clauses) == header[1]
    assert all(abs(lit) <= header[0] for clause in clauses for lit in clause)
    return clauses


def dpll(clauses, initial=()):
    """Complete tiny solver used only by --self-test."""
    def search(current, model):
        while current:
            if any(not c for c in current):
                return None
            unit = next((c[0] for c in current if len(c) == 1), None)
            if unit is None:
                branch = min(current, key=len)[0]
                first = search(current + [(branch,)], model.copy())
                return first if first is not None else search(current + [(-branch,)], model.copy())
            model[abs(unit)] = unit > 0
            current = [tuple(lit for lit in c if lit != -unit) for c in current if unit not in c]
        return model

    return search(clauses + [(lit,) for lit in initial], {})


def self_test():
    # Independent complete truth-table check of the signed gates' Tseitin uniqueness.
    for op, sa, sb in product(("and", "xor"), (-1, 1), (-1, 1)):
        cnf = CircuitCNF(2)
        z = cnf.gate(op, sa, 2 * sb)
        clauses = list(cnf.clauses())
        for coeff in range(4):
            expected = cnf.extend(coeff)[z]
            fixed = [j if coeff >> (j - 1) & 1 else -j for j in (1, 2)]
            assert (dpll(clauses, fixed + [z]) is not None) == expected
            assert (dpll(clauses, fixed + [-z]) is not None) != expected

    cases = []
    for n, K in ((0, 0), (0, 1), (1, 0), (1, 1), (2, 1)):
        N = 1 << n
        for word in range(1 << N):
            table = "".join(str(word >> x & 1) for x in range(N))
            for s, b in product(range(N + 2), range(N + 2)):
                cases.append((n, K, s, b, table))
    cases.extend(((2, 2, 3, 1, "0110"), (2, 2, 2, 1, "0110"), (3, 1, 5, 2, "10010110")))
    assignments = 0
    for n, K, s, b, table in cases:
        systems = [direct_counts(n, K, table, w) for w in range(1 << (K * len(monomials(n))))]
        for color in (0, 1):
            cnf = build(n, K, s, b, table, color)
            stream = StringIO()
            cnf.write(stream, "self-test")
            clauses = parse_emitted(stream.getvalue())
            for word, counts in enumerate(systems):
                vals = cnf.extend(word)
                assert all(any(vals[abs(z)] != (z < 0) for z in c) for c in clauses[:-2])
                accepted = all(vals[abs(c[0])] != (c[0] < 0) for c in clauses[-2:])
                assert accepted == (sum(counts) >= s and counts[color] < b)
                assignments += 1

    solved = 0
    for n, K, s, b, table in [(2, 1, 3, 1, "0110"), (2, 1, 2, 1, "0110"),
                               (2, 2, 3, 2, "0110"), (2, 2, 4, 2, "0110"),
                               (2, 0, 1, 1, "0000"), (0, 1, 0, 1, "1")]:
        for color in (0, 1):
            cnf = build(n, K, s, b, table, color)
            text = StringIO()
            cnf.write(text, "solver fixture")
            model = dpll(parse_emitted(text.getvalue()))
            all_counts = (direct_counts(n, K, table, w) for w in range(1 << cnf.input_count))
            exists = any(sum(c) >= s and c[color] < b for c in all_counts)
            assert (model is not None) == exists
            if model is not None:
                w = sum(int(model.get(i, False)) << (i - 1) for i in range(1, 1 + cnf.input_count))
                counts = direct_counts(n, K, table, w)
                assert sum(counts) >= s and counts[color] < b
            solved += 1

    # An earlier independent closure audit gave this four-variable witness.
    table = "".join(str(0x017F >> x & 1) for x in range(16))
    D = len(monomials(4))
    coeff = sum(mask << (j * D) for j, mask in enumerate((0x7E1, 0x772, 0x5F4, 0x3F8)))
    assert direct_counts(4, 4, table, coeff) == [7, 0]
    for color, expected in ((0, False), (1, True)):
        cnf = build(4, 4, 7, 1, table, color)
        vals = cnf.extend(coeff)
        assert all(any(vals[abs(z)] != (z < 0) for z in c) for c in cnf.clauses()) == expected
    print(f"Passed {assignments:,} coefficient/color cases against direct counts, signed-gate unique-extension "
          f"checks, {solved} complete tiny DPLL decisions, and the four-bit 0x017f seven-row witness.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--n", type=int, help="number of input bits")
    ap.add_argument("--K", "--k", dest="K", type=int, help="maximum number of quadratic equations")
    ap.add_argument("--s", type=int, help="minimum variety cardinality")
    ap.add_argument("--b", type=int, help="required number of each color")
    inp = ap.add_mutually_exclusive_group()
    inp.add_argument("--table", help="binary truth table in increasing row-address order")
    inp.add_argument("--table-file", type=Path, help="ASCII binary truth table; whitespace is ignored")
    ap.add_argument("--out-prefix", type=Path, help="prefix for .color0.cnf and .color1.cnf")
    args = ap.parse_args()
    if args.self_test:
        if any(x is not None for x in (args.n, args.K, args.s, args.b, args.table, args.table_file, args.out_prefix)):
            ap.error("--self-test takes no instance arguments")
        self_test()
        return
    if any(x is None for x in (args.n, args.K, args.s, args.b, args.out_prefix)):
        ap.error("supply --n, --K, --s, --b and --out-prefix")
    if args.table is None and args.table_file is None:
        ap.error("supply --table or --table-file")
    try:
        table = args.table
        if args.table_file is not None:
            table = "".join(args.table_file.read_text(encoding="ascii").split())
        validate(args.n, args.K, args.s, args.b, table)
        for color in (0, 1):
            path = Path(str(args.out_prefix) + f".color{color}.cnf")
            cnf = build(args.n, args.K, args.s, args.b, table, color)
            with path.open("w", encoding="ascii", newline="\n") as output:
                cnf.write(output, f"n={args.n} K={args.K} size>={args.s} color{color}<{args.b}")
            print(path)
    except (ValueError, OSError) as err:
        ap.error(str(err))


if __name__ == "__main__":
    main()
~~~~~~~

</details>
