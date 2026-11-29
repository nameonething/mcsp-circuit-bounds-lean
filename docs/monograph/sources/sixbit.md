[Contents](../README.md) · [Verification ledger](../verification.md) · [All source groups](../README.md#embedded-sources-and-certificates)

# Embedded sources in `sixbit/`

- [`sixbit/sixbit_certificate.json`](#src-sixbit-sixbit-certificate-json)
- [`sixbit/sixbit_closure.py`](#src-sixbit-sixbit-closure-py)
- [`sixbit/sixbit_robust.py`](#src-sixbit-sixbit-robust-py)
- [`sixbit/sixbit_robust_certificate.json`](#src-sixbit-sixbit-robust-certificate-json)

<a id="src-sixbit-sixbit-certificate-json"></a>

<details>
<summary>sixbit/sixbit_certificate.json</summary>

<!-- master-source sixbit/sixbit_certificate.json c7e456b458c39e6f566f17072fb5a4c2c8618f23481bdef981039c2f86ec54db -->
~~~~~~~json
{
  "n": 6,
  "table": "0xc2f161c47adf83b0",
  "first_disperser_threshold": 24,
  "colors": [
    {
      "color": 0,
      "color_class_size": 32,
      "feature_rank": 22,
      "outside_rows_represented": 32,
      "forbidden_representations": 32768,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          -1
        ],
        [
          14,
          8
        ],
        [
          13,
          10
        ],
        [
          12,
          11
        ],
        [
          11,
          12
        ],
        [
          10,
          13
        ],
        [
          9,
          14
        ],
        [
          8,
          14
        ]
      ],
      "largest_monochromatic_variety": 23,
      "zero_set_mask": "0x390e1e3284205849",
      "equation_masks": [
        "0x38eb2",
        "0x231694",
        "0x19ff68"
      ]
    },
    {
      "color": 1,
      "color_class_size": 32,
      "feature_rank": 22,
      "outside_rows_represented": 32,
      "forbidden_representations": 32768,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          6
        ],
        [
          14,
          8
        ],
        [
          13,
          9
        ],
        [
          12,
          11
        ],
        [
          11,
          12
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ],
        [
          8,
          13
        ]
      ],
      "largest_monochromatic_variety": 23,
      "zero_set_mask": "0xc09061c47a4883b0",
      "equation_masks": [
        "0x6e019",
        "0x398742",
        "0x245880"
      ]
    }
  ]
}
~~~~~~~

</details>

<a id="src-sixbit-sixbit-closure-py"></a>

<details>
<summary>sixbit/sixbit_closure.py</summary>

<!-- master-source sixbit/sixbit_closure.py e59918ae82a6ab014164512f3f5c4f6b73732daecc87e4c77546daa27bad3f7c -->
~~~~~~~python
"""Exact six-variable quadratic-disperser boundary by binary linear algebra and bitset subset transforms."""

from __future__ import annotations

import argparse
from itertools import combinations
import json
from pathlib import Path


def rem(x, modulus):
    while x and x.bit_length() >= modulus.bit_length():
        x ^= modulus << (x.bit_length() - modulus.bit_length())
    return x


def mul(x, y):
    out = 0
    while y:
        if y & 1:
            out ^= x
        y >>= 1
        x <<= 1
    return rem(out, 0x43)


def trace(x):
    s = 0
    for _ in range(6):
        s ^= x
        x = mul(x, x)
    assert s in (0, 1)
    return s


def make_table():
    assert all(rem(0x43, d) for degree in range(1, 4) for d in range(1 << degree, 2 << degree))
    word = 0
    for x in range(64):
        x2 = mul(x, x)
        x3 = mul(x, x2)
        x7 = mul(x3, mul(x2, x2))
        word |= trace(mul(3, x7) ^ mul(2, x3)) << x
    coefficients = [(word >> x) & 1 for x in range(64)]
    for j in range(6):
        for x in range(64):
            if x & (1 << j):
                coefficients[x] ^= coefficients[x ^ (1 << j)]
    assert max(x.bit_count() for x in range(64) if coefficients[x]) == 3
    return word


def points(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def features(x):
    return 1 | (x << 1) | sum(((x >> i) & (x >> j) & 1) << (7 + k)
                              for k, (i, j) in enumerate(combinations(range(6), 2)))


def represent(x, basis):
    witness = 0
    while x and basis[x.bit_length() - 1] is not None:
        row, idx = basis[x.bit_length() - 1]
        x ^= row
        witness ^= idx
    return x, witness


def make_basis(rows):
    basis = [None] * 22
    kernel = []
    for i, row in enumerate(rows):
        rest, w = represent(row, basis)
        w ^= 1 << i
        if rest:
            basis[rest.bit_length() - 1] = (rest, w)
        else:
            kernel.append(w)
    return basis, kernel


def xor_values(rows):
    values = [0]
    for row in rows:
        values.extend([v ^ row for v in values])
    return values


def forbidden_masks(main, others):
    rows = [features(x) for x in main]
    basis, kernel = make_basis(rows)
    p = len(rows) // 2
    low_mask = (1 << p) - 1
    left_values, right_values = xor_values(rows[:p]), xor_values(rows[p:])
    zero = [0]
    for w in kernel:
        zero.extend([t ^ w for t in zero])
    assert len(set(zero)) == 1 << len(kernel)
    forbidden = []
    outside_represented = 0
    for x in others:
        rest, part = represent(features(x), basis)
        if not rest:
            group = [part ^ t for t in zero]
            assert all(left_values[w & low_mask] ^ right_values[w >> p] == features(x) for w in group)
            forbidden.extend(group)
            outside_represented += 1
    assert 0 not in forbidden and len(set(forbidden)) == len(forbidden)
    return forbidden, len(rows) - len(kernel), outside_represented


def right_containments(width, weight):
    """Bit i of each result says right choice i contains the indexed support."""
    choices = [v for v in range(1 << width) if v.bit_count() == weight]
    options = (1 << len(choices)) - 1
    raw = [bytearray((len(choices) + 7) // 8) for _ in range(width)]
    for i, v in enumerate(choices):
        for j in points(v):
            raw[j][i >> 3] |= 1 << (i & 7)
    single = [int.from_bytes(buf, "little") for buf in raw]
    contain = [options] + [0] * ((1 << width) - 1)
    for v in range(1, len(contain)):
        low = v & -v
        contain[v] = contain[v ^ low] & single[low.bit_length() - 1]
    return choices, options, contain


def maximum_left(main_count, forbidden, right_weight):
    p = main_count // 2
    low_mask = (1 << p) - 1
    options, all_right, right_contain = right_containments(main_count - p, right_weight)
    bad = [0] * (1 << p)
    for support in forbidden:
        bad[support & low_mask] |= right_contain[support >> p]
    # For left selection L, union the right choices forbidden by every f_left subset of L.
    for j in range(p):
        stride = 1 << j
        for start in range(stride, len(bad), 2 * stride):
            for i in range(start, start + stride):
                if bad[i] != all_right:
                    bad[i] |= bad[i - stride]
    best_weight = -1
    selected = None
    for left, excluded in enumerate(bad):
        if excluded != all_right and left.bit_count() > best_weight:
            allowed = all_right ^ excluded
            right_index = (allowed & -allowed).bit_length() - 1
            selected = left | (options[right_index] << p)
            best_weight = left.bit_count()
    return best_weight, selected


def equations(selected):
    basis, _ = make_basis([features(x) for x in selected])
    eqs = []
    for j, pivot in enumerate(basis):
        if pivot is not None:
            continue
        q = 1 << j
        for i, item in enumerate(basis):
            if item is not None and (item[0] & q).bit_count() % 2:
                q ^= 1 << i
        eqs.append(q)
    while len(eqs) > 6:
        syndromes = {sum(((features(x) & q).bit_count() % 2) << i for i, q in enumerate(eqs))
                     for x in range(64)}
        miss = next(w for w in range(1, 65) if w not in syndromes)
        j = miss.bit_length() - 1
        eqs = [q ^ (eqs[j] if miss >> i & 1 else 0) for i, q in enumerate(eqs) if i != j]
    actual = [x for x in range(64) if all((features(x) & q).bit_count() % 2 == 0 for q in eqs)]
    assert actual == sorted(selected)
    return eqs


def small_crosscheck():
    # A subset of the four-bit cube containing actual Veronese dependencies.
    main = [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11]
    others = [x for x in range(16) if x not in main]
    forbidden, _, _ = forbidden_masks(main, others)
    assert forbidden
    p = len(main) // 2
    direct = [-1] * (len(main) - p + 1)
    for selected in range(1 << len(main)):
        basis, _ = make_basis([features(main[j]) for j in points(selected)])
        safe = all(represent(features(x), basis)[0] for x in others)
        assert safe == all(selected & f != f for f in forbidden)
        if safe:
            t = (selected >> p).bit_count()
            direct[t] = max(direct[t], (selected & ((1 << p) - 1)).bit_count())
    for t, answer in enumerate(direct):
        assert maximum_left(len(main), forbidden, t)[0] == answer


def solve_color(table, color):
    main = [x for x in range(64) if table >> x & 1 == color]
    other = [x for x in range(64) if table >> x & 1 != color]
    forbidden, rank, outside_represented = forbidden_masks(main, other)
    p = len(main) // 2
    best, witness = -1, None
    slices = []
    for t in reversed(range(len(main) - p + 1)):
        # The unexamined slices are bounded by their whole left half plus t.
        if p + t <= best:
            break
        maximum, selected = maximum_left(len(main), forbidden, t)
        slices.append([t, maximum])
        if maximum >= 0 and maximum + t > best:
            best, witness = maximum + t, selected
    assert witness is not None and witness.bit_count() == best
    selected = [main[i] for i in points(witness)]
    eqs = equations(selected)
    return {
        "color": color, "color_class_size": len(main), "feature_rank": rank,
        "outside_rows_represented": outside_represented, "forbidden_representations": len(forbidden),
        "right_weight_and_maximum_left_weight": slices, "largest_monochromatic_variety": best,
        "zero_set_mask": hex(sum(1 << x for x in selected)),
        "equation_masks": [hex(q) for q in eqs],
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write-certificate", type=Path, help="Write recomputed boundary data as JSON.")
    args = ap.parse_args()
    small_crosscheck()
    table = make_table()
    assert table == 0xc2f161c47adf83b0 and table.bit_count() == 32
    cs = []
    for color in (0, 1):
        c = solve_color(table, color)
        cs.append(c)
        print(f"Color {color}: rank {c['feature_rank']}, {c['forbidden_representations']:,} "
              f"representations, largest certified variety {c['largest_monochromatic_variety']}, "
              f"equations {c['equation_masks']}", flush=True)
    cutoff = 1 + max(c['largest_monochromatic_variety'] for c in cs)
    result = {"n": 6, "table": hex(table), "first_disperser_threshold": cutoff, "colors": cs}
    if args.write_certificate:
        args.write_certificate.write_text(json.dumps(result, indent=2) + "\n", encoding="ascii")
    else:
        stored = json.loads(Path(__file__).with_name("sixbit_certificate.json").read_text(encoding="ascii"))
        assert result == stored
    k = min(len(c["equation_masks"]) for c in cs if c["largest_monochromatic_variety"] == cutoff - 1)
    print(f"First threshold over every allowed system with K >= {k}: {cutoff}.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-sixbit-sixbit-robust-py"></a>

<details>
<summary>sixbit/sixbit_robust.py</summary>

<!-- master-source sixbit/sixbit_robust.py 4505cd5325b49161d986d8d5189cc8fd9b00702bc68edb64eadfedfb41a8b0ea -->
~~~~~~~python
"""Exact two-of-each-color threshold for the six-bit cubic in sixbit_closure.py."""

import argparse
import json
from pathlib import Path

from sixbit_closure import (
    equations, features, make_basis, make_table, maximum_left, points, represent, solve_color, xor_values,
)


def symmetries(table):
    # Only these two explicit affine automorphisms up to output complement are needed.
    data = [(9, (48, 20, 53, 51, 50, 27)), (16, (41, 47, 44, 8, 16, 32))]
    actions = []
    for offset, cols in data:
        perm = []
        for x in range(64):
            y = offset
            for j in points(x):
                y ^= cols[j]
            perm.append(y)
        assert len(set(perm)) == 64
        assert all((table >> x ^ table >> perm[x]) & 1 for x in range(64))
        actions.append(perm)
    remain = set(range(64))
    orbits = []
    while remain:
        seen = set()
        pending = [min(remain)]
        while pending:
            x = pending.pop()
            if x not in seen:
                seen.add(x)
                pending.extend(p[x] for p in actions)
        remain -= seen
        orbits.append(sorted(seen))
    return orbits


def solve_exception(table, orbit):
    z = orbit[0]
    color = (table >> z) & 1
    main = [x for x in range(64) if table >> x & 1 != color]
    forbidden_points = [x for x in range(64) if table >> x & 1 == color and x != z]
    rows = [features(x) for x in main]
    basis, kernel = make_basis(rows)
    p = len(main) // 2
    low_mask = (1 << p) - 1
    left_values, right_values = xor_values(rows[:p]), xor_values(rows[p:])
    choices = [0]
    for w in kernel:
        choices.extend([u ^ w for u in choices])
    forbidden = []
    for o in forbidden_points:
        for target in (features(o), features(o) ^ features(z)):
            rest, u = represent(target, basis)
            if not rest:
                group = [u ^ w for w in choices]
                assert all(left_values[w & low_mask] ^ right_values[w >> p] == target for w in group)
                forbidden.extend(group)
    assert len(forbidden) == len(set(forbidden)) == 62 * 1024 and 0 not in forbidden
    best, witness = -1, None
    slices = []
    for t in reversed(range(len(main) - p + 1)):
        if p + t <= best:
            break
        maximum, selected = maximum_left(len(main), forbidden, t)
        slices.append([t, maximum])
        if maximum >= 0 and maximum + t > best:
            best, witness = maximum + t, selected
    selected = [main[i] for i in points(witness)] + [z]
    eqs = equations(selected)
    assert len(selected) == best + 1 and sum((table >> x & 1) == color for x in selected) == 1
    return {"exception": z, "exception_color": color, "orbit": orbit, "largest_one_exception_variety": best + 1,
            "right_weight_and_maximum_left_weight": slices,
            "zero_set_mask": hex(sum(1 << x for x in selected)), "equations": [hex(q) for q in eqs]}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write-certificate", type=Path, help="Write recomputed results as JSON.")
    args = ap.parse_args()
    table = make_table()
    result = []
    for orbit in symmetries(table):
        entry = solve_exception(table, orbit)
        result.append(entry)
        print(f"Exception {orbit[0]:2d}, orbit of {len(orbit)}: maximum {entry['largest_one_exception_variety']}.",
              flush=True)
    mono = max(solve_color(table, color)["largest_monochromatic_variety"] for color in (0, 1))
    cutoff = 1 + max(mono, max(e["largest_one_exception_variety"] for e in result))
    answer = {"n": 6, "b": 2, "table": hex(table), "first_extractor_threshold": cutoff, "orbits": result}
    if args.write_certificate:
        args.write_certificate.write_text(json.dumps(answer, indent=2) + "\n", encoding="ascii")
    else:
        stored = json.loads(Path(__file__).with_name("sixbit_robust_certificate.json").read_text(encoding="ascii"))
        assert answer == stored
    k = min(len(e["equations"]) for e in result if e["largest_one_exception_variety"] == cutoff - 1)
    print(f"First threshold for two points of each color at K >= {k}: {cutoff}.")


if __name__ == "__main__":
    main()
~~~~~~~

</details>

<a id="src-sixbit-sixbit-robust-certificate-json"></a>

<details>
<summary>sixbit/sixbit_robust_certificate.json</summary>

<!-- master-source sixbit/sixbit_robust_certificate.json 67f3c4f173f32eff0827800cd236d3d93e5f7b29119fb921cb727ab2b37801a2 -->
~~~~~~~json
{
  "n": 6,
  "b": 2,
  "table": "0xc2f161c47adf83b0",
  "first_extractor_threshold": 26,
  "orbits": [
    {
      "exception": 0,
      "exception_color": 0,
      "orbit": [
        0,
        9,
        10,
        16,
        46,
        49,
        55,
        59
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          7
        ],
        [
          14,
          8
        ],
        [
          13,
          9
        ],
        [
          12,
          10
        ],
        [
          11,
          12
        ],
        [
          10,
          12
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x82c061c45a5e8191",
      "equations": [
        "0x2659a2",
        "0x20c904",
        "0x198240"
      ]
    },
    {
      "exception": 1,
      "exception_color": 0,
      "orbit": [
        1,
        35,
        54,
        57
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          6
        ],
        [
          14,
          9
        ],
        [
          13,
          10
        ],
        [
          12,
          11
        ],
        [
          11,
          12
        ],
        [
          10,
          12
        ],
        [
          9,
          13
        ],
        [
          8,
          13
        ]
      ],
      "zero_set_mask": "0x42f161c452c98032",
      "equations": [
        "0x22536b",
        "0x7f004",
        "0x26b250"
      ]
    },
    {
      "exception": 2,
      "exception_color": 0,
      "orbit": [
        2,
        13,
        29,
        63
      ],
      "largest_one_exception_variety": 25,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          6
        ],
        [
          14,
          7
        ],
        [
          13,
          8
        ],
        [
          12,
          10
        ],
        [
          11,
          13
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ]
      ],
      "zero_set_mask": "0xc01061c47a5b8334",
      "equations": [
        "0x1ec07d",
        "0x398742",
        "0x245880"
      ]
    },
    {
      "exception": 3,
      "exception_color": 0,
      "orbit": [
        3,
        22,
        26,
        28,
        36,
        39,
        45,
        61
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          5
        ],
        [
          14,
          7
        ],
        [
          13,
          9
        ],
        [
          12,
          11
        ],
        [
          11,
          12
        ],
        [
          10,
          12
        ],
        [
          9,
          14
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x82d1614068dc81b8",
      "equations": [
        "0x247499",
        "0x3946c4"
      ]
    },
    {
      "exception": 4,
      "exception_color": 1,
      "orbit": [
        4,
        38,
        51,
        60
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          -1
        ],
        [
          14,
          8
        ],
        [
          13,
          10
        ],
        [
          12,
          11
        ],
        [
          11,
          11
        ],
        [
          10,
          12
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x310e1e3a84205859",
      "equations": [
        "0x2e81e2",
        "0xe19c4",
        "0x2d0f50"
      ]
    },
    {
      "exception": 5,
      "exception_color": 1,
      "orbit": [
        5,
        12,
        15,
        21,
        43,
        50,
        52,
        62
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          -1
        ],
        [
          14,
          8
        ],
        [
          13,
          9
        ],
        [
          12,
          10
        ],
        [
          11,
          11
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x31068c1b84205c6b",
      "equations": [
        "0x231694",
        "0x47538"
      ]
    },
    {
      "exception": 6,
      "exception_color": 0,
      "orbit": [
        6,
        19,
        25,
        31,
        33,
        34,
        40,
        56
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          7
        ],
        [
          14,
          8
        ],
        [
          13,
          10
        ],
        [
          12,
          11
        ],
        [
          11,
          12
        ],
        [
          10,
          12
        ],
        [
          9,
          14
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x82f061c062cc81f0",
      "equations": [
        "0x6e019",
        "0x7f004",
        "0x1c2240"
      ]
    },
    {
      "exception": 7,
      "exception_color": 1,
      "orbit": [
        7,
        8,
        24,
        58
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          -1
        ],
        [
          14,
          7
        ],
        [
          13,
          9
        ],
        [
          12,
          11
        ],
        [
          11,
          11
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x2d089a3b842048cd",
      "equations": [
        "0x22cca2",
        "0x71638"
      ]
    },
    {
      "exception": 11,
      "exception_color": 0,
      "orbit": [
        11,
        17,
        30,
        41
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          6
        ],
        [
          14,
          9
        ],
        [
          13,
          10
        ],
        [
          12,
          11
        ],
        [
          11,
          12
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ],
        [
          8,
          13
        ]
      ],
      "zero_set_mask": "0xc29161c47a4888b0",
      "equations": [
        "0x3d8609",
        "0x2659a2",
        "0x1f3e90"
      ]
    },
    {
      "exception": 14,
      "exception_color": 0,
      "orbit": [
        14,
        20,
        27,
        44
      ],
      "largest_one_exception_variety": 23,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          6
        ],
        [
          14,
          8
        ],
        [
          13,
          9
        ],
        [
          12,
          10
        ],
        [
          11,
          11
        ],
        [
          10,
          12
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ],
        [
          7,
          14
        ]
      ],
      "zero_set_mask": "0x42b161c462c340b0",
      "equations": [
        "0x5c239",
        "0x1e1d92",
        "0x7f004"
      ]
    },
    {
      "exception": 18,
      "exception_color": 1,
      "orbit": [
        18,
        32,
        47,
        48
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          -1
        ],
        [
          14,
          7
        ],
        [
          13,
          9
        ],
        [
          12,
          11
        ],
        [
          11,
          11
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x2d0e883b8524184a",
      "equations": [
        "0x231863",
        "0x134b4",
        "0x71008"
      ]
    },
    {
      "exception": 23,
      "exception_color": 1,
      "orbit": [
        23,
        37,
        42,
        53
      ],
      "largest_one_exception_variety": 24,
      "right_weight_and_maximum_left_weight": [
        [
          16,
          -1
        ],
        [
          15,
          -1
        ],
        [
          14,
          7
        ],
        [
          13,
          8
        ],
        [
          12,
          10
        ],
        [
          11,
          11
        ],
        [
          10,
          13
        ],
        [
          9,
          13
        ],
        [
          8,
          14
        ]
      ],
      "zero_set_mask": "0x2d040c3a85a0744e",
      "equations": [
        "0x62197",
        "0x187b58",
        "0x1c0b60"
      ]
    }
  ]
}
~~~~~~~

</details>
