"""Check the stitched feedback layout, the source translations and the interpolation tradeoff."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
if not (HERE/'check_global_rows.py').exists():
    sys.path.insert(0, str(HERE.parent/'all-row-cutoffs'))
from check_global_rows import ip_core, pad
from check_feedback import coefficients


def apply_labels(rows, index):
    out = [()] * len(rows)
    for v, row in enumerate(rows):
        out[index[v]] = tuple(sorted(index[u] for u in row))
    return out


def interleaved_layout(t, x, y, positives, neutrals):
    core, runs, _ = pad(ip_core(t, x, y), positives, neutrals)
    rows = core.rows()
    start, width, count = runs[-1]
    assert width == 24 and count == neutrals and start % 8 == 0
    assignment = list(range(len(rows)))
    for j in range(count):
        origin = start + width*j
        old_u, old_v = origin+4, origin+16
        half_u = next(half for half in rows[old_u] if any(a in rows[old_v] for a in rows[half]))
        half_v = next(half for half in rows[old_v] if half in rows[half_u])
        order = [old_u, old_v, half_u, half_v]
        order += [v for v in range(origin, origin+width) if v not in order]
        for i, v in enumerate(order):
            assignment[v] = origin+i
    return apply_labels(rows, assignment), start


def graph_interfaces():
    t, positives, neutrals = 4, 2, 3
    base, start = interleaved_layout(t, 0, 0, positives, neutrals)
    c0 = coefficients(base)
    masks = []
    for x, y in ((1, 0), (0, 1)):
        rows, _ = interleaved_layout(t, x, y, positives, neutrals)
        masks.append({i: a ^ b for i, (a, b) in enumerate(zip(c0, coefficients(rows))) if a != b})
    count = 0
    for x, y in product(range(1 << t), repeat=2):
        rows, h = interleaved_layout(t, x, y, positives, neutrals)
        assert start == h
        expected = c0[:]
        for v, mask in zip((x, y), masks):
            for j in range(t):
                if v >> j & 1:
                    for i, value in mask.items():
                        expected[i+384*j] ^= value
        for bits in range(1 << neutrals):
            assignment = list(range(len(rows)))
            word = expected[:]
            for j in range(neutrals):
                if bits >> j & 1:
                    index = start + 24*j + 2
                    assignment[index], assignment[index+1] = index+1, index
                    for i, value in ((0,7),(3,7),(6,3),(9,3)):
                        word[3*start+72*j+i] ^= value
            assert word == coefficients(apply_labels(rows, assignment))
            count += 1
    print(f'{count} complete padded input/switch graphs; two source coefficient masks of sizes '
          f'{len(masks[0])},{len(masks[1])} with shift 384 and one padding mask with shift 72.')


def interpolate(values, at, target, p):
    if p:
        val = 1
        for x in values - {target}:
            val = val * (at-x) * pow((target-x) % p, -1, p) % p
        return val
    val = Fraction(1)
    for x in values - {target}:
        val *= Fraction(at-x, target-x)
    return val


def exact_degree(values, p):
    coefs = list(values)
    for i in range((len(values)-1).bit_length()):
        for x in range(len(values)):
            if x & (1 << i):
                coefs[x] -= coefs[x ^ (1 << i)]
    return max((x.bit_count() for x, c in enumerate(coefs) if (c % p if p else c)), default=0)


def alphabet_checks():
    tests = 0
    for p in (0, 2, 3, 5, 7):
        size = 32
        for seed in range(7):
            def first(x):
                ans = ((x >> 1) & 1) + (1+seed % 2) * ((x >> 3) & 1)
                return ans % p if p else ans
            alphabet = {first(x) for x in range(size)}
            def second(x, a):
                val = ((x & 1) & ((x >> 2) & 1)) + ((x >> ((a+seed) % 5)) & 1)
                return val % p if p else val
            options = {a: {second(x, a) for x in range(size) if first(x) == a}
                       for a in alphabet}
            output = lambda a,b: int((a + 2*b + seed) % 3 == 0)
            cost = max(len(alphabet)-1+2*(len(v)-1) for v in options.values())
            vals = [output(first(x), second(x, first(x))) for x in range(size)]
            assert exact_degree(vals, p) <= cost
            for x, expected in enumerate(vals):
                value = sum(output(a, b) * interpolate(alphabet, first(x), a, p)
                            * interpolate(options[a], second(x,a), b, p)
                            for a in alphabet for b in options[a])
                assert (value % p if p else value) == expected
                tests += 1
    print(f'{tests} exact adaptive interpolation identities over the rationals and four prime fields.')


if __name__ == '__main__':
    graph_interfaces()
    alphabet_checks()
