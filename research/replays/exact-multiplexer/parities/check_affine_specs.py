"""Independent finite checks of affine table synthesis and its ordinary gate lists."""
from itertools import combinations, product
from random import Random
from parity_completion import BinaryField, QuadraticField, absolute_trace, add_binary, complete, power
from parity_gates import Circuit, gate_list


def parity(table, rows):
    return [(table & a).bit_count() % 2 for a in rows]


def small_profile():
    # Every function of two of three variables has at most one full-basis gate.
    easy = set()
    for i, j in combinations(range(3), 2):
        for op in range(16):
            easy.add(sum(((op >> (((x >> i) & 1)+2*((x >> j) & 1))) & 1) << x for x in range(8)))
    all_masks = range(1, 256)
    from collections import Counter
    rank_two = set()
    for i, j in combinations(all_masks, 2):
        rank_two.add(tuple(sorted((i, j, i ^ j))))
    counts = Counter()
    parity_three = sum((x.bit_count()%2)<<x for x in range(8))
    for i, j, _ in rank_two:
        image={tuple(parity(t, [i,j])) for t in easy}
        counts[len(image)] += 1
        assert tuple(parity(parity_three,[i,j])) in image
    star=[1 | (1 << (1<<i)) for i in range(3)]
    assert parity(parity_three,star)==[1,1,1]
    assert all(parity(t,star)!=[1,1,1] for t in easy)
    assert sum(counts.values()) == 10795
    print("All 10,795 rank-two projections of the three-input one-gate tables:", dict(sorted(counts.items())))


def arithmetic():
    checked = 0
    for bits in (1, 2, 3):
        base = BinaryField(bits)
        field = QuadraticField(base)
        assert absolute_trace(base, field.c) == 1
        for x in range(field.order):
            assert absolute_trace(field, x) in (0,1)
            if x:
                assert power(field, x, field.order-1) == 1
            for y in range(field.order):
                assert field.mul(x,y) == field.mul(y,x)
                assert field.mul(x,y ^ 3) == (field.mul(x,y) ^ field.mul(x,3))
                checked += 1
    print(checked, "field products passed the direct checks.")


def main():
    arithmetic()
    small_profile()
    random = Random(284)
    total_rows = total_gates = partial = right_inverses = collisions = max_buckets = 0
    for n, d, repetitions in [(3,2,4),(4,3,4),(5,6,5),(6,8,5),(7,9,3),(8,13,3)]:
        N = 1 << n
        for case in range(repetitions):
            rows, basis = [], {}
            while len(rows) < d:
                if not rows and case % 2 == 0:
                    row = (1 << N)-1
                elif case % 3 == 1:
                    row = 1 << random.randrange(N)
                else:
                    row = random.getrandbits(N)
                if add_binary(basis, row):
                    rows.append(row)
            rhs = [random.getrandbits(1) for _ in rows]
            c = complete(n, rows, rhs, block_rank=2, force_specialization=n == 3 and case == 0)
            table = c.table()
            assert parity(table, rows) == rhs
            circuit, output = gate_list(c)
            assert circuit.evaluate_table(output) == table
            total_rows += N
            total_gates += len(circuit.gates)
            if all(a.bit_count()==1 for a in rows):
                partial += 1
            if c.hash_width < n:
                collisions += 1
            max_buckets = max(max_buckets,len(c.ends))
            if d <= 6 and case == 0:
                vectors = [c.with_syndrome(rows,[int(i==j) for i in range(d)]).table() for j in range(d)]
                for b in product((0,1),repeat=d):
                    expect = 0
                    for chosen, v in zip(b, vectors):
                        if chosen:
                            expect ^= v
                    assert parity(expect, rows) == list(b)
                    assert c.with_syndrome(rows,b).table() == expect
                    right_inverses += 1
    assert max_buckets >= 3 and partial > 0 and collisions > 0
    print(total_rows,"complete circuit rows,",total_gates,"gates across the test lists,",right_inverses,
          "syndromes on a common linear right inverse.")
    print(collisions,"non-injective address hashes,",partial,"coordinate-only cases, up to",max_buckets,"lookup buckets.")
    # Exercise the pooled lookup separately at all input addresses, including padding.
    comparisons = 0
    for count, width in [(3,4),(11,7),(33,2),(130,9),(513,5)]:
        c = Circuit((count-1).bit_length())
        words = [random.randrange(1<<width) for _ in range(count)]
        outs = c.lookup(list(range(1,c.n+1)),words,width)
        vals = [c.evaluate_table(w) for w in outs]
        for y in range(1<<c.n):
            assert sum(((v>>y)&1)<<j for j,v in enumerate(vals)) == (words[y] if y<count else 0)
            comparisons += width
    print(comparisons,"multi-output lookup bits checked including incomplete final prefixes.")


if __name__ == "__main__":
    main()
