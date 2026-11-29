"""Exact De Morgan census for five-input multiplexer cofactors.

AND gates have two signed incoming wires. Input and output phases and input
permutations are absorbed by the target orbits. Every gate is in the output
cone. The gate lists and target orbits are generated independently.
"""
from collections import Counter, deque
from itertools import combinations


def variables(n):
    return [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]


def cofactor_table(data):
    free = [i for i, value in enumerate(data) if value < 0]
    n = (len(data) - 1).bit_length() + len(free)
    selector_bits = (len(data) - 1).bit_length()
    word = 0
    for x in range(1 << n):
        i = x & (len(data) - 1)
        value = data[i]
        if value < 0:
            value = (x >> (selector_bits + free.index(i))) & 1
        word |= value << x
    return word


def orbit(seed, n):
    var = variables(n)
    full = (1 << (1 << n)) - 1
    flip = [(var[i], 1 << i) for i in range(n)]
    swap = [(var[i] & (full ^ var[i+1]), 1 << i) for i in range(n-1)]
    known = {seed}
    queue = deque([seed])
    while queue:
        word = queue.popleft()
        images = [word ^ full]
        for mask, d in flip:
            z = (word ^ (word << d)) & mask
            images.append(word ^ z ^ (z >> d))
        for mask, d in swap:
            z = (word ^ (word >> d)) & mask
            images.append(word ^ z ^ (z << d))
        for new in images:
            if new not in known:
                known.add(new)
                queue.append(new)
    return known


def targets():
    seeds = {}
    for h in (1, 2, 3):
        j = (1 << h) - 1
        positions = [i for i in range(8) if i not in (0, j)]
        for bits in range(64):
            data = [-1] * 8
            for k, i in enumerate(positions):
                data[i] = (bits >> k) & 1
            seeds[(h, bits)] = cofactor_table(data)
    # The documented four-data base uses three remaining data and two selectors.
    seeds[(4, 0)] = cofactor_table([0, -1, -1, -1])
    classes = {}
    pending = {}
    representatives = []
    for key, word in seeds.items():
        if word not in pending:
            index = len(representatives)
            representatives.append(key)
            for image in orbit(word, 5):
                assert image not in pending
                pending[image] = index
        classes[key] = pending[word]
    return classes, pending, representatives


def search(n, size, target, witnesses, ordered=True):
    var = variables(n)
    full = (1 << (1 << n)) - 1
    gates = []
    keys = []
    totals = Counter()

    def assign_signs(at, signals, signs):
        a, b, first_a, first_b = gates[at]
        av, bv = signals[a], signals[b]
        last = at == size - 1
        for p in range(1 if first_a else 2):
            x = av ^ (full if p else 0)
            for q in range(1 if first_b else 2):
                z = x & (bv ^ (full if q else 0))
                if last:
                    index = target.get(z)
                    if index is not None and index not in witnesses:
                        bits = signs + [(p, q)]
                        witnesses[index] = (size, [(g[0], g[1], *pq) for g, pq in zip(gates, bits)], z)
                elif z and z != full and z not in signals and (z^full) not in signals:
                    signals.append(z)
                    signs.append((p, q))
                    assign_signs(at+1, signals, signs)
                    signs.pop()
                    signals.pop()

    def skeleton(used, unseen_gates):
        g = len(gates)
        if g == size:
            if used == n and unseen_gates == 1 << (size-1):
                totals['wirings'] += 1
                assign_signs(0, var[:], [])
            return
        # All still-new inputs and live, unread gate outputs need a socket.
        # Each future non-final gate will create one additional obligation.
        if (n-used) + unseen_gates.bit_count() + (size-g-1) > 2*(size-g):
            return
        known = list(range(used)) + list(range(n, n+g))
        pairs = [(a,b,False,False) for a,b in combinations(known, 2)]
        if used < n:
            pairs.extend((a,used,False,True) for a in known)
        if used+1 < n:
            pairs.append((used,used+1,True,True))
        for a,b,first_a,first_b in pairs:
            hi,lo=max(a,b),min(a,b)
            key=(hi,lo)
            if ordered and any(old>key for old in keys[max(0,hi-n+1):]):
                continue
            new_gates = unseen_gates | (1 << g)
            for v in (a,b):
                if v >= n:
                    new_gates &= ~(1 << (v-n))
            gates.append((a,b,first_a,first_b))
            keys.append(key)
            skeleton(used+int(first_a)+int(first_b), new_gates)
            keys.pop()
            gates.pop()

    skeleton(0, 0)
    totals['signed before simplification'] = totals['wirings'] * 2**(2*size-n)
    return dict(totals)


def run(maximum=7):
    classes, target, representatives = targets()
    print(len(representatives), 'target orbits,', len(target), 'distinct target words', flush=True)
    witnesses = {}
    for size in range(4,maximum+1):
        totals=search(5, size, target, witnesses)
        if size<=7:
            assert totals['wirings']=={4:4,5:123,6:2756,7:57401}[size]
            assert len(witnesses)=={4:0,5:4,6:13,7:28}[size]
        print(size,totals,'matched orbits',len(witnesses),flush=True)
    for h in (1,2,3,4):
        available = [b for (d,b), i in classes.items() if d == h and i in witnesses]
        distribution = Counter(witnesses[classes[h,b]][0] for b in available)
        print('geometry',h,'size distribution through',maximum,dict(sorted(distribution.items())),flush=True)
    return classes, witnesses


if __name__ == '__main__':
    run()
