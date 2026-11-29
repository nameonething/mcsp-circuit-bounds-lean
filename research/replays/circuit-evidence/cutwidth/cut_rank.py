"""Compute an order-independent rank lower bound on unambiguous program width."""
from itertools import permutations
from random import Random


def offsets(indices):
    values = [0]
    for i in indices:
        values += [x | 1<<i for x in values]
    return values


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()-1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def order_width(table):
    n = len(table).bit_length()-1; assert len(table)==1<<n
    end = len(table)-1
    ranks = [0]*len(table)
    for mask in range(1<<n):
        if (mask^end)<mask:
            ranks[mask]=ranks[mask^end]
            continue
        left = offsets([i for i in range(n) if mask>>i & 1]); right=offsets([i for i in range(n) if not(mask>>i & 1)])
        ranks[mask]=rank(sum(int(table[a|b])<<j for j,b in enumerate(right)) for a in left)
    dynamic=[0]*len(table); dynamic[0]=ranks[0]
    for mask in range(1,1<<n):
        dynamic[mask]=max(ranks[mask],min(dynamic[mask^(1<<i)] for i in range(n) if mask>>i & 1))
    return dynamic[-1],ranks


def run():
    for value in range(256):
        width,ranks=order_width([(value>>i)&1 for i in range(8)])
        direct=100
        for order in permutations(range(3)):
            mask=0; maximum=ranks[mask]
            for i in order:
                mask |= 1<<i; maximum=max(maximum,ranks[mask])
            direct=min(direct,maximum)
        assert width==direct
    rng=Random(9061)
    for n in (8,10):
        bits=[rng.randrange(2) for _ in range(1<<n)]
        width,ranks=order_width(bits)
        assert max(ranks) >= width >= 2**(n//2)-n
        print(n,'variables, optimal maximum binary flattening rank',width)
    print('All 256 three-input tables agree with explicit order enumeration.')


if __name__=='__main__':
    run()
