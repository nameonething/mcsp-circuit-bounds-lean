"""Finite checks for local rank preservation, basis replacement and adaptive leaves."""
from collections import Counter
from itertools import product
from math import prod
from random import Random
from parity_completion import BinaryField


def insert(basis, column):
    while column:
        lead = column.bit_length()-1
        if lead not in basis:
            basis[lead] = column
            return True
        column ^= basis[lead]
    return False


def rank(columns):
    basis = {}
    for col in columns:
        insert(basis, col)
    return len(basis)


def linear_map(probes, word):
    answer = 0
    for i, col in enumerate(probes):
        if word & (1<<i):
            answer ^= col
    return answer


def universal_list():
    width, ambient = 3, 3
    matrices = list(product(range(1<<width), repeat=ambient))
    systems = 0
    for q in (1,2):
        for inputs in product(range(1,1<<ambient),repeat=q):
            if rank(inputs) < q:
                continue
            successes = sum(rank([linear_map(rows,x) for x in inputs])==q for rows in matrices)
            reference = prod((1<<width)-(1<<i) for i in range(q)) * (1<<width)**(ambient-q)
            assert successes==reference
            systems+=1
    print(f"All {len(matrices)} local matrices tested against {systems} full-rank systems.")


def weights(field, seed):
    result=[1]
    for t in seed:
        result += [field.mul(t,v) for v in result]
    return result


def example(rng, ix):
    n = 4
    r = 2 + (ix%2)
    d = 3 + (ix%3)
    bin_count = 3
    width = 2 + ix%3
    count = 1<<n
    f = BinaryField(2)
    primary = BinaryField(n)
    local = BinaryField(r+1)
    first_multiplier = rng.randrange(1,primary.order)
    short = [primary.mul(x,first_multiplier)&((1<<r)-1) for x in range(count)]
    first_w = weights(f,[rng.randrange(1,4) for _ in range(n)])
    assignment = [rng.randrange(bin_count) for _ in range(1<<r)]
    raw = [rng.getrandbits(d) for _ in range(count)]
    # Each coefficient column is a d-bit syndrome vector.
    cells = [0]*(1<<(r+1))
    for x in range(count):
        for j in range(2):
            if first_w[x]&(1<<j):
                cells[2*short[x]+j] ^= raw[x]
    basis = {}
    owned = [[] for _ in range(bin_count)]
    for z, col in enumerate(cells):
        if insert(basis,col):
            owned[assignment[z//2]].append(col)
    if len(basis)<d:
        return None

    local_p = 1 + (ix%2)
    row_count = (1<<local_p)*2
    common_list = [[rng.getrandbits(width) for _ in range(row_count)] for _ in range(5)]
    compressed = [[0]*width for _ in range(bin_count)]
    local_rows = []
    for g in range(bin_count):
        hseed = rng.randrange(1,local.order)
        w = weights(f,[rng.randrange(4) for _ in range(r+1)])
        mat = common_list[rng.randrange(len(common_list))]
        if g == ix%bin_count and ix%4 == 0:
            mat = [0]*row_count
        rows=[]
        for z in range(len(cells)):
            hz=local.mul(hseed,z)&((1<<local_p)-1)
            row=linear_map(mat[2*hz:2*hz+2],w[z])
            rows.append(row)
            if assignment[z//2]==g:
                for t in range(width):
                    if row&(1<<t):
                        compressed[g][t] ^= cells[z]
        local_rows.append(rows)

    def actual(beta):
        syndrome=0
        for x in range(count):
            y=short[x]
            g=assignment[y]
            val=0
            for j in range(2):
                if first_w[x] & (1<<j):
                    val ^= (local_rows[g][2*y+j]&beta[g]).bit_count()%2
            if val:
                syndrome ^= raw[x]
        return syndrome

    for g in range(bin_count):
        for t in range(width):
            beta=[0]*bin_count
            beta[g]=1<<t
            assert actual(beta)==compressed[g][t]
    for _ in range(5):
        beta=[rng.getrandbits(width) for _ in range(bin_count)]
        assert actual(beta)==linear_map([c for group in compressed for c in group],
                                         sum(w<<(g*width) for g,w in enumerate(beta)))

    marked = 0
    for g in range(bin_count):
        others = [col for j,group in enumerate(owned) if j!=g for col in group]
        temp = {}
        assert all(insert(temp,col) for col in others)
        replacement = [col for col in compressed[g] if insert(temp,col)]
        if len(replacement)==len(owned[g]):
            owned[g]=replacement
        else:
            marked+=len(owned[g])
        assert rank(c for group in owned for c in group)==d
    final_cols=[c for group in compressed for c in group]
    attained=rank(final_cols)
    assert attained >= d-marked
    return marked, d-attained, width*bin_count+5


def leaves():
    # Four possible preliminary maps. One is deliberately deficient after correction.
    # Use actual memory assignments, so every full-rank conditional law is counted.
    pairs=[([1,2],[4]),([1,4],[2]),([2,3],[4]),([1,3],[2])]
    law=Counter()
    for preliminary, correction in pairs:
        image={linear_map(preliminary,w) for w in range(4)}
        for word in range(4):
            for tail in range(2):
                law[linear_map(preliminary,word)^linear_map(correction,tail)] += 1
        quotient_cosets={min(x^v for v in image) for x in range(8)}
        seen={min(linear_map(correction,t)^v for v in image) for t in range(2)}
        assert (seen==quotient_cosets) == (rank(preliminary+correction)==3)
    successful=sum(rank(a+b)==3 for a,b in pairs)
    assert successful==3 and sum(law.values())==32 and min(law.values())==successful
    trees=0
    for first,second_zero,second_one in product(range(1,8),repeat=3):
        easy=Counter()
        uniform=Counter()
        for w in range(8):
            a=(first&w).bit_count()%2
            b=((second_one if a else second_zero)&w).bit_count()%2
            easy[a,b]+=law[w]
            uniform[a,b]+=1
        for leaf,count in uniform.items():
            assert easy[leaf]>=successful*count
        trees+=1
    print(f"Mixture and quotient counts checked on every leaf of {trees} adaptive parity trees.")


if __name__=="__main__":
    universal_list()
    rng=Random(702821)
    outcomes=[result for i in range(175) if (result:=example(rng,i)) is not None]
    assert len(outcomes)>100 and any(m for m,_,_ in outcomes) and any(v for _,v,_ in outcomes)
    print(f"{len(outcomes)} full-rank initial folds, {sum(c for _,_,c in outcomes)} direct table/matrix comparisons, "
          f"{sum(m>0 for m,_,_ in outcomes)} examples with marked pivots.")
    leaves()
