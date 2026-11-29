"""Check a common separating list and all two-bit challenges on a five-bit toy property."""
from itertools import combinations, product


def parity(mask, word):
    return (mask & word).bit_count()%2


def sketch(matrix, word):
    return sum(parity(row,word)<<i for i,row in enumerate(matrix))


if __name__=="__main__":
    n=5
    easy={0,1,2,4,8,16}
    hard=set(range(1<<n))-easy
    available=[]
    for matrix in combinations(range(1,1<<n),3):
        if matrix[0]^matrix[1]==matrix[2]:
            continue
        occupied={sketch(matrix,x) for x in easy}
        separated={x for x in hard if sketch(matrix,x) not in occupied}
        available.append((matrix,occupied,separated))
    uncovered=hard.copy()
    selected=[]
    while uncovered:
        entry=max(available,key=lambda e:len(e[2]&uncovered))
        assert entry[2]&uncovered
        selected.append(entry)
        uncovered-=entry[2]
    assert len(selected)>1
    accepted=0
    for matrix,occupied,_ in selected:
        for actual,proposal in product(easy,set(range(8))-occupied):
            value=sketch(matrix,actual)
            total=sum(all(parity(l,value)==parity(l,proposal) for l in draws)
                      for draws in product(range(8),repeat=2))
            assert total==16
            accepted+=1
    for target in hard:
        assert any(sketch(matrix,target) not in occupied for matrix,occupied,_ in selected)
    print(f"{len(selected)} shared maps separate all {len(hard)} hard words; all {accepted} valid static claims on easy words have exact error 1/4.")
