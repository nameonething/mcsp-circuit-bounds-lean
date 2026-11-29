"""Evaluate explicit tight five-data and antipodal six-data De Morgan circuits."""

WITNESSES = (
    (
        'five free data', {0: 1, 2: 1, 7: 0}, 48,
        [(14,4),(2,25),(11,7),(5,29),(26,31),(17,5),(3,35),
         (18,26),(37,39),(21,4),(41,43),(45,6),(33,47)],
    ),
    (
        'six free data, antipodal unequal fixed values', {3: 1, 4: 0}, 54,
        [(13,7),(4,25),(23,26),(2,29),(18,6),(5,33),(8,34),(31,37),
         (20,3),(38,41),(43,35),(38,27),(11,30),(7,49),(51,45),(47,53)],
    ),
)


def verify():
    for name, fixed, root, gates in WITNESSES:
        checked=0
        free=[i for i in range(8) if i not in fixed]
        for address in range(8):
            for data in range(1 << len(free)):
                all_data=[fixed.get(i,0) for i in range(8)]
                for j,i in enumerate(free):
                    all_data[i]=(data>>j)&1
                wire=[0,*(address>>b&1 for b in range(3)),*all_data]
                def read(signed):
                    return wire[signed//2] ^ (signed&1)
                for left,right in gates:
                    assert left//2 < len(wire) and right//2 < len(wire)
                    wire.append(read(left)&read(right))
                assert read(root)==all_data[address]
                checked+=1
        print(name, len(gates), 'gates;', checked, 'input rows checked')


if __name__=='__main__':
    verify()
