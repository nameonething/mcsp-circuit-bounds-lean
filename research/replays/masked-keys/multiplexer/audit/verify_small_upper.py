"""Verify one signed-AND witness for each five- and six-free cofactor orbit."""
from collections import Counter
from pathlib import Path
import sys
from verify_double_read import decode,orbit


def verify(rec):
    free,root,gates=rec
    addresses=[i for i in range(8) if free>>i&1]
    fixed=0
    for a in range(8):
        outputs=set()
        for word in range(1<<len(addresses)):
            inputs=[(word>>addresses.index(i)&1) if i in addresses else 0 for i in range(8)]
            vals=[0,*[(a>>j)&1 for j in range(3)],*inputs]
            def read(x):return vals[x//2]^(x&1)
            for x,y in gates:
                assert max(x//2,y//2)<len(vals)
                vals.append(read(x)&read(y))
            out=read(root);outputs.add(out)
            if a in addresses:assert out==inputs[a]
        if a not in addresses:
            assert len(outputs)==1
            fixed|=outputs.pop()<<a
    return fixed


def main(path):
    total={5:Counter(),6:Counter()}
    covered={5:set(),6:set()}
    for line in path.read_text().splitlines():
        rec=decode(line);f=rec[0];k=f.bit_count()
        b=verify(rec);images=orbit(f,b)
        assert min(images)==(f,b) and not covered[k]&images
        total[k][len(rec[2])]+=len(images)
        covered[k].update(images)
        print(k,'free, representative',(f,b),'gates',len(rec[2]),'orbit',len(images))
    assert len(covered[5])==448 and len(covered[6])==112
    assert total[5]=={13:96,14:352} and total[6]=={16:112}
    print('Five-free upper bounds',dict(sorted(total[5].items())))
    print('Six-free upper bounds',dict(sorted(total[6].items())))


if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('small-upper-gates.txt'))
