"""Deletion lower bounds, with simultaneous fixing of singly-read data."""
from collections import Counter
from pathlib import Path
from mux_census import cofactor_table, targets


def submasks(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub-1) & mask
    yield 0


def run(two_path=None, three_path=None, verbose=True):
    _, target, _ = targets()
    if two_path:
        pair = {int(i):int(v) for i,v in map(str.split, Path(two_path).read_text().splitlines())}
    else:
        from mux_census import run as census
        classes, witnesses = census(7)
        pair = {i:witnesses[i][0] if i in witnesses else 8 for i in set(classes.values())}
    tri = {} if not three_path else {int(i):int(v) for i,_,v in map(str.split, Path(three_path).read_text().splitlines())}
    size, hist, details = {}, {}, {}
    for r in range(2,9):
        hist[r] = Counter()
        for free in range(256):
            if free.bit_count() != r:
                continue
            indices = [i for i in range(8) if (free >> i) & 1]
            for fixed in submasks(255 ^ free):
                data = tuple(-1 if i in indices else ((fixed>>i)&1) for i in range(8))
                if r == 2:
                    lower = pair[target[cofactor_table(data)]]
                else:
                    leaf = 0 if r != 3 else tri.get(sum((2 if x<0 else x)*3**i for i,x in enumerate(data)),0)
                    ordinary = 0
                    multi = 100
                    for i in indices:
                        rest = free ^ (1 << i)
                        vals = [size[rest,fixed],size[rest,fixed | (1<<i)]]
                        ordinary = max(ordinary,1+max(vals),2+min(vals))
                        multi = min(multi,3+min(vals))
                    subs = [s for s in submasks(free) if 2 <= s.bit_count() < r]
                    # All hypothetical first-reader absorbing signs are quantified.
                    choices = []
                    for s in subs:
                        removed = free ^ s
                        for bits in submasks(removed):
                            choices.append((removed,bits,2*removed.bit_count()+size[s,fixed|bits]))
                    private = min(max(v-((extra^bits)&removed).bit_count() for removed,bits,v in choices)
                                  for extra in submasks(free))
                    lower = max(leaf, ordinary, min(private,multi))
                    details[(free,fixed)] = (leaf, ordinary, private, multi)
                size[(free,fixed)] = lower
                hist[r][lower] += 1
        if verbose: print(r, 'free data:', dict(sorted(hist[r].items())), flush=True)
    if verbose: print('full table, census/ordinary/single-reader/multiple-reader bounds:', details[255,0])
    return size, details


if __name__ == '__main__':
    import sys
    here = Path(__file__).parent
    sizes, bounds = run(here / sys.argv[1] if len(sys.argv)>1 else None,
                        here / sys.argv[2] if len(sys.argv)>2 else None)
    assert sizes[255,0] >= 19
