"""Rebuild the exact four-free multiplexer spectrum with standard Python and C#."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from insertions import examine, ordinary, with_control
from nets import Network, decode, orbit, scalar

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def native():
    if os.name == 'nt':
        for folder in ('Framework64','Framework'):
            csc = Path(os.environ['WINDIR'])/'Microsoft.NET'/folder/'v4.0.30319'/'csc.exe'
            if csc.is_file():
                return str(csc), [], '/'
        if shutil.which('csc'):
            return shutil.which('csc'), [], '/'
    if shutil.which('mcs') and shutil.which('mono'):
        return shutil.which('mcs'), [shutil.which('mono')], '-'
    raise SystemExit('Install the .NET Framework C# compiler on Windows, or mcs and Mono.')


def say(*items):
    print(*items,flush=True)


def run(command, directory):
    result = subprocess.run([str(x) for x in command], cwd=directory, check=True, capture_output=True, text=True)
    return result.stdout


def compile_sources(directory):
    compiler, runtime, prefix = native()
    bins = {}
    for name in ('DirectThree','MuxReaderCatalog','MuxTwoPairCatalog','FourTwoFlags'):
        output = directory/(name+'.exe')
        run([compiler,prefix+'nologo',prefix+'optimize+',prefix+'out:'+str(output),HERE/(name+'.cs')],directory)
        bins[name] = runtime+[output]
    return bins


def upper_bounds():
    answer, seen = {}, set()
    for line in (HERE/'witnesses.txt').read_text().splitlines():
        record = decode(line)
        free,_,gates = record
        require(free.bit_count()==4,'wrong free set')
        fixed = scalar(record)
        images = orbit(free,fixed)
        require(min(images)==(free,fixed) and seen.isdisjoint(images),'duplicate or noncanonical class')
        seen.update(images)
        answer[free,fixed] = len(gates)
    require(len(answer)==28 and len(seen)==1120,'incomplete upper table')
    say('Verified 28 circuits on 3,584 scalar input rows and all 1,120 labeled functions.')
    return answer


def build_leaves(bins, tmp, quick):
    depth = 8 if quick else 9
    table = tmp/'three.tsv'
    raw = tmp/'three-raw.txt'
    result = run(bins['DirectThree']+[table,str(depth),raw],tmp)
    for line in result.splitlines():
        say(line)
    require('1720320 targets, 30 classes' in result and
            '7 gates: 15440 wirings, 2187440 final evaluations, 0 matched classes' in result and
            '8 gates: 445154 wirings, 173151466 final evaluations, 8 matched classes' in result,
            'direct three-data census mismatch')
    read = lambda p: {int(i):int(cost) for i,_,cost in map(str.split,p.read_text().splitlines())}
    reference = read(HERE/'reference-three.tsv')
    actual = read(table)
    require(len(reference)==1792 and actual=={k:min(c,depth+1) for k,c in reference.items()},'three-data cost table mismatch')
    accepted = set()
    for line in raw.read_text().splitlines():
        for free,root,gates in ordinary([int(z) for z in line.split(',')]):
            accepted.add((free,root,tuple(tuple(sorted(pair)) for pair in gates)))
    require(len(accepted)==2024,'three-data circuit catalogue mismatch')
    say('Recovered 2,024 normalized three-data gate lists of size eight.')
    return reference, sorted(accepted)


def restrictions(free,fixed,leaf):
    costs = {}
    for i in range(8):
        if not free >> i & 1:
            continue
        vals = []
        for value in range(2):
            code = sum((value if j==i else 2 if free>>j&1 else fixed>>j&1)*3**j for j in range(8))
            vals.append(leaf[code])
        costs[i] = vals
    return costs


def make_profile(families, size, leaf, path):
    allowed = bytearray(65536)
    for representative in families:
        for free,fixed in orbit(*representative):
            costs = restrictions(free,fixed,leaf)
            for baseline in range(256):
                if baseline & ~free != fixed:
                    continue
                valid = all(cost+2-(value != ((baseline>>i)&1))<=size
                            for i,pair in costs.items() for value,cost in enumerate(pair))
                if valid:
                    allowed[256*baseline+free] = 1
    path.write_bytes(allowed)
    return sum(allowed)


def regular_catalog(bins,tmp,size,k,profile,expected):
    netfile = tmp/f'four-{size}-{k}.txt'
    tool = 'MuxTwoPairCatalog' if k==2 else 'MuxReaderCatalog'
    result = run(bins[tool]+[str(k),'4',str(size-8),profile,netfile],tmp)
    require(f'catalogue records {expected}, distinct {expected}' in result,'regular catalogue total mismatch')
    records = [decode(line) for line in netfile.read_text().splitlines()]
    require(len(records)==expected,f'incomplete regular catalogue for {(size,k)}')
    return records


def controls(bins,tmp,three):
    result = run(bins['FourTwoFlags']+['control'],tmp)
    require('Two-flag four-data control recognized' in result,'formal two-flag control failed')
    rec = next(r for r in three if (r[0]|Network(r).ones)!=255)
    base = Network(rec)
    address = next(i for i in range(8) if not (base.active|base.ones)>>i&1)
    # Keep a selector minterm available and add an OR-with-zero output socket.
    gates = list(rec[2])
    def both(a,b):
        wire = 2*(12+len(gates))
        gates.append((a,b))
        return wire
    mins = [2*(i+1)^(1^((address>>i)&1)) for i in range(3)]
    both(both(mins[0],mins[1]),mins[2])
    root = both(rec[1]^1,1)^1
    positives = examine(Network((rec[0],root,gates)),[address])
    require(address in positives['serial'] and address in positives['parallel'],'irregular-reader controls failed')
    for split in (False,True):
        enhanced = Network(with_control((rec[0],rec[1],list(rec[2])),address,split))
        require(address in examine(enhanced,[address])['double'],'opposite-reader control failed')
    say('Passed the positive two-flag, serial, parallel and opposite-reader controls.')


def prove(bins,tmp,upper,leaf,three):
    all_profiles = tmp/'regular-10.bin'
    require(make_profile(upper,10,leaf,all_profiles)==1108,'ten-gate baseline count mismatch')
    exact10 = set()
    for k in range(3):
        for record in regular_catalog(bins,tmp,10,k,all_profiles,24):
            exact10.add(min(orbit(record[0],scalar(record))))
    require(exact10=={(15,0),(60,3)},'ten-gate classes mismatch')
    say('At size 10 the three reader catalogues contain 24, 24 and 24 ordinary circuits.')
    gaps, irregular = {11:[],12:[]}, []
    for (free,fixed),hi in sorted(upper.items()):
        pairs = list(restrictions(free,fixed,leaf).values())
        simple = max(max(1+max(p),2+min(p)) for p in pairs)
        lo = max(simple,10 if (free,fixed) in exact10 else 11)
        if (free,fixed) in exact10:
            require(hi==10,'invalid ten-gate witness')
        if hi==lo:
            continue
        require(hi==lo+1 and lo in gaps,'non-unit residual interval')
        gaps[lo].append((free,fixed))
        if min(3+min(p) for p in pairs)<=lo:
            irregular.append((free,fixed))
    require(gaps[11]==[(15,16),(23,40),(27,64),(30,0),(30,96),(105,0),(105,2)]
            and gaps[12]==[(23,104)] and irregular==[(30,0),(105,2)],'frontier disagreement')
    jobs=[]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for size in (11,12):
            table = tmp/f'regular-{size}.bin'
            require(make_profile(gaps[size],size,leaf,table)==({11:404,12:256}[size]),'baseline mismatch')
            for k in range(3 if size==11 else 2):
                jobs.append(pool.submit(regular_catalog,bins,tmp,size,k,table,0))
        flags = pool.submit(run,bins['FourTwoFlags']+[tmp/'regular-12.bin',tmp/'four-flags.bin'],tmp)
        classes = {p for r in irregular for p in orbit(*r)}
        targeted = 0
        for rec in three:
            base = Network(rec)
            absent = [i for i in range(8) if not base.active>>i&1 and
                      (base.active|(1<<i),base.ones&~(1<<i)) in classes]
            if absent:
                targeted+=1
                require(not any(examine(base,absent).values()),'unexpected three-gate restoration')
        require(targeted==990,'unexpected count of three-free anchors')
        say('All irregular-single and opposite-reader insertions fail on 990 targeted three-data anchors.')
        for job in jobs:
            job.result()
        flag_log = flags.result()
    require('free 4: 0 singleton splits, 0 exact cofactor wirings' in flag_log and
            '313693 topologies 12468915 signed circuits 709691292 flag and root trials' in flag_log and
            (tmp/'four-flags.bin').stat().st_size==0,'two-flag exclusion mismatch')
    say(flag_log.strip())
    say('The size-11 searches exclude 0, 1 and 2 pairs; the size-12 searches exclude 0, 1 and 2 pairs.')
    hist = Counter()
    for p,cost in upper.items():
        hist[cost]+=len(orbit(*p))
    require(hist=={10:24,11:664,12:416,13:16},'unexpected four-free histogram')
    say('Exact four-free counts',dict(sorted(hist.items())))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick',action='store_true',help='Regenerate costs through eight gates and use the included table for the nine-gate layer.')
    parser.add_argument('--keep',type=Path,help='Write executable and intermediate tables to this directory.')
    args=parser.parse_args()
    temporary=None
    if args.keep is None:
        temporary=tempfile.TemporaryDirectory(prefix='four-free-')
        tmp=Path(temporary.name)
    else:
        tmp=args.keep.resolve()
        tmp.mkdir(parents=True,exist_ok=True)
    try:
        upper=upper_bounds()
        bins=compile_sources(tmp)
        leaf,three=build_leaves(bins,tmp,args.quick)
        controls(bins,tmp,three)
        prove(bins,tmp,upper,leaf,three)
    finally:
        if temporary is not None:
            temporary.cleanup()


if __name__=='__main__':
    main()
