"""Audit reader enumeration by dropping both pair-response filters and the zero-socket partition condition."""
from pathlib import Path
import os
import subprocess
import sys


def replace_once(s, old, new):
    assert s.count(old) == 1, old
    return s.replace(old, new)


def main():
    here = Path(__file__).resolve().parent
    base = Path(sys.argv[1]).resolve()
    pairs, free = map(int, sys.argv[2:4])
    key = f'{free}-{pairs}'
    in_name = 'MuxTwoPairCatalog' if pairs == 2 else 'MuxReaderCatalog'
    src = (base / f'{in_name}.cs').read_text()
    if 'keep-pair-tests' not in sys.argv:
        src = replace_once(src, 'for(int j=0;j<i;j++) if((active&(1<<j))!=0 && !Pair(opts[j][chosen[j]],opts[i][q],root,values[root]^(1<<i)^(1<<j))){ok=false;break;}', '')
        src = replace_once(src, 'for(int j=0;j<i;j++)if((active&(1<<j))!=0 && !TwoData(j,i)){ok=false;break;}', '')
    if pairs == 2:
        src = replace_once(src, 'for(int l=(ports-1)&ports;l>0;l=(l-1)&ports){\n            int r=ports^l;if(l>=r)continue;', 'for(int l=ports;l>0;l=(l-1)&ports) for(int r=ports^l;r>l;r=(r-1)&(ports^l)){')
        # Only keep the number of literal zero sockets. The search determines their influence.
        src = replace_once(src, 'if(Pop(cone[output]&edgeMasks[0])<2)return false;', 'if(Pop(edgeMasks[0])+(output==0?1:0)<2)return false;')
        # The earlier quick test already includes the output port, and after Test() toggles
        # it back, the full list must still be allowed to include the output.
        src = replace_once(src,'if(Partition(edgeMasks[0],mask,true,output))', 'if(Partition(edgeMasks[0] | (output==0?readMask:0),mask,true,output))')
    if 'allorders' in sys.argv:
        src = replace_once(src,'if(!canonical)continue;orderKey[g]=k;', 'orderKey[g]=k;')
        key += '-allorders'
    if 'alllabels' in sys.argv:
        src = replace_once(src,'bool nx=x>used&&x<4,ny=y>used&&y<4;', 'bool nx=false,ny=false;')
        key += '-alllabels'
    if 'earlypair' in sys.argv:
        assert pairs == 1
        guard = '''static int[] early = new int[8];
    static bool Early(int output){
        var addresses = new Dictionary<int,int>();
        for(int j=0;j<8;j++) if((active&(1<<j))!=0)
            foreach(Option w in opts[j]) if(w.v==0 && w.t==1){
                int mask; addresses.TryGetValue(w.cut,out mask);
                addresses[w.cut]=mask|(1<<j);
            }
        foreach(var entry in addresses){
            int choices=entry.Value;
            for(int i=0;i<8;i++) if((choices&(1<<i))!=0)
            for(int j=0;j<i;j++) if((choices&(1<<j))!=0){
                early[i]=early[j]=entry.Key;
                if(Clique(0,output))return true;
                early[i]=early[j]=0;
            }
        }
        return false;
    }
    '''
        src = replace_once(src,'static bool Clique(int i, int root)',guard+'static bool Clique(int i, int root)')
        src = replace_once(src,'for(int q=0;q<opts[i].Count;q++){','for(int q=0;q<opts[i].Count;q++){\n            Option w=opts[i][q]; if(early[i]!=0 && (w.v!=0 || w.t!=1 || w.cut!=early[i]))continue;')
        src = replace_once(src,'active=mask;if(Clique(0,output))return true;', 'active=mask;if(Early(output))return true;')
        key += '-earlypair'
    sfile = here / f'Case-{key}.cs'
    sfile.write_text(src)
    csc = Path(os.environ['WINDIR']) / 'Microsoft.NET' / 'Framework64' / 'v4.0.30319' / 'csc.exe'
    exe = here / f'Case-{key}.exe'
    subprocess.run([str(csc),'/nologo','/warn:0','/optimize+',f'/out:{exe}',str(sfile)], check=True)
    outfile = here / f'relaxed-{key}.txt'
    subprocess.run([str(exe),str(pairs),str(free),str(free-2),str(base/f'mux-{free}-reader-allowed.bin'),str(outfile)],check=True)
    prefix = 'four' if free==4 else 'five'
    ref = base / (f'mux-{prefix}-k{pairs}-' + ('fast.txt' if pairs==2 else 'nets.txt'))
    new, old = set(outfile.read_text().splitlines()),set(ref.read_text().splitlines())
    if 'allorders' not in sys.argv and 'alllabels' not in sys.argv:
        assert new == old, (len(new-old),len(old-new))
    print(f'{key}: {len(new)} circuits against {len(old)} regular canonical circuits',flush=True)


if __name__ == '__main__':
    main()
