// Exact circuit census for all three-data cofactors of the eight-data MUX.
// A C# 5 compiler or later suffices. All tables fit a single UInt64.
using System;
using System.Collections.Generic;
using System.IO;

class MuxThree {
    static StreamWriter netlists;
    static int[] gateCodes = new int[12];
    const int Slots = 1 << 22;
    static int Inputs = 6;
    static ulong[] keys = new ulong[Slots], signal = new ulong[16];
    static int[] classes = new int[Slots], canonical = new int[6561], best = new int[6561];
    static int[] left = new int[12], right = new int[12], first = new int[12], key = new int[12];
    static int[] power = {1,3,9,27,81,243,729,2187};
    static int[][] perms = {new[]{0,1,2},new[]{0,2,1},new[]{1,0,2},new[]{1,2,0},new[]{2,0,1},new[]{2,1,0}};
    static int limit, words, orbits, matched;
    static long wirings, evaluations;

    static int Slot(ulong x) {
        x ^= x >> 33; x *= 0xff51afd7ed558ccdUL; x ^= x >> 33;
        return (int)(x >> 42);
    }
    static void Register(ulong x, int id) {
        int h = Slot(x);
        while (keys[h] != 0 && keys[h] != x) h = (h + 1) & (Slots-1);
        if (keys[h] == 0) {keys[h] = x; classes[h] = id; words++;}
        else if (classes[h] != id) throw new Exception("different classes on one word");
    }
    static int Representative(int[] data) {
        int result = 6561;
        foreach (var perm in perms) for (int flip = 0; flip < 8; flip++) {
            int n = 0, nc = 0;
            for(int i = 0; i < 8; i++) {
                int j = flip;
                for (int b = 0; b < 3; b++) j ^= ((i >> b) & 1) << perm[b];
                int v = data[i];
                n += power[j]*v; nc += power[j]*(v == 2 ? 2 : 1-v);
            }
            result = Math.Min(result,Math.Min(n,nc));
        }
        return result;
    }
    static void Targets() {
        int[] data = new int[8];
        for (int z = 0; z < 6561; z++) {
            int copy = z, nf = 0;
            for (int i=0; i<8; i++) {data[i] = copy%3; copy /= 3; if(data[i]==2) nf++;}
            if (nf != 3) continue;
            int id = Representative(data); canonical[z] = id;
            if (id == z) orbits++;
            for (int mask=0; mask<64; mask++) {
                int[] s = new int[3], t = new int[3];
                int si = 0, ti = 0;
                if (Count(mask) != 3) continue;
                for (int v=0; v<6; v++) {if ((mask & (1<<v)) != 0) s[si++]=v; else t[ti++]=v;}
                ulong[] cells = new ulong[8]; ulong frozen = 0;
                List<int> free = new List<int>();
                for (int i=0;i<8;i++) {
                    ulong cell = ulong.MaxValue;
                    for(int b=0;b<3;b++) cell &= ((i>>b & 1)!=0) ? signal[s[b]] : ~signal[s[b]];
                    cells[i] = cell;
                    if (data[i]==1) frozen |= cell;
                    if (data[i]==2) free.Add(i);
                }
                foreach(var perm in perms) for (int phases=0; phases<8; phases++) {
                    ulong word = frozen;
                    for(int i=0;i<3;i++) {
                        ulong value = signal[t[perm[i]]];
                        word |= cells[free[i]] & (((phases>>i & 1)==0)? value : ~value);
                    }
                    Register(word, id);
                }
            }
        }
    }
    static int Count(int x) {int n=0; while(x!=0){x &= x-1; n++;} return n;}
    static void Observe(ulong value) {
        if (value==0 || value==ulong.MaxValue) return;
        int h = Slot(value);
        while (keys[h]!=0 && keys[h]!=value) h = (h+1)&(Slots-1);
        if (keys[h]==0) return;
        int id=classes[h];
        if (limit == 8 && netlists != null) {
            for (int g=0; g<limit; g++) {
                if (g != 0) netlists.Write(',');
                netlists.Write(gateCodes[g]);
            }
            netlists.WriteLine();
        }
        if (best[id]==0) {best[id]=limit; matched++;}
    }
    static void Signs(int g) {
        ulong u=signal[left[g]], v=signal[right[g]];
        int amax=((first[g]&1)==0)?2:1, bmax=((first[g]&2)==0)?2:1;
        for (int a=0;a<amax;a++) {
            ulong x=(a==0)?u:~u;
            for (int b=0;b<bmax;b++) {
                ulong value=x & ((b==0)?v:~v);
                if (limit == 8) gateCodes[g] = 128*(2*left[g]+a) + 2*right[g]+b;
                if(g==limit-1) {evaluations++; Observe(value); continue;}
                if(value==0 || value==ulong.MaxValue) continue;
                bool duplicate=false;
                for(int i=0;i<Inputs+g;i++) if(signal[i]==value || signal[i]==~value) {duplicate=true;break;}
                if(duplicate) continue;
                signal[Inputs+g]=value; Signs(g+1);
            }
        }
    }
    static void Pair(int g,int used,int unseen,int a,int b,int fresh) {
        int hi=Math.Max(a,b), lo=Math.Min(a,b), k=16*hi+lo;
        // Among all gate orders and primary names choose the lexicographically first
        // sequence of (larger operand,smaller operand). Every already available
        // later pair must have a key at least as large as the chosen earlier pair.
        for(int i=Math.Max(0,hi-Inputs+1);i<g;i++) if(key[i]>k) return;
        left[g]=a;right[g]=b;key[g]=k;first[g]=fresh;
        if(a>=Inputs) unseen &= ~(1<<(a-Inputs));
        if(b>=Inputs) unseen &= ~(1<<(b-Inputs));
        Build(g+1,used+Count(fresh),unseen | (1<<g));
    }
    static void Build(int g,int used,int unseen) {
        if(g==limit) {
            if(used==Inputs && unseen==(1<<(g-1))) {wirings++; Signs(0);}
            return;
        }
        if(Inputs-used+Count(unseen)+limit-g-1>2*(limit-g)) return;
        for(int a=0;a<Inputs+g;a++) {
            if(a>=used && a<Inputs) continue;
            for(int b=a+1;b<Inputs+g;b++) {
                if(b>=used && b<Inputs) continue;
                Pair(g,used,unseen,a,b,0);
            }
            if(used<Inputs) Pair(g,used,unseen,a,used,2);
        }
        if(used+1<Inputs) Pair(g,used,unseen,used,used+1,3);
    }
    static void Main(string[] args) {
        netlists = new StreamWriter(args[2]);
        for(int i=0;i<Inputs;i++) for(int x=0;x<64;x++) if((x>>i & 1)!=0) signal[i]|=1UL<<x;
        Targets();
        Console.WriteLine("{0} targets, {1} classes",words,orbits);
        int max = args.Length>1?int.Parse(args[1]):8;
        for(limit=Inputs-1;limit<=max;limit++) {wirings=0;evaluations=0;Build(0,0,0);
            Console.WriteLine("{0} gates: {1} wirings, {2} final evaluations, {3} matched classes",limit,wirings,evaluations,matched);}
        netlists.Dispose();
        using(var f=new StreamWriter(args[0])) {
            for(int i=0;i<6561;i++) if(canonical[i]!=0)
                f.WriteLine("{0} {1} {2}",i,canonical[i],best[canonical[i]]==0?max+1:best[canonical[i]]);
        }
    }
}
