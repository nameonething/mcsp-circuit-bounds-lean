// Three-free eight-gate anchors, 64 truth-table rows. Each test is a necessary
// relaxation of an insertion, allowing cycles in guard selection and duplicate
// or overlapping socket clamps. A hit is counted by anchor and target address.
using System;
using System.Collections.Generic;
using System.IO;

class ThreeRestore {
    struct Clamp {
        public uint driven,high;
        public Clamp(uint d,uint h){driven=d;high=h;}
    }
    static int active,root,n;
    static int[] l,r;static ulong[] wire;
    static readonly ulong[] slab=new ulong[8];
    static List<Clamp> clamps;

    static ulong Tap(int arg,uint socket,Clamp c) {
        ulong value=(c.driven&socket)==0 ? wire[arg>>1] : ((c.high&socket)==0?0UL:ulong.MaxValue);
        return (arg&1)==0?value:~value;
    }
    static ulong Evaluate(Clamp c) {
        for(int i=0;i<n;i++)
            wire[12+i]=Tap(l[i],1u<<(2*i),c)&Tap(r[i],2u<<(2*i),c);
        return Tap(root,1u<<(2*n),c);
    }
    static ulong[] Guards() {
        var guards=new HashSet<ulong>();
        for(int i=0;i<wire.Length;i++){guards.Add(wire[i]);guards.Add(~wire[i]);}
        var res=new ulong[guards.Count];guards.CopyTo(res);return res;
    }
    static void Load(string[] record) {
        active=int.Parse(record[0]);root=int.Parse(record[1]);n=record.Length-2;
        wire=new ulong[12+n];l=new int[n];r=new int[n];uint[] ports=new uint[wire.Length];
        for(int i=0;i<n;i++) {
            int z=int.Parse(record[2+i]);l[i]=z/128;r[i]=z%128;
            if((l[i]>>1)>=12+i || (r[i]>>1)>=12+i)throw new Exception("unordered circuit");
            ports[l[i]>>1]|=1u<<(2*i);ports[r[i]>>1]|=2u<<(2*i);
        }
        ports[root>>1]|=1u<<(2*n);
        clamps=new List<Clamp>{new Clamp()};
        foreach(uint src in ports)for(uint subset=src;subset!=0;subset=(subset-1)&src) {
            clamps.Add(new Clamp(subset,0));clamps.Add(new Clamp(subset,subset));
        }
        for(int address=0;address<8;address++) {
            slab[address]=255UL<<(8*address);
            for(int i=0;i<3;i++)if((address&(1<<i))!=0)wire[1+i]|=slab[address];
        }
        int rank=0;
        for(int address=0;address<8;address++)if((active&(1<<address))!=0) {
            for(int t=0;t<64;t++)if(((t>>rank)&1)!=0)wire[4+address]|=1UL<<t;
            rank++;
        }
        if(rank!=3 || n!=8)throw new Exception("expected 3 free data and 8 gates");
    }
    static bool CanMask(ulong signal,ulong need,ulong[] guards) {
        if((need&~signal)!=0)return false;
        foreach(ulong g in guards)if((signal&g)==need)return true;
        return false;
    }
    static int[] Check(int targets) {
        int[] hits=new int[3];ulong baseline=Evaluate(new Clamp());
        var pre=Guards();var two=new HashSet<ulong>();
        foreach(ulong g in pre)foreach(ulong h in pre)two.Add(g&h);
        ulong[] combined=new ulong[two.Count];two.CopyTo(combined);
        foreach(Clamp a in clamps) {
            ulong first=Evaluate(a);var revised=Guards();
            for(int i=0;i<8;i++)if((targets&(1<<i))!=0 && CanMask(first^baseline,slab[i],combined))
                hits[0]|=1<<i;
            foreach(Clamp b in clamps) {
                Clamp merged=new Clamp(a.driven|b.driven,(a.high&~b.driven)|b.high);
                ulong both=Evaluate(merged);
                for(int i=0;i<8;i++)if((targets&(1<<i))!=0) {
                    if(CanMask(both^baseline,slab[i],pre))hits[1]|=1<<i;
                    if(CanMask(both^first,slab[i]^baseline^first,revised))hits[2]|=1<<i;
                }
            }
        }
        return hits;
    }
    static void Main(string[] args) {
        int records=0,targets=0;int[] counts=new int[3];
        foreach(string line in File.ReadLines(args[0])) {
            string[] parts=line.Split(' ');
            Load(parts[1].Split(','));int allowed=int.Parse(parts[0]);records++;
            int[] result=Check(allowed);
            for(int i=0;i<8;i++)if((allowed&(1<<i))!=0) {
                targets++;
                for(int j=0;j<3;j++)if((result[j]&(1<<i))!=0)counts[j]++;
            }
        }
        Console.WriteLine("{0} anchors, {1} target address pairs; serial {2}, parallel {3}, opposite-reader {4}",records,targets,counts[0],counts[1],counts[2]);
    }
}
