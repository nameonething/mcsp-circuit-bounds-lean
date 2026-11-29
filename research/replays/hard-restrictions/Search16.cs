using System;
using System.Collections.Generic;

// Exhaust the first admissible order. The 1,820 type assignments are exactly
// the four-element subsets of the sixteen labels that can be old cubic vertices.
class Search16 {
    const int N = 16, Width = 5, DomainWords = 29;
    class Row {
        public int Mask, High, Packed, Local;
        public int[] Low, Effect;
        public ulong[] Domain = new ulong[DomainWords];
    }
    static readonly List<int> Old = new List<int>();
    static readonly int[] Counts = new int[1 << N];
    static readonly Row[][] Decode = new Row[N][];
    static readonly Dictionary<int,List<Row>>[] ByHigh = new Dictionary<int,List<Row>>[N];
    static readonly int[] NeedA = new int[N], NeedB = new int[N], Tail = new int[N];
    static readonly Row[] A = new Row[N], B = new Row[N];
    static readonly ulong[][] DomainsA = new ulong[N+1][], DomainsB = new ulong[N+1][];
    static readonly ulong[,,] MinimumOK = new ulong[N+1,N+1,DomainWords];
    static readonly long[] Nodes = new long[N+1];
    static long all, one, both;
    static int lastMask;

    static void Prepare() {
        for (int i=1;i<Counts.Length;i++) Counts[i]=Counts[i>>1]+(i&1);
        for (int mask=0;mask<Counts.Length;mask++) if (Counts[mask]==4) Old.Add(mask);
        for (int i=0;i<=N;i++) { DomainsA[i]=new ulong[DomainWords]; DomainsB[i]=new ulong[DomainWords]; }
        for (int t=0;t<Old.Count;t++) {
            int smallest=-1,xor=0;
            for (int v=0;v<N;v++) if ((Old[t]&(1<<v))!=0) xor^=v+1;
            smallest=xor-1;
            if (smallest<1 || smallest>N-2) continue;
            for (int pending=-1;pending<N;pending++) for (int found=0;found<=N;found++)
                if (smallest<=found && (smallest<=pending || smallest==found))
                    MinimumOK[pending+1,found,t>>6]|=1UL<<(t&63);
        }
        for (int u=0;u<N;u++) {
            Decode[u]=new Row[1<<(3*Width)]; ByHigh[u]=new Dictionary<int,List<Row>>();
            for (int mask=0;mask<Counts.Length;mask++) {
                int degree=Counts[mask];
                if ((mask&(1<<u))!=0 || (degree!=2 && degree!=3)) continue;
                Row row=new Row(); row.Mask=mask; row.High=mask&~((2<<u)-1);
                List<int> lower=new List<int>(); int[] vals=new int[3]; int n=0;
                for (int v=0;v<N;v++) if ((mask&(1<<v))!=0) {vals[n++]=v+1; if(v<u) lower.Add(v);}
                row.Low=lower.ToArray(); row.Effect=new int[u];
                for(int j=0;j<3;j++) {
                    row.Packed |= vals[j] << (Width*j);
                    for(int k=j;k<3;k++) if (((3*u+k)&(3*u+j))==3*u+j) row.Local ^=vals[k]<<(Width*j);
                }
                for (int v=0;v<u;v++) for(int j=0;j<3;j++) for(int k=0;k<3;k++)
                    if (((3*u+k)&(3*v+j))==3*v+j) row.Effect[v] ^=vals[k]<<(Width*j);
                for (int t=0;t<Old.Count;t++) {
                    int old=Old[t]; bool isOld=(old&(1<<u))!=0;
                    if (isOld==(degree==3) && Counts[old&mask]==(isOld?0:1)) row.Domain[t>>6] |= 1UL<<(t&63);
                }
                Decode[u][row.Packed]=row;
                List<Row> choices;
                if(!ByHigh[u].TryGetValue(row.High,out choices)) ByHigh[u][row.High]=choices=new List<Row>();
                choices.Add(row);
            }
        }
    }
    static int Least(int mask) {if(mask==0) return N; int i=0; while((mask&(1<<i))==0)i++; return i;}
    static bool CoreSimple(Row[] rows) {
        int old=0; for(int u=0;u<N;u++) if(Counts[rows[u].Mask]==3) old|=1<<u;
        if(Counts[old]!=4)return false;
        for(int u=0;u<N;u++) if((old&(1<<u))!=0) {
            int others=0;
            for(int a=0;a<N;a++) if((rows[u].Mask&(1<<a))!=0) {
                if((old&(1<<a))!=0)return false;
                int next=rows[a].Mask&~(1<<u); if(Counts[next]!=1)return false;
                int b=Least(next); if((old&(1<<b))!=0)return false;
                next=rows[b].Mask&~(1<<a); if(Counts[next]!=1)return false;
                int v=Least(next); if((old&(1<<v))==0 || v==u || (others&(1<<v))!=0)return false;
                others|=1<<v;
            }
        }
        // A simple cubic graph of order four is K4, hence connected.
        return true;
    }
    static void Run(int u) {
        Nodes[u+1]++;
        if(u<0){all++; bool a=CoreSimple(A),b=CoreSimple(B); if(a||b)one++; if(a&&b)both++;return;}
        List<Row> choices;
        if(!ByHigh[u].TryGetValue(NeedA[u],out choices))return;
        foreach(Row a in choices) {
            if(u==N-1 && a.Mask!=lastMask)continue;
            Row b=Decode[u][a.Local^Tail[u]];
            if(b==null || b.High!=NeedB[u])continue;
            int minA=Least(NeedA[0]),minB=Least(NeedB[0]);
            if((a.Mask&1)!=0) minA=u; if((b.Mask&1)!=0) minB=u;
            // At u=0 the two actual minimum neighbors are known exactly.
            if(u==0){minA=Least(a.Mask);minB=Least(b.Mask);}
            bool aOK=false,bOK=false;
            for(int j=0;j<DomainWords;j++) {
                ulong da=DomainsA[u+1][j]&a.Domain[j]&MinimumOK[u,minB,j];
                ulong db=DomainsB[u+1][j]&b.Domain[j]&MinimumOK[u,minA,j];
                DomainsA[u][j]=da;DomainsB[u][j]=db;
                aOK|=da!=0;bOK|=db!=0;
            }
            if(!aOK || !bOK)continue;
            A[u]=a;B[u]=b;
            foreach(int v in a.Low)NeedA[v]^=1<<u;
            foreach(int v in b.Low)NeedB[v]^=1<<u;
            for(int v=0;v<u;v++)Tail[v]^=a.Effect[v];
            Run(u-1);
            foreach(int v in a.Low)NeedA[v]^=1<<u;
            foreach(int v in b.Low)NeedB[v]^=1<<u;
            for(int v=0;v<u;v++)Tail[v]^=a.Effect[v];
        }
    }
    static void Main() {
        Prepare();int pairs=0;
        for(int p=2;p<3*N;p*=4) for(int k=1;k<3*N;k*=4) {
            int old=(p-2)/3,mid=(k-1)/3; if(old==mid || old==N-1 || mid==N-1)continue;
            lastMask=(1<<old)|(1<<mid);Array.Clear(DomainsA[N],0,DomainWords);
            for(int t=0;t<Old.Count;t++)if((Old[t]&(1<<old))!=0 && (Old[t]&((1<<mid)|(1<<(N-1))))==0) DomainsA[N][t>>6]|=1UL<<(t&63);
            Array.Copy(DomainsA[N],DomainsB[N],DomainWords);
            Run(N-1);pairs++;
        }
        Console.WriteLine("N=16, "+pairs+" upper-neighbor cases, "+Old.Count+" type assignments before local restrictions.");
        Console.WriteLine("Nodes for pending row -1 through 15: "+String.Join(",",Nodes));
        Console.WriteLine("Locally admissible paired completions "+all+", at least one simple core "+one+", both simple cores "+both+".");
    }
}
