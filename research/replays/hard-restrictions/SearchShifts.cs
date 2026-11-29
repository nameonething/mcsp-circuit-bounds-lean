using System;
using System.Collections.Generic;

// Complete upper-row incompatibility test at N=16 for general field shifts.
// Build using csc /optimize+ SearchShifts.cs. Arguments: modulus, first c, last c.
class SearchShifts {
    const int N=16, W=7, Q=128, ND=29;
    class Row {
        public int mask, high, packed, sum;
        public int[] low, words, impact;
        public ulong[] types = new ulong[ND];
    }
    static readonly int[] pop = new int[1<<N];
    static readonly List<int> old = new List<int>();
    static readonly List<Row>[] all = new List<Row>[N];
    static readonly Dictionary<int,Row>[] byWords = new Dictionary<int,Row>[N];
    static readonly Dictionary<int,List<Row>>[] byHigh = new Dictionary<int,List<Row>>[N];
    static readonly ulong[][] typeA = new ulong[N+1][], typeB = new ulong[N+1][];
    static readonly int[] needA=new int[N],needB=new int[N],tail=new int[N];
    static readonly int[,] mult=new int[Q,Q];
    static long leaves,nodes;
    static int lowest;
    static readonly long[] at=new long[N];
    static int forceOld=-1,forceMid=-1;

    static void Prepare(int mod) {
        for(int a=0;a<Q;a++)for(int b=0;b<Q;b++) {
            int x=a,y=b,v=0;
            while(y!=0) {if((y&1)!=0)v^=x; y>>=1;x<<=1;if(x>=Q)x^=mod;}
            mult[a,b]=v;
        }
        for(int a=1;a<Q;a++) {
            bool[] seen=new bool[Q];
            for(int b=0;b<Q;b++){if(seen[mult[a,b]])throw new Exception("Not a field");seen[mult[a,b]]=true;}
        }
        for(int m=1;m<pop.Length;m++)pop[m]=pop[m/2]+(m&1);
        for(int m=0;m<pop.Length;m++)if(pop[m]==4)old.Add(m);
        for(int u=0;u<=N;u++){typeA[u]=new ulong[ND];typeB[u]=new ulong[ND];}
        for(int u=0;u<N;u++) {
            all[u]=new List<Row>();byWords[u]=new Dictionary<int,Row>();byHigh[u]=new Dictionary<int,List<Row>>();
            for(int m=0;m<pop.Length;m++) {
                if((m&(1<<u))!=0 || (pop[m]!=2 && pop[m]!=3))continue;
                Row r=new Row();r.mask=m;r.high=m&~((2<<u)-1);r.words=new int[3];r.impact=new int[u];
                List<int> ls=new List<int>();int j=0;
                for(int v=0;v<N;v++)if((m&(1<<v))!=0){r.words[j++]=v+1;if(v<u)ls.Add(v);}
                r.low=ls.ToArray();r.packed=r.words[0]+(r.words[1]<<W)+(r.words[2]<<(2*W));
                for(int i=0;i<old.Count;i++) {
                    bool cubic=(old[i]&(1<<u))!=0;
                    if(cubic==(pop[m]==3) && pop[m&old[i]]==(cubic?0:1))r.types[i>>6]|=1UL<<(i&63);
                }
                all[u].Add(r);byWords[u][r.packed]=r;
                if(!byHigh[u].ContainsKey(r.high))byHigh[u][r.high]=new List<Row>();
                byHigh[u][r.high].Add(r);
            }
        }
    }
    static void Shift(int c) {
        int[] pow=new int[3*N];pow[0]=1;
        for(int i=1;i<pow.Length;i++)pow[i]=mult[pow[i-1],c];
        for(int u=0;u<N;u++)foreach(Row r in all[u]) {
            r.sum=0;Array.Clear(r.impact,0,u);
            for(int k=0;k<3;k++) {
                int i=3*u+k, w=r.words[k];
                if(w==0)continue;
                for(int j=i;;j=(j-1)&i) {
                    int term=mult[w,pow[i-j]]<<(W*(j%3));
                    if(j/3==u)r.sum^=term;else r.impact[j/3]^=term;
                    if(j==0)break;
                }
            }
        }
    }
    static void Walk(int u) {
        nodes++;if(u<lowest)lowest=u;
        if(u<0){leaves++;return;}at[u]++;
        List<Row> choices;
        if(!byHigh[u].TryGetValue(needA[u],out choices))return;
        foreach(Row a in choices) {
            if(forceOld>=0 && u==15 && a.mask!=((1<<forceOld)|(1<<forceMid)))continue;
            Row b;if(!byWords[u].TryGetValue(a.sum^tail[u],out b) || b.high!=needB[u])continue;
            bool aOK=false,bOK=false;
            for(int i=0;i<ND;i++) {
                ulong aa=typeA[u+1][i]&a.types[i],bb=typeB[u+1][i]&b.types[i];
                typeA[u][i]=aa;typeB[u][i]=bb;aOK|=aa!=0;bOK|=bb!=0;
            }
            if(!aOK || !bOK)continue;
            foreach(int v in a.low)needA[v]^=1<<u;
            foreach(int v in b.low)needB[v]^=1<<u;
            for(int v=0;v<u;v++)tail[v]^=a.impact[v];
            Walk(u-1);
            foreach(int v in a.low)needA[v]^=1<<u;
            foreach(int v in b.low)needB[v]^=1<<u;
            for(int v=0;v<u;v++)tail[v]^=a.impact[v];
        }
    }
    static void Start(int x,int y) {
        forceOld=x;forceMid=y;Array.Clear(typeA[N],0,ND);
        for(int i=0;i<old.Count;i++)if(x<0 || ((old[i]&(1<<x))!=0 && (old[i]&((1<<y)|(1<<15)))==0))typeA[N][i>>6]|=1UL<<(i&63);
        Array.Copy(typeA[N],typeB[N],ND);Walk(15);
    }
    static void Main(string[] args) {
        int modulus=int.Parse(args[0]);Prepare(modulus);
        for(int c=int.Parse(args[1]);c<=int.Parse(args[2]);c++) {
            if(c<1 || c>=Q)throw new Exception("Invalid shift");
            Shift(c);leaves=nodes=0;lowest=16;Array.Clear(at,0,N);
            if(c!=1)Start(-1,-1);else foreach(int x in new int[]{0,2,10})foreach(int y in new int[]{0,1,5})if(x!=y)Start(x,y);
            Console.WriteLine(modulus+","+c+","+nodes+","+lowest+","+leaves);
            if(c==1 && (at[9]!=3770 || at[10]!=25976 || lowest!=9))throw new Exception("Unit shift control mismatch");
        }
    }
}
