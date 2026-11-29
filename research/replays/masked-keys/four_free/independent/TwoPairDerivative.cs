// Independent necessary condition for two four-data reader pairs in a six-gate
// formal network. Only single-data interventions are used. Baselines and target
// address sets are supplied externally. All permissible root wires are tested.
using System;
using System.IO;

class TwoPairDerivative {
    const int N=5, G=6;
    static readonly int[] deps=new int[N+G], wiring=new int[G], other=new int[G], key=new int[G], introduced=new int[G];
    static readonly uint[] word=new uint[N+G];
    static readonly byte[] project=new byte[40*1024], singleton=new byte[256], popula=new byte[256];
    static readonly byte[] splits=new byte[256*65536], hasBase=new byte[256];
    static long topologies, signed, roots, singles;
    static bool allowOwn;

    static int Slice(uint table,int role) {
        int r=1024*role;
        return project[r+(int)(table&255)] | project[r+256+(int)((table>>8)&255)] |
               project[r+512+(int)((table>>16)&255)] | project[r+768+(int)(table>>24)];
    }
    static void Init(byte[] targets) {
        for(int v=1;v<256;v++)popula[v]=(byte)(1+popula[v&(v-1)]);
        for(int v=1;v<256;v++)if(popula[v]==1)singleton[v]=(byte)v;
        for(int b=0;b<256;b++)for(int p=0;p<256;p++)if(targets[256*b+p]!=0) {
            if(popula[p]!=4)throw new Exception("incorrect free mask");
            hasBase[b]=1;
            for(int a=1;a<256;a++)if((a&p)==a && popula[a]==2) {
                int c=p^a;
                for(int x=a;x<256;x=(x+1)|a)for(int y=c;y<256;y=(y+1)|c)
                    splits[(b<<16)+(x<<8)+y]=1;
            }
        }
        int pair=0;
        for(int first=0;first<N;first++)for(int second=first+1;second<N;second++,pair++) {
            for(int i=0;i<32;i++) {
                int role=4*pair+((i>>first)&1)+2*((i>>second)&1);
                int selector=0,idx=0;
                for(int w=0;w<N;w++)if(w!=first && w!=second) {
                    selector|=((i>>w)&1)<<idx;idx++;
                }
                for(int v=0;v<256;v++)if(((v>>(i%8))&1)!=0)
                    project[1024*role+256*(i/8)+v]|=(byte)(1<<selector);
            }
        }
        for(int i=0;i<N;i++) {
            deps[i]=1<<i;
            for(int j=0;j<32;j++)if(((j>>i)&1)!=0)word[i]|=1u<<j;
        }
    }
    static int Available(int role,int derivative,int forbidden) {
        // Both constant polarities are included; the zero guard has empty support.
        int available=singleton[derivative];
        for(int w=0;w<N+G;w++)if(allowOwn || (deps[w]&forbidden)==0) {
            int support=Slice(word[w],role);
            available|=singleton[support&derivative] | singleton[(255^support)&derivative];
        }
        return available;
    }
    static void Check(int role,int flag1,int flag2,int root) {
        int baseline=Slice(word[root],role);
        if(hasBase[baseline]==0)return;
        int baseIndex=baseline<<16;
        int x=baseline^Slice(word[root],role^1),y=baseline^Slice(word[root],role^2);
        if(splits[baseIndex+(x<<8)+y]==0)return;
        int both=(1<<flag1)|(1<<flag2);
        int earlyX=Available(role,x,both),lateY=Available(role,y,1<<flag2);
        if(splits[baseIndex+(earlyX<<8)+lateY]!=0)singles++;
        int lateX=Available(role,x,1<<flag1),earlyY=Available(role,y,both);
        if(splits[baseIndex+(lateX<<8)+earlyY]!=0)singles++;
    }
    static void CheckAll() {
        signed++;
        int pair=0;
        for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,pair++)
            for(int r=5;r<11;r++)if((deps[r]&(1<<i))!=0 && (deps[r]&(1<<j))!=0)
                for(int b=0;b<4;b++){roots++;Check(4*pair+b,i,j,r);}
    }
    static void Polarities(int g) {
        if(g==G){CheckAll();return;}
        for(int x=0;x<(((introduced[g]&1)==0)?2:1);x++)
            for(int y=0;y<(((introduced[g]&2)==0)?2:1);y++) {
                uint a=word[wiring[g]],b=word[other[g]];
                uint z=(x==0?a:~a)&(y==0?b:~b);
                if(z==0 || z==uint.MaxValue)continue;
                bool duplicate=false;
                for(int i=0;i<N+g;i++)if(z==word[i] || z==~word[i]){duplicate=true;break;}
                if(duplicate)continue;
                word[N+g]=z;Polarities(g+1);
            }
    }
    static void Add(int g,int used,int a,int b,int fresh) {
        int k=16*Math.Max(a,b)+Math.Min(a,b);
        for(int i=Math.Max(0,Math.Max(a,b)-N+1);i<g;i++)if(k<key[i])return;
        wiring[g]=a;other[g]=b;introduced[g]=fresh;key[g]=k;
        deps[N+g]=deps[a]|deps[b];
        Shapes(g+1,used+popula[fresh]);
    }
    static void Shapes(int g,int used) {
        if(g==G){topologies++;Polarities(0);return;}
        for(int i=0;i<N+g;i++)if(i<used || i>=N) {
            for(int j=i+1;j<N+g;j++)if(j<used || j>=N)Add(g,used,i,j,0);
            if(used<N)Add(g,used,i,used,2);
        }
        if(used+1<N)Add(g,used,used,used+1,3);
    }
    static void Control() {
        byte[] targets=new byte[65536];targets[15]=1;Init(targets);
        int[] left={3,2,11,5,0,0},right={6,8,13,15,2,4};
        for(int i=0;i<6;i++) {
            int u=left[i]>>1,v=right[i]>>1;
            word[N+i]=((left[i]&1)==0?word[u]:~word[u])&((right[i]&1)==0?word[v]:~word[v]);
            deps[N+i]=deps[u]|deps[v];
        }
        // Roles (3,4) are pair index 9. The ordinary paired mux feeds root 8.
        Check(36,3,4,8);
        if(singles!=2)throw new Exception("missing admissible paired-mux control");
        Console.WriteLine("Control passed in both group orders");
    }
    static byte[] FinalTargets() {
        byte[] options=new byte[65536];
        for(int x=0;x<3;x++)for(int y=0;y<3;y++)if(x!=y) {
            int z=3-x-y;
            for(int shift=0;shift<8;shift++) {
                int p=0,f=0;
                for(int s=0;s<8;s++) {
                    int t=shift^(((s>>0)&1)<<x)^(((s>>1)&1)<<y)^(((s>>2)&1)<<z);
                    if((23&(1<<s))!=0)p|=1<<t;
                    if((104&(1<<s))!=0)f|=1<<t;
                }
                for(int b=0;b<256;b++)if((b&~p)==f || ((255^b)&~p)==f)options[(b<<8)|p]=1;
            }
        }
        int count=0;foreach(byte v in options)count+=v;
        if(count!=256)throw new Exception("expected 256 unrestricted orbit/baseline pairs");
        return options;
    }
    static void Main(string[] args) {
        if(args.Length==1 && args[0]=="control"){Control();return;}
        allowOwn=args.Length>1 && args[1]=="all-guards";
        Init(args[0]=="final"?FinalTargets():File.ReadAllBytes(args[0]));Shapes(0,0);
        Console.WriteLine("{0} topologies, {1} signed, {2} baseline/root/role trials, {3} admitting a singleton split",topologies,signed,roots,singles);
    }
}
