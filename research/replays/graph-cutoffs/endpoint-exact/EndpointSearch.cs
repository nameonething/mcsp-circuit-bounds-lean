using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;

// A partial specification uses 0 for unknown, 1 for negative and 2 for positive.
// At a circuit prefix the active wires are precisely those with a future use.
class EndpointSearch {
    static readonly int[] masks = { 6, 1, 2, 4, 8 };
    static int[][][] zeroIndex = new int[13][][];
    static int[] conflicts = new int[256];
    static int[,] forbidden = new int[16,4];
    static long[] visits = new long[18];
    static long rawPairs, tests;
    static int firstNumber, only, skipFirst;
    static bool useSymmetry, report;
    static List<string> path = new List<string>();
    static Stopwatch clock = Stopwatch.StartNew();

    static void Initialize(int max) {
        for(int k=0;k<256;k++) {
            int z=0, bit=1;
            for(int a=0;a<4;a++) for(int b=a+1;b<4;b++,bit<<=1) {
                int left=(k>>(2*a))&3, right=(k>>(2*b))&3;
                if(left+right==3 && left!=0 && right!=0) z|=bit;
            }
            conflicts[k]=z;
        }
        for(int h=0;h<16;h++) for(int keep=0;keep<4;keep++) {
            int z=0,bit=1;
            for(int a=0;a<4;a++) for(int b=a+1;b<4;b++,bit<<=1)
                if(((a^b)&keep)==0 && (((h>>a)^(h>>b))&1)==0) z|=bit;
            forbidden[h,keep]=z;
        }
        for(int n=2;n<=max;n++) {
            zeroIndex[n]=new int[n*n][];
            for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
                int[] inds=new int[1<<(n-2)];
                for(int x=0;x<inds.Length;x++) {
                    int below=(1<<i)-1;
                    int a=(x&below)|((x&~below)<<1);
                    below=(1<<j)-1;
                    inds[x]=(a&below)|((a&~below)<<1);
                }
                zeroIndex[n][i*n+j]=inds;
            }
        }
    }

    static int Core(int x) {
        int a=x&3,b=(x>>2)&3,c=(x>>4)&3,d=(x>>6)&3;
        int p=(a<2?1:0)^(b<2?1:0), q=(c<2?1:0)^(d<2?1:0);
        int u=(a==1?1:0)^(b==1?1:0), v=(c==1?1:0)^(d==1?1:0);
        return (p&q)^(u&v);
    }

    static bool Canonical(int i,int j,int h,int keep) {
        int stamp=((i*8+j)*16+h)*4+keep;
        for(int l=0;l<2;l++) for(int r=0;r<2;r++) for(int swap=0;swap<2;swap++) {
            int a=i>>1,b=j>>1;
            a=((a&2) ^ (swap<<1)) | ((a&1) ^ ((a&2)==0?l:r));
            b=((b&2) ^ (swap<<1)) | ((b&1) ^ ((b&2)==0?l:r));
            a=(a<<1)|(i&1); b=(b<<1)|(j&1);
            int k=h, t=keep;
            if(a>b) {int z=a;a=b;b=z;k=(h&9)|((h&2)<<1)|((h&4)>>1);t=((keep&1)<<1)|((keep&2)>>1);}
            if(((a*8+b)*16+k)*4+t < stamp) return false;
        }
        return true;
    }

    static bool Search(int n,int e,byte[] rows,int depth) {
        visits[depth]++;
        if(n==1) {
            if(rows[0]==rows[1] && rows[0]!=0) return false;
            Console.WriteLine("WITNESS " + string.Join(" ",path.ToArray()));
            return true;
        }
        int len=1<<(n-2);
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
            rawPairs++;
            int[] inds=zeroIndex[n][i*n+j];
            int mi=1<<i,mj=1<<j;
            int bad=0;
            for(int z=0;z<len;z++) {
                int a=inds[z];
                int code=rows[a]|(rows[a|mi]<<2)|(rows[a|mj]<<4)|(rows[a|mi|mj]<<6);
                bad|=conflicts[code];
                if(bad==63) break;
            }
            for(int keep=0;keep<4;keep++) {
                int cost=(keep&1)+(keep>>1);
                if(cost>e) continue;
                for(int g=0;g<masks.Length;g++) {
                    int h=masks[g]; tests++;
                    if((bad&forbidden[h,keep])!=0) continue;
                    if(depth==0 && useSymmetry && !Canonical(i,j,h,keep)) continue;
                    if(depth==0) {
                        firstNumber++;
                        if((only>=0 && firstNumber!=only) || firstNumber<=skipFirst) continue;
                        if(report) Console.WriteLine("first {0} i={1} j={2} h={3} keep={4} nodes={5} sec={6:F3}",
                            firstNumber,i,j,h,keep,visits[1]+visits[2]+visits[3]+visits[4]+visits[5],
                            clock.Elapsed.TotalSeconds);
                    }
                    int nextN=n-1+cost;
                    byte[] next=new byte[1<<nextN];
                    for(int a=0;a<4;a++) {
                        int cls=((h>>a)&1)<<cost;
                        if((keep&1)!=0) cls|=a&1;
                        if((keep&2)!=0) cls|=((a>>1)&1)<<(keep&1);
                        int src=((a&1)<<i)|((a>>1)<<j), dest=cls*len;
                        for(int z=0;z<len;z++) next[dest+z]|=rows[inds[z]|src];
                    }
                    path.Add(string.Format("{0},{1},{2},{3}",i,j,h,keep));
                    bool found=Search(nextN,e-cost,next,depth+1);
                    path.RemoveAt(path.Count-1);
                    if(found) return true;
                }
            }
        }
        return false;
    }

    static void Main(string[] args) {
        if(args.Length<2) {Console.WriteLine("EndpointSearch core|low0|low1|high0|high1|hex:WORD gateCap [--progress] [--single=N] [--from=N] [--plain]");return;}
        int n=8;
        int gateCap=int.Parse(args[1]);
        string fn=args[0];
        if(fn=="low0"||fn=="low1"||fn=="high0"||fn=="high1")n=7;
        only=-1;report=Array.IndexOf(args,"--progress")>=0;
        useSymmetry=fn=="core" && Array.IndexOf(args,"--plain")<0;
        foreach(string s in args) {
            if(s.StartsWith("--single=")) only=int.Parse(s.Substring(9));
            if(s.StartsWith("--from=")) skipFirst=int.Parse(s.Substring(7))-1;
        }
        byte[] rows;
        if(fn.StartsWith("hex:")) {
            string s=fn.Substring(4);
            n=0;while((1<<n)<s.Length*4)n++;
            if((1<<n)!=s.Length*4)throw new ArgumentException("hex length must encode 2^n rows");
            rows=new byte[1<<n];
            for(int x=0;x<rows.Length;x++) rows[x]=(byte)(1+((int.Parse(s[s.Length-1-(x>>2)].ToString(),
                        NumberStyles.HexNumber)>>(x&3))&1));
        } else {
            rows=new byte[1<<n];
            for(int x=0;x<rows.Length;x++) {
                int orig=x;
                if(n==7) {
                    int bit=fn.StartsWith("low")?0:1,sign=fn.EndsWith("1")?1:0;
                    orig=(x&((1<<bit)-1))|((x&~((1<<bit)-1))<<1)|(sign<<bit);
                }
                rows[x]=(byte)(Core(orig)+1);
            }
        }
        int extra=gateCap-n+1;
        Initialize(n+Math.Max(0,extra/2)+1);
        bool yes=Search(n,extra,rows,0);
        Console.WriteLine("{0} cap={1} yes={2} first={3} nodes=[{4}] tests={5} pairs={6} sec={7:F3}",
            fn,gateCap,yes,firstNumber,string.Join(",",Array.ConvertAll(visits,x=>x.ToString())),tests,rawPairs,clock.Elapsed.TotalSeconds);
    }
}
