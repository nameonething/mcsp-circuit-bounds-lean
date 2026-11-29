// Necessary one-data response conditions in a selector-only contracted core.
using System;
using System.Collections.Generic;

class MuxSixFloor {
    static int gateCount, requiredPairs;
    static int[] a = new int[12], b = new int[12], values = new int[20], changed = new int[20];
    static int[] edgeMasks = new int[20], pairable = new int[8];
    static long tested, seenC, seenU;
    static bool witnessC, witnessU;
    static int Phase(int plan) { return (plan & 1) == 0 ? 0 : 255; }
    static int Pop(int x) { int c=0; while(x!=0) {c++; x&=x-1;} return c; }

    static bool Matching(int mask,int need) {
        if(need<=0) return true;
        if(Pop(mask)<2*need) return false;
        int i=0; while((mask & (1<<i))==0) i++;
        mask^=1<<i;
        if(Matching(mask,need)) return true;
        int partners=pairable[i]&mask;
        while(partners!=0) {
            int one=partners&(-partners); partners^=one;
            if(Matching(mask^one,need-1))return true;
        }
        return false;
    }

    struct Option {
        public int v, cut, t, w, phase;
        public Option(int x, int y, int z, int i, int p) {v=x;cut=y;t=z;w=i;phase=p;}
        public override string ToString() {return string.Format("v={0} cut={1} t={2} w={3} p={4}",v,cut,t,w,phase);}
    }
    static List<Option>[] opts = new List<Option>[8];
    static int[] first = new int[20], second = new int[20], kind = new int[20], mark = new int[20], sim = new int[20];
    static int epoch = 1;
    static bool cycle;

    static int Eval(int wire) {
        if(wire<4)return values[wire];
        if(mark[wire]==epoch)return sim[wire];
        if(mark[wire]==-epoch){cycle=true;return 0;}
        mark[wire]=-epoch;
        int x=Eval(first[wire]>>1)^Phase(first[wire]);
        int y=Eval(second[wire]>>1)^Phase(second[wire]);
        int result=kind[wire]==0 ? x&y : (kind[wire]==1 ? x&~y : x|y);
        sim[wire]=result;mark[wire]=epoch;return result;
    }
    static int Decorate(int signed, int socket, Option x, Option y, int order) {
        bool yesX=(x.cut&socket)!=0,yesY=(y.cut&socket)!=0;
        if(!(yesX||yesY))return signed;
        bool takeX=yesX && (!yesY || order==2);
        return ((4+gateCount+(takeX?0:1))<<1) | (signed&1);
    }
    static bool Pair(Option x,Option y,int root,int wanted) {
        int nx=4+gateCount,ny=nx+1;
        bool same=x.v==y.v, overlap=(x.cut&y.cut)!=0;
        for(int order=0;order<3;order++) {
            // order 1 attaches y to x, order 2 attaches x to y.
            if((order==0 && overlap) || (order==1 && !(same && (y.cut & ~x.cut)==0)) ||
                (order==2 && !(same && (x.cut & ~y.cut)==0)))continue;
            for(int g=0;g<gateCount;g++) {
                first[4+g]=Decorate(a[g],1<<(2*g),x,y,order);
                second[4+g]=Decorate(b[g],2<<(2*g),x,y,order);
                kind[4+g]=0;
            }
            int outwire=Decorate(root*2,1<<(gateCount*2),x,y,order)>>1;
            first[nx]=(order==2?ny:x.v)*2; first[ny]=(order==1?nx:y.v)*2;
            kind[nx]=1+x.t;kind[ny]=1+y.t;
            for(int guardX=0;guardX<=(x.w==y.v?1:0);guardX++)
            for(int guardY=0;guardY<=(y.w==x.v?1:0);guardY++) {
                second[nx]=(guardX!=0?ny:x.w)*2+x.phase;
                second[ny]=(guardY!=0?nx:y.w)*2+y.phase;
                epoch++;if(epoch>1000000000){Array.Clear(mark,0,mark.Length);epoch=1;}
                cycle=false;
                int val=Eval(outwire);
                // Check all partially live nodes as well, to forbid circular guards.
                Eval(nx);Eval(ny);
                if(!cycle && val==wanted)return true;
            }
        }
        return false;
    }
    static int[] chosen=new int[8]; static int active; static byte[] allowed;
    static bool Clique(int i, int root) {
        if(i==8){
            Array.Clear(pairable,0,pairable.Length);
            for(int j=0;j<8;j++)for(int h=0;h<j;h++)if((active&(1<<j))!=0 && (active&(1<<h))!=0){
                Option x=opts[j][chosen[j]],y=opts[h][chosen[h]];
                if(x.v==0 && y.v==0 && x.t==1 && y.t==1 && x.cut==y.cut){pairable[j]|=1<<h;pairable[h]|=1<<j;}
            }
            if(!Matching(active,requiredPairs))return false;
            Console.WriteLine("free={0}",active);for(int j=0;j<i;j++) if((active&(1<<j))!=0)Console.WriteLine("{0} {1}",j,opts[j][chosen[j]]);
            return true;
        }
        if((active&(1<<i))==0)return Clique(i+1,root);
        for(int q=0;q<opts[i].Count;q++){
            bool ok=true;
            for(int j=0;j<i;j++) if((active&(1<<j))!=0 && !Pair(opts[j][chosen[j]],opts[i][q],root,values[root]^(1<<i)^(1<<j))){ok=false;break;}
            if(ok){chosen[i]=q;if(Clique(i+1,root))return true;}
        }
        return false;
    }
    static bool Test(int output) {
        for(int i=0;i<8;i++)opts[i].Clear();
        int wires=4+gateCount;
        int readMask=1<<(gateCount*2);
        edgeMasks[output]|=readMask;
        int cover=0;
        Array.Clear(pairable,0,pairable.Length);
        for(int v=0;v<wires;v++) {
            int edges=edgeMasks[v];
            for(int subset=edges;subset!=0;subset=(subset-1)&edges) {
                int available=4;
                while(available<wires && (subset&(3<<(2*(available-4))))==0)available++;
                for(int g=0;g<gateCount;g++){
                    int x=changed[a[g]>>1]^Phase(a[g]);
                    int y=changed[b[g]>>1]^Phase(b[g]);
                    if((subset & (1<<(g*2)))!=0)x^=255;
                    if((subset & (2<<(g*2)))!=0)y^=255;
                    changed[g+4]=x&y;
                }
                int observed=changed[output]^(((subset&readMask)==0)?0:255);
                int influence=values[output]^observed;
                for(int flip=0;flip<=1;flip++) {
                    int active=influence & (values[v]^(255*flip));
                    int possibilities=0;
                    if(active==0)continue;
                    for(int w=0;w<wires;w++) {
                        int pos=active&values[w], neg=active&(255^values[w]);
                        if(pos!=0 && (pos&(pos-1))==0) {possibilities|=pos;for(int i=0;i<8;i++)if((1<<i)==pos)opts[i].Add(new Option(v,subset,flip,w,0));}
                        if(neg!=0 && (neg&(neg-1))==0) {possibilities|=neg;for(int i=0;i<8;i++)if((1<<i)==neg)opts[i].Add(new Option(v,subset,flip,w,1));}
                    }
                    cover|=possibilities;
                    if(v==0 && flip==1 && requiredPairs>0) for(int i=0;i<8;i++)
                        if((possibilities&(1<<i))!=0)pairable[i]|=possibilities^(1<<i);
                }
            }
        }
        edgeMasks[output]^=readMask;
        
        if(Pop(cover)<6)return false;
        for(int mask=cover;mask!=0;mask=(mask-1)&cover)if(allowed[(values[output]<<8)|mask]!=0){active=mask;if(Clique(0,output))return true;}
        return false;
    }
    static int[] orderKey=new int[12];
    static long topologies;
    static bool success;
    static void Build(int g,int used) {
        if(success)return;
        if(g==gateCount) {
            tested++;
            for(int root=0;root<4+g;root++){
                int f=values[root];if(f==0||f==255)seenC++;else seenU++;
                if(Test(root)) {
                    success=true;Console.Write("passes root={0} table={1}",root,f);
                    for(int i=0;i<g;i++)Console.Write(" ({0},{1})",a[i],b[i]);Console.WriteLine();return;
                }
            }
            return;
        }
        for(int x=0;x<4+g;x++)for(int y=x;y<4+g;y++){
            bool nx=x>used&&x<4,ny=y>used&&y<4;
            int next=used;
            if(nx){if(x!=next+1)continue;next++;}
            if(ny&&x!=y){if(y!=next+1)continue;next++;}
            int k=16*y+x; bool canonical=true;
            for(int i=Math.Max(0,y-4+1);i<g;i++)if(orderKey[i]>k){canonical=false;break;}
            if(!canonical)continue;orderKey[g]=k;
            for(int p=0;p<(nx?1:2);p++)for(int q=0;q<(ny&&x!=y?1:2);q++){
                if(x==y&&q<p)continue;
                a[g]=2*x+p;b[g]=2*y+q;
                values[4+g]=(values[x]^(p*255))&(values[y]^(q*255));
                edgeMasks[x]|=1<<(g*2);edgeMasks[y]|=2<<(g*2);
                Build(g+1,next);
                edgeMasks[x]^=1<<(g*2);edgeMasks[y]^=2<<(g*2);
            }
        }
    }
    static void Main(string[] args) {
        requiredPairs=int.Parse(args[0]);
        for(int i=0;i<8;i++)opts[i]=new List<Option>();
        gateCount=3+requiredPairs; allowed=System.IO.File.ReadAllBytes(args[1]);
        values[0]=changed[0]=0;values[1]=changed[1]=170;
        values[2]=changed[2]=204;values[3]=changed[3]=240;
        if(args.Length>2 && args[2]=="known16") {
            requiredPairs=2;gateCount=7;
            int[] x={0,0,9,0,13,14,17},y={5,4,11,5,7,6,19};
            for(int g=0;g<gateCount;g++) {
                a[g]=x[g];b[g]=y[g];values[4+g]=(values[x[g]>>1]^Phase(x[g])) & (values[y[g]>>1]^Phase(y[g]));
                edgeMasks[x[g]>>1]|=1<<(2*g);edgeMasks[y[g]>>1]|=2<<(2*g);
            }
            Console.WriteLine("Known sixteen-gate six-data example survives {0}",Test(10));return;
        }
        if(args.Length>1 && args[1]=="known21") {
            requiredPairs=4;gateCount=9;
            int[] knownA={0,0,9,0,0,15,13,19,21},knownB={5,4,11,5,4,17,7,6,23};
            for(int g=0;g<gateCount;g++){
                a[g]=knownA[g];b[g]=knownB[g];values[4+g]=(values[a[g]>>1]^Phase(a[g])) & (values[b[g]>>1]^Phase(b[g]));
                edgeMasks[a[g]>>1]|=1<<(2*g);edgeMasks[b[g]>>1]|=2<<(2*g);
            }
            Console.WriteLine("Known 21-gate example survives: {0}",Test(12));return;
        }
        Build(0,0);
        Console.WriteLine("pairs {0}, tested {1} cores, output trials {2} / {3}, possible {4} / {5}",
            requiredPairs,tested,seenC,seenU,success,success);
    }
}
