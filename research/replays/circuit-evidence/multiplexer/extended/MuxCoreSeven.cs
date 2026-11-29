// Necessary one-data response conditions in a selector-only contracted core.
using System;
using System.Collections.Generic;

class MuxCoreSeven {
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
    static int[] chosen=new int[8];
    static bool Clique(int i, int root) {
        if(i==7){
            if(requiredPairs>0) {
                bool enough=false;
                for(int j=0;j<7;j++) {
                    Option v=opts[j][chosen[j]];if(v.v!=0 || v.t!=1)continue;
                    int same=0;
                    for(int h=0;h<7;h++) {
                        Option w=opts[h][chosen[h]];
                        if(w.v==0 && w.t==1 && w.cut==v.cut)same++;
                    }
                    if(same>=3){enough=true;break;}
                }
                if(!enough)return false;
            }
            for(int j=0;j<i;j++) Console.WriteLine("{0} {1}",j,opts[j][chosen[j]]);
            return true;
        }
        for(int q=0;q<opts[i].Count;q++){
            bool ok=true;
            for(int j=0;j<i;j++) if(!Pair(opts[j][chosen[j]],opts[i][q],root,values[root]^(1<<i)^(1<<j))){ok=false;break;}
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
                    for(int w=0;w<available;w++) {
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
        return (cover&127)==127 && Matching(127,requiredPairs) && Clique(0,output);
    }
    static void Build(int g) {
        if(witnessC && witnessU)return;
        if(g==gateCount){
            tested++;
            for(int root=0;root<4+gateCount;root++) {
                int f=values[root]; bool c=f==0 || f==255;
                bool u=f==170 || f==85 || f==204 || f==51 || f==240 || f==15;
                if(!(c && !witnessC) && !(u && !witnessU))continue;
                if(c) seenC++; if(u) seenU++;
                if(Test(root)) {
                    if(c)witnessC=true;else witnessU=true;
                    Console.Write("passes relaxation: {0} root={1}",c?"constant":"unit",root);
                    for(int j=0;j<g;j++)Console.Write(" ({0},{1})",a[j],b[j]);
                    Console.WriteLine();
                }
            }
            return;
        }
        int end=(4+g)*2;
        for(int x=0;x<end;x++)for(int y=x;y<end;y++) {
            a[g]=x;b[g]=y;values[4+g]=(values[x>>1]^Phase(x)) & (values[y>>1]^Phase(y));
            edgeMasks[x>>1]|=1<<(g*2);edgeMasks[y>>1]|=2<<(g*2);
            Build(g+1);
            edgeMasks[x>>1]^=1<<(g*2);edgeMasks[y>>1]^=2<<(g*2);
        }
    }
    static void Main(string[] args) {
        requiredPairs=int.Parse(args[0]);
        for(int i=0;i<8;i++)opts[i]=new List<Option>();
        gateCount=3+requiredPairs;
        values[0]=changed[0]=0;values[1]=changed[1]=170;
        values[2]=changed[2]=204;values[3]=changed[3]=240;
        if(args.Length>1 && args[1]=="known19") {
            requiredPairs=1;gateCount=8;
            int[] x={3,2,3,2,1,17,0,19},y={5,5,4,4,1,7,6,21};
            for(int g=0;g<gateCount;g++) {
                a[g]=x[g];b[g]=y[g];values[4+g]=(values[x[g]>>1]^Phase(x[g])) & (values[y[g]>>1]^Phase(y[g]));
                edgeMasks[x[g]>>1]|=1<<(2*g);edgeMasks[y[g]>>1]|=2<<(2*g);
            }
            Console.WriteLine("Known 19-gate seven-data example survives: {0}",Test(11));return;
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
        Build(0);
        Console.WriteLine("pairs {0}, tested {1} cores, output trials {2} / {3}, possible {4} / {5}",
            requiredPairs,tested,seenC,seenU,witnessC,witnessU);
    }
}
