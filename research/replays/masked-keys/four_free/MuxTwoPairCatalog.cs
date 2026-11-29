// Necessary one-data response conditions in a selector-only contracted core.
using System;
using System.Collections.Generic;

partial class MuxTwoPairCatalog {
    static int gateCount, requiredPairs;
    static int[] a = new int[12], b = new int[12], values = new int[20], changed = new int[20];
    static int[] edgeMasks = new int[20], pairable = new int[8];
    static long tested, seenC, seenU;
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
    static int[] chosen=new int[8]; static int active,targetN; static byte[] allowed;
    static bool Clique(int i, int root) {
        if(i==8){
            Array.Clear(pairable,0,pairable.Length);
            for(int j=0;j<8;j++)for(int h=0;h<j;h++)if((active&(1<<j))!=0 && (active&(1<<h))!=0){
                Option x=opts[j][chosen[j]],y=opts[h][chosen[h]];
                if(x.v==0 && y.v==0 && x.t==1 && y.t==1 && x.cut==y.cut){pairable[j]|=1<<h;pairable[h]|=1<<j;}
            }
            if(!Matching(active,requiredPairs) || !Exact(root))return false;
            Console.WriteLine("free={0}",active);for(int j=0;j<i;j++) if((active&(1<<j))!=0)Console.WriteLine("{0} {1}",j,opts[j][chosen[j]]);
            return true;
        }
        if((active&(1<<i))==0)return Clique(i+1,root);
        for(int q=0;q<opts[i].Count;q++){
            Option trial=opts[i][q];if(forced[i]!=0 && (trial.v!=0 || trial.t!=1 || trial.cut!=forced[i]))continue;
            bool ok=true;
            for(int j=0;j<i;j++) if((active&(1<<j))!=0 && !Pair(opts[j][chosen[j]],opts[i][q],root,values[root]^(1<<i)^(1<<j))){ok=false;break;}
            if(ok){chosen[i]=q;if(Clique(i+1,root))return true;}
        }
        return false;
    }
    static int[] cone = new int[20], forced = new int[8], zeroChoices = new int[4096];
    static bool Partition(int ports,int mask,bool solve,int root){
        for(int l=(ports-1)&ports;l>0;l=(l-1)&ports){
            int r=ports^l;if(l>=r)continue;
            int a=zeroChoices[l]&mask,b=zeroChoices[r]&mask;
            if(Pop(a)<2||Pop(b)<2||Pop(a|b)<4)continue;
            if(!solve)return true;
            for(int x=a;x>0;x=(x-1)&a)if(Pop(x)==2){
                int available=b&~x;for(int y=available;y>0;y=(y-1)&available)if(Pop(y)==2){
                    for(int i=0;i<8;i++)forced[i]=(x&(1<<i))!=0?l:((y&(1<<i))!=0?r:0);
                    if(Clique(0,root))return true;
                }
            }
        }
        return false;
    }
    static bool Test(int output) {
        if(Pop(cone[output]&edgeMasks[0])<2)return false;
        for(int i=0;i<8;i++)opts[i].Clear();
        int wires=4+gateCount;
        int readMask=1<<(gateCount*2);
        edgeMasks[output]|=readMask;
        int cover=0;
        Array.Clear(pairable,0,pairable.Length);
        for(int v=0;v<wires;v++) {
            int edges=edgeMasks[v];
            for(int subset=edges;subset!=0;subset=(subset-1)&edges) {
                for(int g=0;g<gateCount;g++){
                    int x=changed[a[g]>>1]^Phase(a[g]);
                    int y=changed[b[g]>>1]^Phase(b[g]);
                    if((subset & (1<<(g*2)))!=0)x^=255;
                    if((subset & (2<<(g*2)))!=0)y^=255;
                    changed[g+4]=x&y;
                }
                int observed=changed[output]^(((subset&readMask)==0)?0:255);
                int influence=values[output]^observed;if(v==0)zeroChoices[subset]=0;
                for(int flip=0;flip<=1;flip++) {
                    int active=influence & (values[v]^(255*flip));
                    int possibilities=0;
                    if(active==0)continue;
                    for(int w=0;w<wires;w++) {
                        int pos=active&values[w], neg=active&(255^values[w]);
                        if(pos!=0 && (pos&(pos-1))==0) {possibilities|=pos;for(int i=0;i<8;i++)if((1<<i)==pos)opts[i].Add(new Option(v,subset,flip,w,0));}
                        if(neg!=0 && (neg&(neg-1))==0) {possibilities|=neg;for(int i=0;i<8;i++)if((1<<i)==neg)opts[i].Add(new Option(v,subset,flip,w,1));}
                    }
                    if(v==0 && flip==1)zeroChoices[subset]=possibilities;
                    cover|=possibilities;
                    if(v==0 && flip==1 && requiredPairs>0) for(int i=0;i<8;i++)
                        if((possibilities&(1<<i))!=0)pairable[i]|=possibilities^(1<<i);
                }
            }
            if(v==0 && !Partition(edgeMasks[0],255,false,output)){edgeMasks[output]^=readMask;return false;}
        }
        edgeMasks[output]^=readMask;
        
        if(Pop(cover)<targetN)return false;
        for(int mask=cover;mask!=0;mask=(mask-1)&cover)if(allowed[(values[output]<<8)|mask]!=0){active=mask;if(Partition(edgeMasks[0],mask,true,output))return true;}
        return false;
    }
    static int[] orderKey=new int[12];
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
            if(!canonical)continue;orderKey[g]=k;cone[g+4]=cone[x]|cone[y]|(3<<(2*g));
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
        if(args.Length!=5) {
            Console.WriteLine("usage: MuxTwoPairCatalog.exe PAIRS FREE RAW_GATE_OFFSET ALLOWED_BIN OUTPUT");
            return;
        }
        requiredPairs=int.Parse(args[0]);
        for(int i=0;i<8;i++)opts[i]=new List<Option>();
        InitExact();targetN=int.Parse(args[1]);gateCount=int.Parse(args[2])+requiredPairs; allowed=System.IO.File.ReadAllBytes(args[3]);
        values[0]=changed[0]=0;values[1]=changed[1]=170;
        values[2]=changed[2]=204;values[3]=changed[3]=240;
        using(destination=new System.IO.StreamWriter(args[4]))Build(0,0);
        Console.WriteLine("catalogue records {0}, distinct {1}",records,catalogue.Count);
        Console.WriteLine("completed cliques {0}, groupings {1}, complete guard wirings {2}",completedCliques,partitions,guardAssignments);
        Console.WriteLine("pairs {0}, tested {1} cores, output trials {2} / {3}, possible {4} / {5}",
            requiredPairs,tested,seenC,seenU,success,success);
    }
}

// Jointly restore all conditional gates. Pair cuts must be laminar on each physical source.

partial class MuxTwoPairCatalog {
    static int[] ids=new int[8],gV=new int[8],gS=new int[8],gT=new int[8],one=new int[8],two=new int[8],perm=new int[8],parent=new int[8];
    static int[] guardSource=new int[8],top=new int[28],seen=new int[28],sourceFirst=new int[28],sourceSecond=new int[28];
    static int groupN,rootNow,coreN,outNow,visitId=1,topCount;
    static ulong[] exactValue=new ulong[28];static ulong[,] dataValue=new ulong[8,4];
    static long completedCliques,partitions,guardAssignments;
    static bool Exact(int root){
        completedCliques++;rootNow=root;coreN=4+gateCount;
        for(int i=0;i<8;i++)ids[i]=-1;
        return Group(0,0,requiredPairs);
    }
    static bool Group(int i,int index,int pairs){
        while(i<8 && ((active&(1<<i))==0 || ids[i]>=0))i++;
        if(i==8){if(pairs!=0)return false;groupN=index;partitions++;return OrderGroups(0,0);}
        Option x=opts[i][chosen[i]];ids[i]=index;
        one[index]=i;two[index]=-1;gV[index]=x.v;gS[index]=x.cut;gT[index]=x.t;
        if(Group(i+1,index+1,pairs))return true;
        if(pairs>0 && x.v==0 && x.t==1)for(int j=i+1;j<8;j++)if((active&(1<<j))!=0 && ids[j]<0){
            Option y=opts[j][chosen[j]];if(y.v!=0||y.t!=1||y.cut!=x.cut)continue;
            ids[j]=index;two[index]=j;if(Group(i+1,index+1,pairs-1))return true;ids[j]=-1;two[index]=-1;
        }
        ids[i]=-1;return false;
    }
    static bool OrderGroups(int pos,int used){
        if(pos==groupN){
            for(int i=0;i<groupN;i++){
                int h=perm[i];parent[h]=-1;
                for(int j=0;j<i;j++)if(gV[perm[j]]==gV[h] && (gS[h]&~gS[perm[j]])==0)parent[h]=perm[j];
                if(two[h]>=0 && parent[h]>=0)return false;
            }
            for(int g=0;g<gateCount;g++){
                sourceFirst[4+g]=Route(a[g],1<<(2*g));sourceSecond[4+g]=Route(b[g],2<<(2*g));
            }
            outNow=Route(2*rootNow,1<<(2*gateCount))>>1;
            return Guards(0);
        }
        // Distinct cuts can be placed in fixed size/identity order. Equal cuts require all orders.
        int biggest=-1,keyV=0,keyS=0;
        for(int h=0;h<groupN;h++)if((used&(1<<h))==0){
            int c=Pop(gS[h]);if(c>biggest || (c==biggest && (gV[h]<keyV || (gV[h]==keyV && gS[h]<keyS)))){
                biggest=c;keyV=gV[h];keyS=gS[h];
            }
        }
        for(int h=0;h<groupN;h++)if((used&(1<<h))==0 && gV[h]==keyV && gS[h]==keyS){
            for(int j=0;j<groupN;j++)if(gV[j]==gV[h] && (gS[j]&gS[h])!=0 && (gS[j]&~gS[h])!=0 && (gS[h]&~gS[j])!=0)return false;
            perm[pos]=h;if(OrderGroups(pos+1,used|(1<<h)))return true;
        }
        return false;
    }
    static int Route(int signed,int bit){
        for(int j=groupN-1;j>=0;j--)if((gS[perm[j]]&bit)!=0)return 2*(coreN+perm[j])+(signed&1);
        return signed;
    }
    static bool Desc(int h,int ancestor){for(;h>=0;h=parent[h])if(h==ancestor)return true;return false;}
    static bool TwoData(int i,int j){
        Option x=opts[i][chosen[i]],y=opts[j][chosen[j]];int gx=ids[i],gy=ids[j];
        int mode=gx==gy?1:(Desc(gy,gx)?1:(Desc(gx,gy)?2:0));
        int nx=coreN,ny=nx+1;
        for(int g=0;g<gateCount;g++){
            first[g+4]=Decorate(a[g],1<<(2*g),x,y,mode);second[g+4]=Decorate(b[g],2<<(2*g),x,y,mode);kind[g+4]=0;
        }
        int output=Decorate(rootNow*2,1<<(2*gateCount),x,y,mode)>>1;
        first[nx]=2*(mode==2?ny:x.v);first[ny]=2*(mode==1?nx:y.v);
        bool fromY=guardSource[i]>=coreN && Desc(guardSource[i]-coreN,gy);
        bool fromX=guardSource[j]>=coreN && Desc(guardSource[j]-coreN,gx);
        second[nx]=2*(fromY?ny:x.w)+x.phase;second[ny]=2*(fromX?nx:y.w)+y.phase;kind[nx]=1+x.t;kind[ny]=1+y.t;
        epoch++;if(epoch>1000000000){Array.Clear(mark,0,mark.Length);epoch=1;}cycle=false;
        int result=Eval(output);Eval(nx);Eval(ny);
        return !cycle && result==(values[rootNow]^(1<<i)^(1<<j));
    }
    static bool Guards(int i){
        while(i<8&&(active&(1<<i))==0)i++;
        if(i==8){guardAssignments++;return Actual();}
        Option x=opts[i][chosen[i]];
        for(int alt=-1;alt<groupN;alt++){
            if(alt>=0 && (gV[alt]!=x.w || Desc(alt,ids[i])))continue;
            guardSource[i]=alt<0?x.w:(coreN+alt);bool ok=true;
            for(int j=0;j<i;j++)if((active&(1<<j))!=0 && !TwoData(j,i)){ok=false;break;}
            if(ok&&Guards(i+1))return true;
        }
        return false;
    }
    static bool Topo(int w){
        if(w<4)return true;if(seen[w]==visitId)return true;if(seen[w]==-visitId)return false;seen[w]=-visitId;
        if(w<coreN){if(!Topo(sourceFirst[w]>>1)||!Topo(sourceSecond[w]>>1))return false;}
        else{int h=w-coreN;if(!Topo(parent[h]>=0?coreN+parent[h]:gV[h]) || !Topo(guardSource[one[h]]) || (two[h]>=0 && !Topo(guardSource[two[h]])))return false;}
        seen[w]=visitId;top[topCount++]=w;return true;
    }
    static bool Actual(){
        visitId++;if(visitId>1000000000){Array.Clear(seen,0,seen.Length);visitId=1;}topCount=0;
        for(int w=4;w<coreN+groupN;w++)if(!Topo(w))return false;
        for(int s=0;s<8;s++)for(int block=0;block<4;block++){
            exactValue[0]=0;for(int h=0;h<3;h++)exactValue[h+1]=((s>>h)&1)==0?0:ulong.MaxValue;
            for(int k=0;k<topCount;k++){
                int w=top[k];
                if(w<coreN){int u=sourceFirst[w],v=sourceSecond[w];exactValue[w]=((u&1)==0?exactValue[u>>1]:~exactValue[u>>1])&((v&1)==0?exactValue[v>>1]:~exactValue[v>>1]);}
                else{int h=w-coreN,i=one[h],j=two[h];Option x=opts[i][chosen[i]];
                    ulong guard=dataValue[i,block]&(x.phase==0?exactValue[guardSource[i]]:~exactValue[guardSource[i]]);
                    if(j>=0){Option y=opts[j][chosen[j]];guard|=dataValue[j,block]&(y.phase==0?exactValue[guardSource[j]]:~exactValue[guardSource[j]]);}
                    ulong v=exactValue[parent[h]>=0?coreN+parent[h]:gV[h]];
                    exactValue[w]=gT[h]==0?v&~guard:v|guard;
                }
            }
            ulong want=(active&(1<<s))==0?0:dataValue[s,block];if((values[rootNow]&(1<<s))!=0)want=~want;
            if(exactValue[outNow]!=want)return false;
        }
        Save();return false;
    }
    static void InitExact(){for(int i=0;i<8;i++)for(int x=0;x<256;x++)if(((x>>i)&1)!=0)dataValue[i,x>>6]|=1UL<<(x&63);}
}

partial class MuxTwoPairCatalog {
    static System.IO.StreamWriter destination;static long records;
    static HashSet<string> catalogue=new HashSet<string>();
    static int[] netA=new int[40],netB=new int[40],repWire=new int[40];
    static int netSize,netRoot;
    static int EmitAnd(int x,int y){netA[netSize]=x;netB[netSize]=y;return 2*(12+netSize++);}
    static int PrimaryToSigned(int signed){return repWire[signed>>1]^(signed&1);}
    static int EmitReader(int i){return EmitAnd(2*(4+i)+((values[rootNow]>>i)&1),repWire[guardSource[i]]^opts[i][chosen[i]].phase);}
    static void Netlist(){
        netSize=0;for(int i=0;i<4;i++)repWire[i]=2*i;
        for(int k=0;k<topCount;k++){
            int w=top[k];
            if(w<coreN)repWire[w]=EmitAnd(PrimaryToSigned(sourceFirst[w]),PrimaryToSigned(sourceSecond[w]));
            else{int h=w-coreN,g=EmitReader(one[h]);
                if(two[h]>=0){int next=EmitReader(two[h]);repWire[w]=EmitAnd(g^1,next^1)^1;}
                else{int carrierWire=repWire[parent[h]>=0?coreN+parent[h]:gV[h]];
                    repWire[w]=gT[h]==0?EmitAnd(carrierWire,g^1):(EmitAnd(carrierWire^1,g^1)^1);}
            }
        }
        netRoot=repWire[outNow];
    }
    static string Identity(){int[] words=new int[netSize+2];words[0]=active;words[1]=netRoot;
        for(int j=0;j<netSize;j++)words[j+2]=128*Math.Min(netA[j],netB[j])+Math.Max(netA[j],netB[j]);return string.Join(",",words);}
    static void Save(){
        Netlist();records++;string record=Identity();if(catalogue.Add(record))destination.WriteLine(record);
    }
}
