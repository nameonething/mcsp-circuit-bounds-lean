// Enumerate two pairs of direct data readers and a six-gate raw network.
using System;
using System.Collections.Generic;
using System.IO;

class MuxFinalGroups {
    const int Inputs=5, Limit=6, Const=12;
    static int[] left=new int[Limit],right=new int[Limit],keys=new int[Limit],first=new int[Limit];
    static int[] dep=new int[13],bl0=new int[13],blA=new int[13];
    static uint[] table=new uint[13];
    static byte[,,,] lut=new byte[40,4,256,1];
    static int[,] bases=new int[5,5];
    static long topo,evaluations,roots,passed,singleSplits;
    static List<int>[] ax=new List<int>[8], by=new List<int>[8];
    static int[] assigned=new int[8];
    static int dX,dY,dd,coreSize=Limit,freeMask,firstMask,saveA,saveB,saveBA,saveBB,saveRoot;
    static int[] sigA=new int[Limit],sigB=new int[Limit];
    static byte[] allowed; static byte[] profile;static BinaryWriter output;static long[] assignments=new long[9],splits=new long[9];
    static int Pop(int x){int n=0;while(x!=0){x&=x-1;n++;}return n;}
    static int Single(int x){if(x==0 || (x&(x-1))!=0)return -1;int j=0;while((1<<j)!=x)j++;return j;}
    static int Alpha(int code){return (code&1)==0 ? 0:255;}
    static int Block(uint v,int k) {return lut[k,0,v&255,0] | lut[k,1,(v>>8)&255,0] | lut[k,2,(v>>16)&255,0] | lut[k,3,v>>24,0];}
    static bool Compatible(int i,int ai,int j,int bj) {
        int x=bl0[ai>>1]^Alpha(ai),y0=bl0[bj>>1]^Alpha(bj),yA=blA[bj>>1]^Alpha(bj);
        int y=y0^(x&(y0^yA));
        return ((dX&x)^(dY&y)^(dd&x&y))==((1<<i)|(1<<j));
    }
    static bool Choose(int i,int groupA) {
        if(i==8){
            for(int s=0;s<8;s++)for(int w=freeMask;;w=(w-1)&freeMask){
                bool x=false,y=false;
                for(int j=0;j<8;j++)if((w&firstMask&(1<<j))!=0 && (((bl0[assigned[j]>>1]>>s)&1)^(assigned[j]&1))!=0)x=true;
                for(int j=0;j<8;j++)if((w&(freeMask^firstMask)&(1<<j))!=0 && (((((x?blA:bl0)[assigned[j]>>1])>>s)&1)^(assigned[j]&1))!=0)y=true;
                int delta=(x?dX:0)^(y?dY:0)^(x&&y?dd:0);
                if(((delta^w)&(1<<s))!=0)return false;
                if(w==0)break;
            }
            int active=Pop(freeMask);assignments[active]++;if(active!=4)return false;
            for(int g=0;g<Limit;g++){output.Write((byte)sigA[g]);output.Write((byte)sigB[g]);}
            output.Write((byte)saveA);output.Write((byte)saveB);output.Write((byte)saveBA);output.Write((byte)saveBB);output.Write((byte)saveRoot);
            output.Write((byte)firstMask);output.Write((byte)freeMask);
            for(int j=0;j<8;j++)output.Write((byte)(((freeMask&(1<<j))!=0)?assigned[j]:255));
            return false;
        }
        if((freeMask&(1<<i))==0)return Choose(i+1,groupA);
        bool a=(groupA&(1<<i))!=0;
        List<int> choices=a?ax[i]:by[i];
        foreach(int item in choices) {
            bool ok=true;
            for(int j=0;j<i;j++)if((freeMask&(1<<j))!=0 && ((groupA>>j)&1)!=(a?1:0)) {
                if(!(a?Compatible(i,item,j,assigned[j]):Compatible(j,assigned[j],i,item))){ok=false;break;}
            }
            if(ok){assigned[i]=item;if(Choose(i+1,groupA))return true;}
        }
        return false;
    }
    static bool Test(int a,int b,int role,int toggleA,int toggleB,int root) {
        int current=Block(table[root],role);
        if(profile[current]==0)return false;
        dX=Block(table[root],role^toggleA)^current;dY=Block(table[root],role^toggleB)^current;
        if(Pop(dX)<2 || Pop(dY)<2 || Pop(dX|dY)<4)return false;
        dd=Block(table[root],role^toggleA^toggleB)^current^dX^dY;
        int A=0,B=0,both=(1<<a)|(1<<b);
        for(int i=0;i<8;i++){ax[i].Clear();by[i].Clear();}
        for(int w=0;w<=Const;w++) {
            if(w>=Inputs+coreSize && w!=Const)continue;
            if((dep[w]&(1<<b))!=0)continue;
            bl0[w]=Block(table[w],role);blA[w]=Block(table[w],role^toggleA);
            for(int phase=0;phase<2;phase++) {
                int value=bl0[w]^(phase*255),key=2*w+phase;
                if((dep[w]&both)==0){int i=Single(dX&value);if(i>=0){A|=1<<i;ax[i].Add(key);}}
                int j=Single(dY&value);if(j>=0){B|=1<<j;by[j].Add(key);}
            }
        }
        if(Pop(A|B)<4 || Pop(A)<2 || Pop(B)<2)return false;
        saveA=a;saveB=b;saveBA=(role&toggleA)==0?0:1;saveBB=(role&toggleB)==0?0:1;saveRoot=root;
        for(int am=A;am!=0;am=(am-1)&A)if(Pop(am)==2){
            int rest=B&~am;
            for(int bm=rest;bm!=0;bm=(bm-1)&rest)if(Pop(bm)==2 && allowed[256*current+(am|bm)]!=0){
                firstMask=am;freeMask=am|bm;singleSplits++;splits[Pop(freeMask)]++;Choose(0,am);
            }
        }
        return false;
    }
    static void Signed(int g) {
        if(passed>0)return;
        if(g==Limit){
            evaluations++;
            for(int p=0;p<5;p++)for(int q=p+1;q<5;q++)for(int root=5;root<5+Limit;root++) {
                int pairMask=(1<<p)|(1<<q);if((dep[root]&pairMask)!=pairMask)continue;
                for(int val=0;val<4;val++) {
                    int role=bases[p,q]+val;roots++;
                    if(Test(p,q,role,1,2,root) || Test(q,p,role,2,1,root)){passed++;return;}
                }
            }
            return;
        }
        for(int p=0;p<((first[g]&1)==0?2:1);p++)for(int q=0;q<((first[g]&2)==0?2:1);q++) {
            uint x=table[left[g]],y=table[right[g]],z=(p==0?x:~x)&(q==0?y:~y);
            if(z==0||z==uint.MaxValue)continue;
            bool fresh=true;for(int i=0;i<Inputs+g;i++)if(z==table[i]||z==~table[i]){fresh=false;break;}
            if(!fresh)continue;table[Inputs+g]=z;sigA[g]=2*left[g]+p;sigB[g]=2*right[g]+q;Signed(g+1);
        }
    }
    static void Pair(int g,int used,int a,int b,int fresh) {
        int hi=Math.Max(a,b),key=16*hi+Math.Min(a,b);
        for(int i=Math.Max(0,hi-Inputs+1);i<g;i++)if(keys[i]>key)return;
        left[g]=a;right[g]=b;keys[g]=key;first[g]=fresh;dep[Inputs+g]=dep[a]|dep[b];
        Build(g+1,used+Pop(fresh));
    }
    static void Build(int g,int used) {
        if(passed>0)return;
        if(g==Limit){topo++;Signed(0);return;}
        for(int a=0;a<Inputs+g;a++) {
            if(a>=used && a<Inputs)continue;
            for(int b=a+1;b<Inputs+g;b++)if(!(b>=used && b<Inputs))Pair(g,used,a,b,0);
            if(used<Inputs)Pair(g,used,a,used,2);
        }
        if(used+1<Inputs)Pair(g,used,used,used+1,3);
    }
    static void Main(string[] args) {
        int idx=0;
        for(int p=0;p<5;p++)for(int q=p+1;q<5;q++) {
            bases[p,q]=idx;
            for(int x=0;x<32;x++) {
                int role=idx+((x>>p)&1)+2*((x>>q)&1),y=0,k=0;
                for(int i=0;i<5;i++)if(i!=p&&i!=q){y|=((x>>i)&1)<<k;k++;}
                for(int bits=0;bits<256;bits++)if((bits&(1<<(x&7)))!=0)lut[role,x>>3,bits,0]|=(byte)(1<<y);
            }
            idx+=4;
        }
        for(int i=0;i<Inputs;i++)for(int x=0;x<32;x++)if(((x>>i)&1)!=0)table[i]|=1u<<x;
        for(int i=0;i<Inputs;i++)dep[i]=1<<i;
        for(int i=0;i<8;i++){ax[i]=new List<int>();by[i]=new List<int>();}
        if (args.Length == 1 && args[0] == "control") {
            // F = !b & ITE(c, flagB, flagA), with flagA and flagB selecting
            // data at addresses (0,1) and (4,5) using the selector a.
            int[] aa = {6,8,11,3}, bb = {5,4,13,15};
            coreSize = aa.Length;
            for (int i=0; i<coreSize; i++) {
                int x=aa[i]/2, y=bb[i]/2;
                table[5+i] = ((aa[i]&1)==0 ? table[x] : ~table[x]) &
                             ((bb[i]&1)==0 ? table[y] : ~table[y]);
                dep[5+i]=dep[x]|dep[y]; sigA[i]=aa[i]; sigB[i]=bb[i];
            }
            profile=new byte[256];profile[0]=1;
            allowed=new byte[65536];allowed[51]=1;
            using(output=new BinaryWriter(Stream.Null)) Test(3,4,bases[3,4],1,2,8);
            if (assignments[4]==0) throw new Exception("four-data two-flag control missed");
            Console.WriteLine("Two-flag four-data control recognized");
            return;
        }
        allowed=File.ReadAllBytes(args[0]);profile=new byte[256];for(int i=0;i<65536;i++)if(allowed[i]!=0)profile[i>>8]=1;
        using(output=new BinaryWriter(new BufferedStream(File.Create(args[1]),1<<20))){Build(0,0);}
        for(int n=4;n<=4;n++)Console.WriteLine("free {0}: {1} singleton splits, {2} exact cofactor wirings",n,splits[n],assignments[n]);
        Console.WriteLine("two retained groups: {0} topologies {1} signed circuits {2} flag and root trials {3} singleton splits; completion code {4}",topo,evaluations,roots,singleSplits,passed);
    }
}
