// Necessary and, for the two explicit ORs, sufficient response tests for two four-data clusters.
using System;
using System.Collections.Generic;

class MuxTwoClustersSeven {
    const int Inputs=5, Limit=5, Const=12;
    static int[] left=new int[Limit],right=new int[Limit],keys=new int[Limit],first=new int[Limit];
    static int[] dep=new int[13],bl0=new int[13],blA=new int[13];
    static uint[] table=new uint[13];
    static byte[,,,] lut=new byte[40,4,256,1];
    static int[,] bases=new int[5,5];
    static long topo,evaluations,roots,passed,singleSplits;
    static List<int>[] ax=new List<int>[8], by=new List<int>[8];
    static int[] assigned=new int[8];
    static int dX,dY,dd,coreSize=Limit,omitted;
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
        if(i==8)return true; if(i==omitted)return Choose(i+1,groupA);
        bool a=(groupA&(1<<i))!=0;
        List<int> choices=a?ax[i]:by[i];
        foreach(int item in choices) {
            bool ok=true;
            for(int j=0;j<i;j++)if(j!=omitted && ((groupA>>j)&1)!=(a?1:0)) {
                if(!(a?Compatible(i,item,j,assigned[j]):Compatible(j,assigned[j],i,item))){ok=false;break;}
            }
            if(ok){assigned[i]=item;if(Choose(i+1,groupA))return true;}
        }
        return false;
    }
    static bool Test(int a,int b,int role,int toggleA,int toggleB,int root) {
        int current=Block(table[root],role);
        if(!(current==0 || current==255 || current==15 || current==240 || current==51 || current==204 || current==85 || current==170))return false;
        dX=Block(table[root],role^toggleA)^current;dY=Block(table[root],role^toggleB)^current;
        if(Pop(dX)<3 || Pop(dY)<3 || Pop(dX|dY)<7)return false;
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
        if(Pop(A|B)<7 || Pop(A)<3 || Pop(B)<3)return false;
        for(omitted=0;omitted<8;omitted++){ int free=255^(1<<omitted); if(((A|B)&free)!=free)continue;
        for(int mask=A;mask!=0;mask=(mask-1)&A)if((mask & ~free)==0 && (Pop(mask)==3 || Pop(mask)==4) && ((free^mask)&~B)==0) {
            singleSplits++;
            if(!Choose(0,mask))continue;
            Console.WriteLine("survives root={0} holes={1},{2} role={3} groupA={4}",root,a,b,role,mask);
            for(int i=0;i<8;i++)Console.Write(" {0}",assigned[i]);Console.WriteLine();return true;
        }}
        return false;
    }
    static void Signed(int g) {
        if(passed>0)return;
        if(g==Limit){
            evaluations++;
            for(int p=0;p<5;p++)for(int q=p+1;q<5;q++)for(int root=5;root<10;root++) {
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
            if(!fresh)continue;table[Inputs+g]=z;Signed(g+1);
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
        if(args.Length>0 && args[0]=="known19") {
            coreSize=7;
            int[] aa={1,0,1,0,6,8,19},bb={3,3,2,2,5,4,21};
            for(int i=0;i<7;i++) {
                int u=aa[i]>>1,v=bb[i]>>1;
                table[5+i]=((aa[i]&1)==0?table[u]:~table[u])&((bb[i]&1)==0?table[v]:~table[v]);
                dep[5+i]=dep[u]|dep[v];
            }
            Console.WriteLine("Known 19-gate seven-data two-flag example survives: {0}",Test(3,4,bases[3,4],1,2,11));return;
        }
        Build(0,0);
        Console.WriteLine("two groups with three and four data: {0} topologies {1} signed nodes {2} root trials {3} single splits {4} survive",topo,evaluations,roots,singleSplits,passed);
    }
}
