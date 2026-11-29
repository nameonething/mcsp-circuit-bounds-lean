// Seven free MUX data: test the last possible 17-gate grouped form, with flags of sizes 3,3,1.
using System;
using System.Collections.Generic;

class MuxThreeFlagsSeven {
    const int N=6,L=6,C=14;
    static int[] a=new int[L],b=new int[L],key=new int[L],fresh=new int[L],sa=new int[8],sb=new int[8];
    static ulong[] full=new ulong[15]; static int[] dep=new int[15],occur=new int[N];
    static byte[] lut=new byte[160*8*256];
    static int[,] flags=new int[20,3];
    static int[][] orders={new[]{0,1,2},new[]{0,2,1},new[]{1,0,2},new[]{1,2,0},new[]{2,0,1},new[]{2,1,0}};
    struct Job {public int role,root,zmask; public Job(int k,int r,int m){role=k;root=r;zmask=m;}}
    static Job[] jobs=new Job[130]; static int nj;
    static long top, signCount, trials, splitCount; static bool found;
    static int[] d=new int[3],baseWire=new int[15],order,owner=new int[8],chosen=new int[8];
    static int[,] raw=new int[15,8],can=new int[3,8];
    static int rootNow,omitted,wireCount=N+L;
    static int Pop(int x){int n=0;while(x!=0){x&=x-1;n++;}return n;}
    static bool Literal(int x){return x==0||x==255||x==15||x==240||x==51||x==204||x==85||x==170;}
    static int BitIndex(int x){int i=0;while((1<<i)!=x)i++;return i;}
    static int Block(ulong v,int k) {
        int j=k<<11;
        return lut[j+(int)(v&255)]|lut[j+256+(int)((v>>8)&255)]|lut[j+512+(int)((v>>16)&255)]|lut[j+768+(int)((v>>24)&255)]|
            lut[j+1024+(int)((v>>32)&255)]|lut[j+1280+(int)((v>>40)&255)]|lut[j+1536+(int)((v>>48)&255)]|lut[j+1792+(int)(v>>56)];
    }
    static bool Guard(int signed,int flips,int s){return (((raw[signed>>1,flips]>>s)&1)^(signed&1))!=0;}
    static bool PairOK(int i,int ai,int j,int aj){
        for(int s=0;s<8;s++){
            int flips=0;
            foreach(int g in order) {
                bool on=owner[i]==g && Guard(ai,flips,s);
                if(owner[j]==g && Guard(aj,flips,s))on=true;
                if(on)flips|=1<<g;
            }
            int change=((raw[rootNow,flips]^raw[rootNow,0])>>s)&1;
            if(change!=((s==i||s==j)?1:0))return false;
        }
        return true;
    }
    static bool Pick(int i){
        if(i==8)return true;if(i==omitted)return Pick(i+1);
        int opts=can[owner[i],i];
        while(opts!=0){int one=opts&(-opts);opts^=one;int item=BitIndex(one);bool ok=true;
            for(int j=0;j<i;j++)if(j!=omitted && !PairOK(i,item,j,chosen[j])){ok=false;break;}
            if(ok){chosen[i]=item;if(Pick(i+1))return true;}
        }
        return false;
    }
    static bool OrderTest(int rr,int state,int role,int[] chronological,int zmask){
        int[] cover={0,0,0};int earlierPrimary=0;
        Array.Clear(can,0,can.Length);
        int allFlags=(1<<flags[role,0])|(1<<flags[role,1])|(1<<flags[role,2]);
        for(int pos=0;pos<3;pos++) {
            int g=chronological[pos],excluded=allFlags^earlierPrimary;
            for(int w=0;w<=C;w++)if((w<wireCount || w==C) && (dep[w]&excluded)==0)for(int phase=0;phase<2;phase++){
                int s=d[g]&(baseWire[w]^(phase*255));
                if(s!=0 && (s&(s-1))==0){int i=BitIndex(s);cover[g]|=s;can[g,i]|=1<<(2*w+phase);}
            }
            earlierPrimary|=1<<flags[role,g];
        }
        if(Pop(cover[0]|cover[1]|cover[2])<7)return false;
        order=chronological;rootNow=rr;
        for(int z=0;z<3;z++)if((zmask&(1<<z))!=0){
            int x=(z+1)%3,y=(z+2)%3;if(Pop(cover[x])<3||Pop(cover[y])<3||cover[z]==0)continue;
            for(int sub=cover[x];sub!=0;sub=(sub-1)&cover[x])if(Pop(sub)==3){
                int ys=cover[y]&~sub;
                for(int v=ys;v!=0;v=(v-1)&ys)if(Pop(v)==3){
                    int zs=cover[z]&~(sub|v);
                    while(zs!=0){int zz=zs&(-zs);zs^=zz;splitCount++;
                        omitted=BitIndex(255^(sub|v|zz));
                        for(int i=0;i<8;i++)owner[i]=((sub>>i)&1)!=0?x:(((v>>i)&1)!=0?y:z);
                        for(int w=0;w<=C;w++)if(w<wireCount || w==C)for(int flips=0;flips<8;flips++)raw[w,flips]=Block(full[w],(role<<3)+(state^flips));
                        if(Pick(0)){
                            Console.WriteLine("possible root {0} role {1} state {2} missing {3} groups {4}/{5}/{6}",rr,role,state,omitted,sub,v,zz);
                            for(int i=0;i<wireCount-N;i++)Console.Write(" ({0},{1})",sa[i],sb[i]);Console.WriteLine();
                            for(int i=0;i<8;i++)Console.Write(" {0}",chosen[i]);Console.WriteLine();return true;
                        }
                    }
                }
            }
        }
        return false;
    }
    static void Check(){
        for(int j=0;j<nj;j++){
            Job job=jobs[j];int role=job.role,rr=job.root;ulong v=full[rr];
            for(int state=1;state<8;state++){
                int possibleZ=job.zmask&state;if(possibleZ==0)continue;
                trials++;int ii=(role<<3)+state,t=Block(v,ii);if(!Literal(t))continue;
                d[0]=t^Block(v,ii^1);d[1]=t^Block(v,ii^2);d[2]=t^Block(v,ii^4);
                if(d[0]==0 || d[1]==0 || d[2]==0 || Pop(d[0]|d[1]|d[2])<7)continue;
                int small=(Pop(d[0])<3?1:0)|(Pop(d[1])<3?2:0)|(Pop(d[2])<3?4:0);
                if(small!=0){if((small&(small-1))!=0 || (small&possibleZ)==0)continue;possibleZ&=small;}
                for(int w=0;w<=C;w++)if(w<wireCount || w==C)baseWire[w]=Block(full[w],ii);
                foreach(int[] ord in orders)if(OrderTest(rr,state,role,ord,possibleZ)){found=true;return;}
            }
        }
    }
    static void Signs(int g){
        if(found)return;
        if(g==L){signCount++;Check();return;}
        for(int p=0;p<((fresh[g]&1)==0?2:1);p++)for(int q=0;q<((fresh[g]&2)==0?2:1);q++){
            ulong u=full[a[g]],v=full[b[g]],z=(p==0?u:~u)&(q==0?v:~v);
            if(z==0||z==ulong.MaxValue)continue;bool ok=true;
            for(int i=0;i<N+g;i++)if(z==full[i]||z==~full[i]){ok=false;break;}
            if(!ok)continue;full[N+g]=z;sa[g]=2*a[g]+p;sb[g]=2*b[g]+q;Signs(g+1);
        }
    }
    static void Jobs(){
        Array.Clear(occur,0,occur.Length);for(int i=0;i<L;i++){if(a[i]<N)occur[a[i]]++;if(b[i]<N)occur[b[i]]++;}
        nj=0;
        for(int t=0;t<20;t++){
            int mask=0,isolated=0;for(int i=0;i<3;i++){mask|=1<<flags[t,i];if(occur[flags[t,i]]==1)isolated|=1<<i;}
            if(isolated==0)continue;
            for(int r=N;r<N+L;r++)if((dep[r]&mask)==mask)jobs[nj++]=new Job(t,r,isolated);
        }
    }
    static void Pair(int g,int used,int x,int y,int f){
        int hi=Math.Max(x,y),k=16*hi+Math.Min(x,y);
        for(int i=Math.Max(0,hi-N+1);i<g;i++)if(key[i]>k)return;
        a[g]=x;b[g]=y;fresh[g]=f;key[g]=k;dep[N+g]=dep[x]|dep[y];Build(g+1,used+Pop(f));
    }
    static void Build(int g,int used){
        if(found)return;if(g==L){top++;Jobs();Signs(0);return;}
        for(int x=0;x<N+g;x++){
            if(x>=used&&x<N)continue;
            for(int y=x+1;y<N+g;y++)if(!(y>=used&&y<N))Pair(g,used,x,y,0);
            if(used<N)Pair(g,used,x,used,2);
        }
        if(used+1<N)Pair(g,used,used,used+1,3);
    }
    static void Main(string[] args){
        int t=0;
        for(int p=0;p<N;p++)for(int q=p+1;q<N;q++)for(int r=q+1;r<N;r++){
            flags[t,0]=p;flags[t,1]=q;flags[t,2]=r;
            for(int x=0;x<64;x++){
                int state=((x>>p)&1)|(((x>>q)&1)<<1)|(((x>>r)&1)<<2),s=0,pos=0;
                for(int i=0;i<N;i++)if(i!=p&&i!=q&&i!=r){s|=((x>>i)&1)<<pos;pos++;}
                int baseIndex=(((t<<3)+state)<<11)+((x>>3)<<8);
                for(int b=0;b<256;b++)if((b&(1<<(x&7)))!=0)lut[baseIndex+b]|=(byte)(1<<s);
            }
            t++;
        }
        for(int i=0;i<N;i++){dep[i]=1<<i;for(int x=0;x<64;x++)if(((x>>i)&1)!=0)full[i]|=1UL<<x;}
        if(args.Length>0 && args[0]=="known19") {
            int[] x={1,0,1,0,7,21,8,23},y={3,3,2,2,10,5,4,25};
            wireCount=14;
            for(int i=0;i<x.Length;i++){
                int u=x[i]>>1,v=y[i]>>1;
                full[N+i]=((x[i]&1)==0?full[u]:~full[u])&((y[i]&1)==0?full[v]:~full[v]);
                dep[N+i]=dep[u]|dep[v];
                sa[i]=x[i];sb[i]=y[i];
            }
            nj=1;jobs[0]=new Job(19,13,4);Check();Console.WriteLine("known seven-data 19-gate example survives {0}",found);return;
        }
        Build(0,0);Console.WriteLine("{0} topologies; {1} signed; {2} flag-root trials; {3} singleton splits; any pair-compatible {4}",top,signCount,trials,splitCount,found);
    }
}
