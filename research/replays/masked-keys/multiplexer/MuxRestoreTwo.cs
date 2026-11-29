// Restore the two absent data to a specified two-triple cofactor by two conditional clamps.
using System;
using System.Collections.Generic;
using System.IO;

class MuxRestoreTwo {
    const int Const=12, CL=13, CR=14;
    static int g,flA,flB,ba,bb,root,A,F,guardStart,outputSocket;
    static int[] original=new int[32],sockets=new int[32],edges=new int[13],flagFor=new int[8];
    static int[] carrier=new int[2],guard=new int[2],to=new int[2],order=new int[15],mark=new int[15];
    static int count,stamp=1,clamps;
    static ulong[,] values=new ulong[15,8],initial=new ulong[13,8];static ulong[] ybits=new ulong[8],baseOut=new ulong[8];
    static List<Option>[] options={new List<Option>(),new List<Option>()};static int[] missing=new int[2];
    static long records,singles,pairTrials,pairRoutes;
    struct Option {public int v,S,t,w,phase; public Option(int v0,int s0,int t0,int w0,int p0){v=v0;S=s0;t=t0;w=w0;phase=p0;}
        public override string ToString(){return string.Format("v={0} sockets={1} clamp={2} guard={3} sign={4}",v,S,t,w,phase);}}
    static ulong Sign(int x){return (x&1)==0?0UL:ulong.MaxValue;}
    static bool Real(int w){return w<5+g || w==Const;}
    static void Setup(){
        guardStart=2*g;outputSocket=guardStart+8;original[outputSocket]=2*root;
        Array.Clear(edges,0,edges.Length);int which=0,absent=0;
        for(int i=0;i<8;i++){
            if((F&(1<<i))==0){missing[absent++]=i;continue;}
            flagFor[i]=(A&(1<<i))!=0?flA:flB;ulong vals=0;
            for(int v=0;v<64;v++)if((v&(1<<which))!=0)vals|=1UL<<v;
            ybits[i]=vals;which++;
        }
        for(int socket=0;socket<=outputSocket;socket++)if(socket<guardStart||socket==outputSocket||(F&(1<<(socket-guardStart)))!=0){
            edges[original[socket]>>1]|=1<<socket;
        }
        int selector=0;
        for(int w=0;w<5;w++)if(w!=flA&&w!=flB){for(int s=0;s<8;s++)values[w,s]=((s>>selector)&1)==0?0:ulong.MaxValue;selector++;}
    }
    static bool Visit(int w){
        if(w==Const || (w<5 && w!=flA&&w!=flB))return true;
        if(mark[w]==stamp)return true;if(mark[w]==-stamp)return false;mark[w]=-stamp;
        if(w==flA||w==flB){
            for(int i=0;i<8;i++)if((F&(1<<i))!=0 && flagFor[i]==w && !Visit(sockets[guardStart+i]>>1))return false;
        }else if(w==CL||w==CR){int j=w-CL;if(!Visit(carrier[j])||!Visit(guard[j]>>1))return false;}
        else {int i=2*(w-5);if(!Visit(sockets[i]>>1)||!Visit(sockets[i+1]>>1))return false;}
        mark[w]=stamp;order[count++]=w;return true;
    }
    static bool Schedule(){
        stamp++;if(stamp>1000000000){Array.Clear(mark,0,mark.Length);stamp=1;}count=0;
        for(int w=0;w<5+g;w++)if(!Visit(w))return false;
        for(int j=0;j<clamps;j++)if(!Visit(CL+j))return false;
        return true;
    }
    static void Compute(int flipped){
        for(int p=0;p<count;p++){
            int w=order[p];
            if(w==flA||w==flB){
                for(int s=0;s<8;s++)values[w,s]=0;
                for(int i=0;i<8;i++)if((F&(1<<i))!=0 && flagFor[i]==w){
                    int e=guardStart+i,source=sockets[e],v=source>>1;ulong ph=Sign(source^((flipped>>e)&1));
                    for(int s=0;s<8;s++)values[w,s]|=ybits[i]&(values[v,s]^ph);
                }
                if((w==flA?ba:bb)!=0)for(int s=0;s<8;s++)values[w,s]=~values[w,s];
            }else if(w==CL||w==CR){
                int j=w-CL,v=carrier[j],u=guard[j]>>1;ulong ps=Sign(guard[j]);
                for(int s=0;s<8;s++){ulong x=values[v,s],y=values[u,s]^ps;values[w,s]=to[j]==0?x&~y:x|y;}
            }else{
                int e=2*(w-5),x=sockets[e],y=sockets[e+1],u=x>>1,v=y>>1;
                ulong ps=Sign(x^((flipped>>e)&1)),pt=Sign(y^((flipped>>(e+1))&1));
                for(int s=0;s<8;s++)values[w,s]=(values[u,s]^ps)&(values[v,s]^pt);
            }
        }
    }
    static void Single(){
        options[0].Clear();options[1].Clear();Array.Copy(original,sockets,32);clamps=0;
        if(!Schedule())throw new Exception("cyclic cofactor record");Compute(0);
        for(int s=0;s<8;s++){
            baseOut[s]=values[root,s];
            if((F&(1<<s))!=0){ulong word=baseOut[s]^ybits[s];if(word!=0 && word!=ulong.MaxValue)throw new Exception("invalid cofactor selected row");}
            else if(baseOut[s]!=0 && baseOut[s]!=ulong.MaxValue)throw new Exception("invalid cofactor fixed row");
            for(int w=0;w<13;w++)initial[w,s]=values[w,s];
        }
        ulong[] delta=new ulong[8];
        for(int v=0;v<13;v++)if(Real(v))for(int S=edges[v];S!=0;S=(S-1)&edges[v]){
            Compute(S);ulong final=Sign((S>>outputSocket)&1);
            for(int s=0;s<8;s++)delta[s]=baseOut[s]^values[root,s]^final;
            for(int h=0;h<2;h++){
                int aim=missing[h];if(delta[aim]!=ulong.MaxValue)continue;
                for(int t=0;t<2;t++){
                    ulong clip=t==0?0:ulong.MaxValue;if((initial[v,aim]^clip)!=ulong.MaxValue)continue;
                    for(int w=0;w<13;w++)if(Real(w))for(int ph=0;ph<2;ph++){
                        ulong ws=ph==0?0:ulong.MaxValue;if((initial[w,aim]^ws)!=ulong.MaxValue)continue;
                        bool ok=true;for(int s=0;s<8;s++)if(s!=aim && (delta[s]&(initial[v,s]^clip)&(initial[w,s]^ws))!=0){ok=false;break;}
                        if(ok)options[h].Add(new Option(v,S,t,w,ph));
                    }
                }
            }
        }
    }
    static bool Pair(Option x,Option y){
        pairTrials++;bool same=x.v==y.v,overlap=(x.S&y.S)!=0;clamps=2;
        for(int mode=0;mode<3;mode++){
            if((mode==0&&overlap)||(mode==1&&!(same&&(y.S&~x.S)==0))||(mode==2&&!(same&&(x.S&~y.S)==0)))continue;
            for(int e=0;e<=outputSocket;e++){
                bool l=(x.S&(1<<e))!=0,r=(y.S&(1<<e))!=0;
                sockets[e]=(!l&&!r)?original[e]:2*(l&&(!r||mode==2)?CL:CR)+(original[e]&1);
            }
            carrier[0]=mode==2?CR:x.v;carrier[1]=mode==1?CL:y.v;to[0]=x.t;to[1]=y.t;
            for(int gx=0;gx<=(x.w==y.v?1:0);gx++)for(int gy=0;gy<=(y.w==x.v?1:0);gy++){
                guard[0]=2*(gx==0?x.w:CR)+x.phase;guard[1]=2*(gy==0?y.w:CL)+y.phase;
                if(!Schedule())continue;pairRoutes++;Compute(0);
                int outwire=sockets[outputSocket]>>1;ulong outSign=Sign(sockets[outputSocket]);bool ok=true;
                for(int s=0;s<8;s++){
                    ulong want=baseOut[s]^(((F&(1<<s))==0)?ulong.MaxValue:0UL);
                    if((values[outwire,s]^outSign)!=want){ok=false;break;}
                }
                if(ok){Console.WriteLine("extensions: {0} / {1} chain={2} guard-source-flags={3},{4}",x,y,mode,gx,gy);return true;}
            }
        }
        return false;
    }
    static bool Test(){
        records++;Setup();Single();if(options[0].Count!=0&&options[1].Count!=0)singles++;
        foreach(Option x in options[0])foreach(Option y in options[1])if(Pair(x,y))return true;
        return false;
    }
    static void Read(byte[] record){
        g=6;int j=0;for(int i=0;i<2*g;i++)original[i]=record[j++];
        flA=record[j++];flB=record[j++];ba=record[j++];bb=record[j++];root=record[j++];A=record[j++];F=record[j++];
        for(int i=0;i<8;i++)original[2*g+i]=record[j++];
    }
    static void Positive(){
        // Four shared low-selector minterms; two three-data groups both miss the fourth minterm.
        g=7;flA=3;flB=4;ba=bb=0;root=11;A=7;F=119;
        int[] x={1,0,1,0,6,8,19},y={3,3,2,2,5,4,21};
        for(int i=0;i<g;i++){original[2*i]=x[i];original[2*i+1]=y[i];}
        for(int i=0;i<8;i++)original[2*g+i]=2*(5+(i&3));
        Console.WriteLine("restores both data in a known 21-gate circuit {0}",Test());
    }
    static void Main(string[] args){
        if(args[0]=="known21"){Positive();return;}
        using(var f=new BinaryReader(new BufferedStream(File.OpenRead(args[0]),1<<20))){
            while(f.BaseStream.Position<f.BaseStream.Length){byte[] rec=f.ReadBytes(27);if(rec.Length!=27)throw new Exception("partial cofactor record");
                Read(rec);if(Test()){Console.WriteLine("full twenty-gate witness record {0} {1}",records,BitConverter.ToString(rec));return;}}
        }
        Console.WriteLine("{0} cofactors, {1} pass both singleton extensions, {2} option pairs, {3} acyclic pair-wirings, zero full extensions",records,singles,pairTrials,pairRoutes);
    }
}
