// Probe five-gate restoration of two data from recorded optimal five-free circuits.
using System;
using System.IO;
using System.Collections.Generic;

class MuxBadRestore {
    struct Clamp {public int wire,bit;public ulong cut;public Clamp(int w,ulong c,int b){wire=w;cut=c;bit=b;}}
    static int[] left=new int[32],right=new int[32],hits=new int[8];
    static ulong[] occupied=new ulong[48],upstream=new ulong[48];
    static ulong[,] basis=new ulong[48,8],table=new ulong[48,8];
    static ulong[] delta=new ulong[8];
    static int needed,active,root,size,end;static bool serialOnly,parallelOnly;static long records,dual,serial;
    static ulong neg(int code){return (code&1)==0?0:ulong.MaxValue;}
    static int pop(int x){int c=0;while(x!=0){x&=x-1;c++;}return c;}
    static void Read(string line){
        int[] parts=Array.ConvertAll(line.Split(','),int.Parse);
        active=parts[0];root=parts[1];size=parts.Length-2;end=12+size;
        Array.Clear(occupied,0,occupied.Length);Array.Clear(upstream,0,upstream.Length);
        Array.Clear(table,0,table.Length);Array.Clear(basis,0,basis.Length);
        for(int g=0;g<size;g++){
            int key=parts[2+g],a=key/128,b=key%128;
            left[g]=a;right[g]=b;ulong u=1ul<<(2*g),v=u<<1;
            occupied[a>>1]|=u;occupied[b>>1]|=v;upstream[12+g]=u|v|upstream[a>>1]|upstream[b>>1];
        }
        occupied[root>>1]|=1ul<<(2*size);
        for(int a=0;a<8;a++)for(int i=0;i<3;i++)table[1+i,a]=neg(a>>i);
        int rank=0;
        for(int i=0;i<8;i++)if((active&(1<<i))!=0){
            ulong v=0;for(int x=0;x<64;x++)if(((x>>rank)&1)!=0)v|=1ul<<x;
            for(int s=0;s<8;s++)table[4+i,s]=v;rank++;
        }
        Eval(0,0);
        for(int g=0;g<end;g++)for(int a=0;a<8;a++)basis[g,a]=table[g,a];
    }
    static void Eval(ulong forced,ulong ones){
        for(int g=0;g<size;g++){
            int p=left[g],q=right[g],w=g+12;
            int masks=(int)((forced>>(2*g))&3ul);
            ulong x=neg(p),y=neg(q);
            if((masks&1)!=0)x^=neg((int)(ones>>(2*g)));
            if((masks&2)!=0)y^=neg((int)(ones>>(2*g+1)));
            for(int s=0;s<8;s++)table[w,s]=(x^((masks&1)==0?table[p>>1,s]:0))&(y^((masks&2)==0?table[q>>1,s]:0));
        }
    }
    static int Setup(ulong forced,ulong ones){
        Eval(forced,ones);ulong port=1ul<<(2*size);int set=0;
        for(int s=0;s<8;s++){
            delta[s]=basis[root>>1,s]^((forced&port)==0?table[root>>1,s]:neg((int)(ones>>(2*size))));
            if(delta[s]==ulong.MaxValue)set|=1<<s;
        }
        return set&~active;
    }
    static bool Match(ulong ports,int possible,int common){
        int found=0;
        for(int w=0;w<end;w++){
            if((upstream[w]&ports)!=0 || (w>=4&&w<12&&(active&(1<<(w-4)))==0))continue;
            for(int p=0;p<2;p++){
                int addr=-1;
                for(int s=0;s<8;s++){
                    ulong v=delta[s]&(basis[w,s]^neg(p));
                    if(common>=0)v&=basis[common>>1,s]^neg(common);
                    if(v==0)continue;
                    if(v!=ulong.MaxValue || (possible&(1<<s))==0 || addr>=0){addr=-1;break;}
                    addr=s;
                }
                if(addr>=0){hits[addr]=2*w+p;found|=1<<addr;}
            }
        }
        if(pop(found)<needed)return false;
        for(int s=0;s<8;s++)if((found&(1<<s))!=0)Console.Write(" address {0} guard {1}",s,hits[s]);
        Console.WriteLine();return true;
    }
    static bool Probe(){
        var options=new List<Clamp>();
        for(int w=0;w<end;w++)for(ulong cut=occupied[w];cut!=0;cut=(cut-1)&occupied[w])for(int t=0;t<2;t++)options.Add(new Clamp(w,cut,t));
        if(!parallelOnly)foreach(var x in options){
            int possible=Setup(x.cut,x.bit==0?0:x.cut);
            if(pop(possible)<needed)continue;
            for(int w=0;w<end;w++)if((upstream[w]&x.cut)==0 && !(w>=4&&w<12&&(active&(1<<(w-4)))==0))for(int p=0;p<2;p++){
                serial++;
                if(Match(x.cut,possible,2*w+p)){Console.WriteLine("SERIAL carrier {0} cut {1} t {2} common {3}",x.wire,x.cut,x.bit,2*w+p);return true;}
            }
        }
        if(!serialOnly)for(int l=0;l<options.Count;l++)for(int h=l+1;h<options.Count;h++){
            Clamp x=options[l],y=options[h];
            if((x.cut&y.cut)!=0)continue;
            ulong forced=x.cut|y.cut,ones=(x.bit==0?0:x.cut)|(y.bit==0?0:y.cut);
            int possible=Setup(forced,ones);if(pop(possible)<needed)continue;dual++;
            if(Match(forced,possible,-1)){Console.WriteLine("PARALLEL {0} {1} {2} and {3} {4} {5}",x.wire,x.cut,x.bit,y.wire,y.cut,y.bit);return true;}
        }
        return false;
    }
    static void Main(string[] args){
        needed=int.Parse(args[0]);serialOnly=args[1]=="serial";parallelOnly=args[1]=="parallel";
        for(int i=2;i<args.Length;i++)foreach(string line in File.ReadLines(args[i])){
            Read(line);records++;if(Probe()){Console.WriteLine(line);return;}
        }
        Console.WriteLine("records {0}, serial {1}, parallel {2}, no requested insertion",records,serial,dual);
    }
}
