// Exhaustive opposite-reader test on four-free multiplexer circuit records.
// The two UInt64 blocks cover all eight addresses and 16 existing data settings.
using System;
using System.Collections.Generic;
using System.IO;

class MuxDoubleReader {
    struct Truth {
        public ulong low, high;
        public Truth(ulong a,ulong b){low=a;high=b;}
        public Truth Invert(){return new Truth(~low,~high);}
        public bool EqualsBits(Truth other){return low==other.low && high==other.high;}
    }
    struct Cut {
        public ulong ports;public bool value;
        public Cut(ulong pins,bool bit){ports=pins;value=bit;}
    }
    static readonly Truth Zero=new Truth(0,0),One=new Truth(ulong.MaxValue,ulong.MaxValue);
    static int mask,root,gates,wires;
    static int[] left,right;
    static ulong[] sockets;
    static Truth[] primary,current,firstValues,want;
    static long records,orderedCuts,simulations;
    static int totalHits;

    static Truth ReadSocket(int code,ulong port,Cut first,Cut second,Truth guard){
        Truth value=(first.ports&port)==0?current[code>>1]:(first.value?One:Zero);
        if((second.ports&port)!=0)
            value=second.value?new Truth(value.low|guard.low,value.high|guard.high)
                              :new Truth(value.low&~guard.low,value.high&~guard.high);
        return (code&1)==0?value:value.Invert();
    }
    static Truth Evaluate(Cut first,Cut second,Truth guard){
        for(int g=0;g<gates;g++){
            Truth a=ReadSocket(left[g],1UL<<(2*g),first,second,guard);
            Truth b=ReadSocket(right[g],2UL<<(2*g),first,second,guard);
            current[12+g]=new Truth(a.low&b.low,a.high&b.high);
        }
        return ReadSocket(root,1UL<<(2*gates),first,second,guard);
    }
    static Truth Slab(int s){
        ulong part=0xffffUL<<(16*(s&3));
        return s<4?new Truth(part,0):new Truth(0,part);
    }
    static void Load(string line){
        string[] parts=line.Split(',');
        mask=int.Parse(parts[0]);root=int.Parse(parts[1]);gates=parts.Length-2;wires=12+gates;
        if(gates>30)throw new Exception("record exceeds socket mask capacity");
        left=new int[gates];right=new int[gates];sockets=new ulong[wires];
        for(int g=0;g<gates;g++){
            int code=int.Parse(parts[g+2]);
            left[g]=code/128;right[g]=code%128;
            if((left[g]>>1)>=12+g || (right[g]>>1)>=12+g)throw new Exception("gate is out of order");
            sockets[left[g]>>1]|=1UL<<(2*g);sockets[right[g]>>1]|=2UL<<(2*g);
        }
        sockets[root>>1]|=1UL<<(2*gates);
        primary=new Truth[12];current=new Truth[wires];firstValues=new Truth[wires];want=new Truth[8];
        int[] rank=new int[8];int r=0;
        for(int i=0;i<8;i++)if((mask&(1<<i))!=0)rank[i]=r++;
        if(r!=4)throw new Exception("four free data required");
        for(int s=0;s<8;s++)for(int data=0;data<16;data++){
            int row=16*s+data;ulong bit=1UL<<(row&63);
            for(int w=1;w<12;w++){
                bool live=w<4?((s>>(w-1))&1)!=0:
                          ((mask&(1<<(w-4)))!=0 && ((data>>rank[w-4])&1)!=0);
                if(live){if(row<64)primary[w].low|=bit;else primary[w].high|=bit;}
            }
        }
        Array.Copy(primary,current,12);
        Truth baseOutput=Evaluate(new Cut(),new Cut(),Zero);
        for(int s=0;s<8;s++){
            Truth slab=Slab(s),v=new Truth(baseOutput.low&slab.low,baseOutput.high&slab.high);
            if((mask&(1<<s))!=0){
                Truth d=primary[4+s];
                if(!v.EqualsBits(new Truth(d.low&slab.low,d.high&slab.high)))throw new Exception("bad active address");
            }else if(!v.EqualsBits(Zero)&&!v.EqualsBits(slab))throw new Exception("bad fixed address");
            want[s]=new Truth(baseOutput.low^slab.low,baseOutput.high^slab.high);
        }
    }
    static List<Cut> Cuts(){
        var result=new List<Cut>();result.Add(new Cut());
        foreach(ulong outgoing in sockets)
            for(ulong p=outgoing;p!=0;p=(p-1)&outgoing){result.Add(new Cut(p,false));result.Add(new Cut(p,true));}
        return result;
    }
    static int Check(string line){
        Load(line);records++;
        var cuts=Cuts();int hits=0;
        foreach(Cut first in cuts){
            Evaluate(first,new Cut(),Zero);
            Array.Copy(current,firstValues,wires);
            foreach(Cut second in cuts){
                orderedCuts++;
                for(int g=0;g<wires;g++)for(int phase=0;phase<2;phase++){
                    Truth guard=phase==0?firstValues[g]:firstValues[g].Invert();
                    Truth value=Evaluate(first,second,guard);
                    simulations++;
                    for(int s=0;s<8;s++)if((mask&(1<<s))==0 && value.EqualsBits(want[s]))hits|=1<<s;
                }
            }
        }
        for(int i=0;i<8;i++)if((hits&(1<<i))!=0)totalHits++;
        return hits;
    }
    static void Positive(string line){
        Load(line);
        ulong outputPort=1UL<<(2*gates);
        Cut first=new Cut(outputPort,false),second=new Cut(outputPort,true);
        Truth start=Evaluate(new Cut(),new Cut(),Zero);
        Truth once=Evaluate(first,new Cut(),Zero);
        Truth guard=current[wires-1].Invert();
        Truth actual=Evaluate(first,second,guard);
        if(start.EqualsBits(once)||once.EqualsBits(actual)||!actual.EqualsBits(want[4]))
            throw new Exception("the supplied control does not realize both required changes");
        if((Check(line)&(1<<4))==0)throw new Exception("full census missed the overlap control");
        Console.WriteLine("Constructive opposite-reader control passes at address 4 with two nontrivial interventions on the output socket.");
    }
    static void Main(string[] args){
        if(args.Length==2&&args[0]=="control"){Positive(File.ReadAllLines(args[1])[0]);return;}
        foreach(string name in args)foreach(string row in File.ReadLines(name))Check(row);
        Console.WriteLine("{0} circuits, {1} ordered cut pairs, {2} guarded whole-table simulations, {3} missing-address hits",
                          records,orderedCuts,simulations,totalHits);
    }
}
