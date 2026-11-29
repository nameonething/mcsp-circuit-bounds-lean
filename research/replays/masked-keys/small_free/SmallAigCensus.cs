// Exact live AND-with-free-inversions census on 2, 3 or 4 essential inputs.
// The target file lists (unsigned truth word, target index) for the entire NPN orbits.
using System;
using System.IO;
using System.Collections.Generic;

class SmallAigCensus
{
    static int n, limit, mask, leftToFind;
    static int[] targets, words = new int[20], first = new int[16], pairKey = new int[16];
    static int[] left = new int[16], right = new int[16], gatePairs = new int[16];
    static HashSet<int> found = new HashSet<int>();
    static StreamWriter output;
    static long skeletons, assignments;

    static int Population(int value) {
        int count = 0;
        while (value != 0) { value &= value-1; ++count; }
        return count;
    }
    static void Signs(int g) {
        int u = words[left[g]], v = words[right[g]];
        for (int a=0; a<((first[g]&1)==0?2:1); ++a)
        for (int b=0; b<((first[g]&2)==0?2:1); ++b) {
            int z = (u ^ (a==0?0:mask)) & (v ^ (b==0?0:mask));
            gatePairs[g]=128*(2*left[g]+a)+2*right[g]+b;
            if (g+1==limit) {
                ++assignments;
                int id = targets[z]-1;
                if (id >= 0 && found.Add(id)) {
                    output.Write(id+" "+limit+" "+z);
                    for (int j=0;j<limit;++j) output.Write(" "+gatePairs[j]);
                    output.WriteLine();
                    output.Flush();
                }
            } else {
                bool duplicate = z==0 || z==mask;
                for(int j=0; !duplicate && j<n+g; ++j)
                    duplicate = words[j]==z || words[j]==(mask^z);
                if (!duplicate) { words[n+g]=z; Signs(g+1); }
            }
        }
    }
    static void Pair(int g, int used, int unseen, int a, int b, int fresh) {
        int high=Math.Max(a,b), key=32*high+Math.Min(a,b);
        for(int j=Math.Max(0,high-n+1);j<g;++j)
            if(pairKey[j]>key) return;
        pairKey[g]=key; left[g]=a; right[g]=b; first[g]=fresh;
        if(a>=n) unseen &= ~(1<<(a-n));
        if(b>=n) unseen &= ~(1<<(b-n));
        Build(g+1,used+Population(fresh),unseen | 1<<g);
    }
    static void Build(int g, int used, int unseen) {
        if(found.Count==leftToFind) return;
        if(g==limit) {
            if(used==n && unseen==1<<(g-1)) { ++skeletons; Signs(0); }
            return;
        }
        if(n-used+Population(unseen)+limit-g-1>2*(limit-g)) return;
        for(int a=0;a<n+g;++a) {
            if(a>=used && a<n) continue;
            for(int b=a+1;b<n+g;++b)
                if(b<used || b>=n) Pair(g,used,unseen,a,b,0);
            if(used<n) Pair(g,used,unseen,a,used,2);
        }
        if(used+1<n) Pair(g,used,unseen,used,used+1,3);
    }
    static void Main(string[] args) {
        n=int.Parse(args[0]);
        if(n<2 || n>4) throw new ArgumentException("arity must be in [2,4]");
        int rows=1<<n;
        mask=(1<<rows)-1;
        targets=new int[mask+1];
        var ids=new HashSet<int>();
        foreach(string line in File.ReadLines(args[2])) {
            string[] part=line.Split(' ');
            int word=int.Parse(part[0]), id=int.Parse(part[1]);
            targets[word]=id+1; ids.Add(id);
        }
        leftToFind=ids.Count;
        for(int j=0;j<n;j++) for(int i=0;i<rows;i++) words[j]|=((i>>j)&1)<<i;
        using(output=new StreamWriter(args[3])) {
            for(limit=n-1; limit<=int.Parse(args[1]) && found.Count<leftToFind; ++limit) {
                skeletons=0; assignments=0; Build(0,0,0);
                Console.WriteLine("{0} inputs {1} gates: {2} wirings, {3} evaluations, {4}/{5} classes",
                                  n,limit,skeletons,assignments,found.Count,leftToFind);
            }
        }
    }
}
