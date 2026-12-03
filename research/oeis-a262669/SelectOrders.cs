using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Write exactly those orders not covered by the proved density table.
// The small-order computation already includes 2,000,000. The penultimate
// endpoint 128,000,000 is covered by the next (unconditional) table row.
public static class FareyOrderSelector
{
    public static void Run(string folder)
    {
        int[] ends = {4000000,8000000,16000000,32000000,64000000,128000000};
        int[] cuts = {494,406,333,276,224,180};
        const int block = 250000;
        var primes = new List<int>();
        for (int p=2;p*p<=ends[^1];p++)
        {
            bool prime=true;
            foreach(int d in primes) { if(d*d>p)break; if(p%d==0){prime=false;break;} }
            if(prime)primes.Add(p);
        }
        int[] phi=new int[block], rest=new int[block];
        long[] counted=new long[ends.Length], work=new long[ends.Length];
        var writers=new List<BinaryWriter>();
        for (int i=0;i<ends.Length;i++)
        {
            string path=Path.Combine(folder,"middle-band-"+i+".bin");
            writers.Add(new BinaryWriter(new BufferedStream(File.Create(path+".tmp"),1<<18)));
        }
        long total=0;
        try
        {
            for(int first=1;first<ends[^1];first+=block)
            {
                int length=Math.Min(block,ends[^1]-first);
                for(int j=0;j<length;j++)phi[j]=rest[j]=first+j;
                int last=first+length-1;
                foreach(int p in primes)
                {
                    if(p*p>last)break;
                    int offset=(p-first%p)%p;
                    for(int j=offset;j<length;j+=p)
                    {
                        phi[j]-=phi[j]/p;
                        do {rest[j]/=p;} while(rest[j]%p==0);
                    }
                }
                for(int j=0;j<length;j++)
                {
                    int q=first+j, h=phi[j]; if(rest[j]>1)h-=h/rest[j];
                    long prev=total;total+=h;
                    if(q<=2000000)continue;
                    int ix=0;while(q>=ends[ix])ix++;
                    if(1000L*h>=(long)cuts[ix]*q)continue;
                    writers[ix].Write(q);writers[ix].Write(h);writers[ix].Write(prev);
                    counted[ix]++; work[ix]+=q;
                }
            }
        }
        finally {foreach(var w in writers)w.Dispose();}
        for(int i=0;i<ends.Length;i++)
        {
            string path=Path.Combine(folder,"middle-band-"+i+".bin");
            if(new FileInfo(path+".tmp").Length!=16*counted[i])throw new Exception("Incomplete band");
            File.Move(path+".tmp",path,true);
            Console.WriteLine(i+"  "+counted[i]+" orders; sum of orders = "+work[i]);
        }
        Console.WriteLine("Total remaining: "+counted.Sum()+"; sum of orders: "+work.Sum());
    }
}
