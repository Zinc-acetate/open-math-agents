using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using System.Threading.Tasks;

public static class FareySelectedVerifier
{
    private struct Request
    {
        public int N, H;
        public ulong A; // T(n-1)-1
    }

    private struct LargeFactors
    {
        public uint Inv0, Inv1, Inv2, Inv3, Lim0, Lim1, Lim2, Lim3;
        public int Count;

        public void Insert(uint p)
        {
            uint x=p;
            unchecked { for (int i=0;i<5;i++) x*=2-p*x; }
            if (unchecked(x*p)!=1U) throw new Exception("Invalid odd modular inverse");
            uint limit=uint.MaxValue/p;
            switch (Count++)
            {
                case 0: Inv0=x; Lim0=limit; break;
                case 1: Inv1=x; Lim1=limit; break;
                case 2: Inv2=x; Lim2=limit; break;
                case 3: Inv3=x; Lim3=limit; break;
                default: throw new Exception("Unexpected number of large prime factors");
            }
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public bool Avoids(uint v)
        {
            unchecked
            {
                return (Count<1 || v*Inv0>Lim0) && (Count<2 || v*Inv1>Lim1)
                    && (Count<3 || v*Inv2>Lim2) && (Count<4 || v*Inv3>Lim3);
            }
        }
    }

    private static ushort[] mask, spf;
    private static int prepared;

    public static void Prepare(int limit)
    {
        if (limit<=prepared) return;
        if (limit>128000000 || limit<1) throw new ArgumentOutOfRangeException(nameof(limit));
        mask = new ushort[limit+1];
        int[] small={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
        for(int i=0;i<small.Length;i++)
        {
            int p=small[i]; ushort bit=(ushort)(1<<i);
            for(int j=p;j<=limit;j+=p) mask[j]|=bit;
        }
        int umax=(int)(445L*limit/1000);
        spf=new ushort[umax+1];
        for(int p=2;p*p<=umax;p++) if(spf[p]==0)
            for(int j=p*p;j<=umax;j+=p) if(spf[j]==0)spf[j]=(ushort)p;
        prepared=limit;
    }

    private static LargeFactors Factor(int u)
    {
        var f=new LargeFactors();
        while(u>1)
        {
            int p=spf[u];
            if(p==0) { if(u>53)f.Insert((uint)u); break; }
            if(p>53)f.Insert((uint)p);
            do {u/=p;} while(u%p==0);
        }
        return f;
    }

    private static void Count(int worker, int threads, Request[] req, int[] sums)
    {
        int lo=(int)((31L*req[0].N+99)/100), hi=(int)(445L*req[^1].N/1000);
        int first=0, last=0;
        for(int u=lo+worker;u<=hi;u+=threads)
        {
            long aTest=1000L*u,bTest=100L*u;
            while(first<req.Length && 445L*req[first].N<aTest)first++;
            while(last<req.Length && 31L*req[last].N<=bTest)last++;
            if(first>=last)continue;
            uint ui=(uint)u;
            ulong reciprocal=ulong.MaxValue/ui+1;
            ushort bits=mask[u];
            LargeFactors factors=Factor(u);
            for(int j=first;j<last;j++)
            {
                ulong a=req[j].A;
                // High half of the product by ceil(2^64/u). The error in the
                // quotient is at most one; correct it with the exact product.
                uint v=(uint)Math.BigMul(a,reciprocal,out ulong unused);
                ulong product=(ulong)v*ui;
                if(product>a) {v--;product-=ui;}
                uint end=(uint)(a-product)+(uint)req[j].H;
                if(end<ui)continue;
                v++;
                int gained=0;
                if((bits&mask[v])==0 && factors.Avoids(v))gained++;
                if(end>=2U*ui && (bits&mask[v+1])==0 && factors.Avoids(v+1))gained++;
                // Testing only the first two possible partners is always a
                // lower bound. In the selected density bands there are at most two.
                sums[j]+=gained;
            }
        }
    }

    public static string Run(string input, int start, int requested, int threads, string output)
    {
        if(start<0 || requested<1 || threads<1 || threads>16)throw new ArgumentOutOfRangeException();
        long length=new FileInfo(input).Length;
        if(length%16!=0 || start>=length/16)throw new Exception("Invalid selection range");
        int count=(int)Math.Min(requested,length/16-start);
        var requests=new Request[count];
        byte[] inputBytes=new byte[count*16];
        using(var file=File.OpenRead(input)) {file.Seek(16L*start,SeekOrigin.Begin);file.ReadExactly(inputBytes);}
        using(var reader=new BinaryReader(new MemoryStream(inputBytes))) for(int j=0;j<count;j++)
        {
            int q=reader.ReadInt32(),h=reader.ReadInt32();long t=reader.ReadInt64();
            if(q<=2000000 || q>=128000000 || h<=0 || h>=q || t<=0 ||
               4*t<=(long)q*q || 1000L*h>=495L*q) throw new Exception("Invalid order record");
            if((UInt128)(ulong)(t+h)*1000 >= (UInt128)(uint)q*(uint)(q-1)*310 ||
               (UInt128)(uint)q*(uint)q*445*445 >= (UInt128)(ulong)t*1000*1000)
                throw new Exception("The selected substrip is outside the denominator range");
            if(j>0 && q<=requests[j-1].N)throw new Exception("Unsorted selection");
            requests[j]=new Request{N=q,H=h,A=(ulong)(t-1)};
        }
        Prepare(requests[^1].N);
        var timer=Stopwatch.StartNew();
        var values=new int[threads][];
        Parallel.For(0,threads,new ParallelOptions{MaxDegreeOfParallelism=threads}, t=>
        {
            values[t]=new int[count];Count(t,threads,requests,values[t]);
        });
        long min=long.MaxValue;int arg=0;
        var failures=new List<string>();var data=new byte[4*count];
        long rowSteps=0;
        for(int j=0;j<count;j++)
        {
            int num=0;for(int t=0;t<threads;t++)num+=values[t][j];
            for(int k=0;k<4;k++)data[4*j+k]=(byte)(num>>(8*k));
            long surplus=2000L*num-393L*requests[j].H-512000L;
            if(surplus<min){min=surplus;arg=requests[j].N;}
            if(surplus<=0)failures.Add(requests[j].N.ToString());
            rowSteps+=445L*requests[j].N/1000-(31L*requests[j].N+99)/100+1;
        }
        string sh=Convert.ToHexString(SHA256.HashData(data)).ToLowerInvariant();
        string inputSha=Convert.ToHexString(SHA256.HashData(inputBytes)).ToLowerInvariant();
        string report="{\n\"firstIndex\":"+start+",\"count\":"+count+",\"firstOrder\":"+requests[0].N+
            ",\"lastOrder\":"+requests[^1].N+",\"rowSteps\":"+rowSteps+",\"minSurplusThousandths\":"+min+
            ",\"argMin\":"+arg+",\"inputSHA256\":\""+inputSha+"\",\"halfCountsSHA256\":\""+sh+
            "\",\"failures\":["+string.Join(",",failures)+"],\"milliseconds\":"+timer.ElapsedMilliseconds+"}\n";
        string raw=Path.ChangeExtension(output,".counts");
        File.WriteAllBytes(raw+".tmp",data);File.Move(raw+".tmp",raw,true);
        File.WriteAllText(output+".tmp",report);File.Move(output+".tmp",output,true);
        return report;
    }
}
