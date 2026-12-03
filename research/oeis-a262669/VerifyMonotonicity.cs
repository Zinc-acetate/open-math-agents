using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Security.Cryptography;
using System.Text;
using System.Threading.Tasks;

public static class FareyCountVerifier
{
    private static int Gcd(int a, int b)
    {
        while (b != 0) { int r = a % b; a = b; b = r; }
        return a;
    }

    private static int FirstGreater(long[] values, long threshold)
    {
        int left = 0, right = values.Length;
        while (left < right)
        {
            int middle = left + (right - left) / 2;
            if (values[middle] <= threshold) left = middle + 1;
            else right = middle;
        }
        return left;
    }

    // For a fixed smaller denominator u, the partner intervals for successive
    // orders are disjoint and consecutive before clipping to the old box.
    private static void CountRow(int u, int limit, int[] phi, int[] leastPrime, long[] total,
                                 byte[] bad, int[] prefix, int[] halfStrip)
    {
        int first = Math.Max(100, Math.Max(u + 2, FirstGreater(total, (long)u * (u + 1))));
        int last = Math.Min(limit, 10 * u / 3 + 1);
        if (first > last) return;
        Array.Clear(bad, 0, u + 1);
        for (int f = u; f > 1; )
        {
            int p = leastPrime[f];
            for (int j = p; j <= u; j += p) bad[j] = 1;
            do { f /= p; } while (f % p == 0);
        }
        prefix[0] = 0;
        for (int j = 1; j <= u; j++) prefix[j] = prefix[j - 1] + 1 - bad[j];
        if (prefix[u] != phi[u]) throw new Exception("Coprimality prefix disagrees with the totient");
        for (int j = u + 1; j <= last; j++) prefix[j] = prefix[j - u] + phi[u];

        long start = total[first - 1] - 1;
        int quotient = (int)(start / u), rem = (int)(start % u);
        for (int q = first; q <= last; q++)
        {
            int before = quotient;
            rem += phi[q];
            if (rem >= 4 * u) { rem -= 4 * u; quotient += 4; }
            if (rem >= 2 * u) { rem -= 2 * u; quotient += 2; }
            if (rem >= u) { rem -= u; quotient++; }
            int top = Math.Min(quotient, q - 1);
            int bottom = Math.Max(before, u);
            if (bottom < top) halfStrip[q] += prefix[top] - prefix[bottom];
        }
    }

    // Enumerate the entire update directly for small q, including the strict
    // old diagonal and a possible primitive pair with equal denominators.
    private static int SmallDelta(int q, long[] total)
    {
        int strip = 0, gains = 0, losses = 0;
        for (int u = 1; u < q; u++)
        {
            if (Gcd(u,q) == 1)
            {
                if ((long)u*q < total[q]) gains++;
                if ((long)u*(q-u) < total[q-1]) losses++;
            }
            for (int v = 1; v < q; v++)
                if (u + v > q && Gcd(u,v) == 1 && total[q-1] <= (long)u*v && (long)u*v < total[q]) strip++;
        }
        return strip + 2*gains - losses;
    }

    public static void Run(int limit, int threads, string reference, string output)
    {
        if (limit < 100 || limit > 50000000 || threads < 1 || threads > 32)
            throw new ArgumentOutOfRangeException();
        var phi = Enumerable.Range(0, limit + 1).ToArray();
        var leastPrime = new int[limit+1];
        var mobius = Enumerable.Repeat(1,limit+1).ToArray();
        for (int p = 2; p <= limit; p++) if (leastPrime[p] == 0)
        {
            for (int j = p; j <= limit; j += p)
            {
                if (leastPrime[j] == 0) leastPrime[j] = p;
                phi[j] -= phi[j] / p;
                mobius[j] = -mobius[j];
            }
            long p2 = (long)p*p;
            for (long j = p2; j <= limit; j += p2) mobius[(int)j] = 0;
        }
        var total = new long[limit+1];
        var maxChild = new int[limit+1];
        var coprimeChildren = new int[limit+1];
        for (int q = 1; q <= limit; q++)
        {
            total[q] = total[q-1] + phi[q];
            maxChild[q] = (int)((total[q]-1)/q);
            // These exact tests justify ignoring u+v<=q, subtracting phi(q)
            // parents and ending CountRow at floor(10u/3)+1.
            if (q >= 100 && (4*total[q-1] <= (long)q*q ||
                             10*total[q-1] < 3L*(q-1)*(q-1)))
                throw new Exception("Box cutoff not valid at " + q);
        }
        for (int d = 1; d <= limit; d++) if (mobius[d] != 0)
            for (int q = d; q <= limit; q += d)
                coprimeChildren[q] += mobius[d] * (maxChild[q] / d);

        var sums = new int[threads][];
        var options = new ParallelOptions {MaxDegreeOfParallelism=threads};
        Parallel.For(0, threads, options, t =>
        {
            var partial = new int[limit+1];
            var prefix = new int[limit+1];
            var bad = new byte[limit+1];
            for (int u = t+1; (long)u*(u+1) < total[limit]; u += threads)
                CountRow(u,limit,phi,leastPrime,total,bad,prefix,partial);
            sums[t] = partial;
        });
        var expected = new Dictionary<int,long>();
        foreach (var line in File.ReadLines(reference))
        {
            string trimmed = line.Trim();
            if (trimmed.Length == 0 || trimmed[0] == '#') continue;
            string[] fields = trimmed.Split((char[])null,StringSplitOptions.RemoveEmptyEntries);
            expected[int.Parse(fields[0],CultureInfo.InvariantCulture)] = long.Parse(fields[1],CultureInfo.InvariantCulture);
        }
        long count = 0;
        var eq = new List<int> {0};
        var bytes = new byte[4*(limit-1)];
        int negative = 0, checkedReference = 0, minAt = 0, minDelta = 0;
        if (!expected.ContainsKey(0) || expected[0]!=0 || !expected.ContainsKey(1) || expected[1]!=0)
            throw new Exception("Reference offsets disagree");
        checkedReference = 2;
        for (int q = 2; q <= limit; q++)
        {
            int strip = 0;
            for (int t = 0; t < threads; t++) strip += sums[t][q];
            int delta = q < 100 ? SmallDelta(q,total) : 2*strip + 2*coprimeChildren[q] - phi[q];
            count += delta;
            if (delta == 0) eq.Add(q-1);
            if (delta < 0) negative++;
            if (q >= 100 && (minAt == 0 || (long)delta*phi[minAt] < (long)minDelta*phi[q]))
            { minAt = q; minDelta = delta; }
            for (int j=0; j<4; j++) bytes[4*(q-2)+j]=(byte)(delta>>(8*j));
            long wanted;
            if (expected.TryGetValue(q,out wanted))
            {
                if (count != wanted) throw new Exception("OEIS disagreement at " + q + ": " + count + " / " + wanted);
                checkedReference++;
            }
        }
        string sha = Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant();
        File.WriteAllBytes(Path.ChangeExtension(output,".int32le"),bytes);
        string report = "{\n  \"limit\": " + limit + ",\n  \"aAtLimit\": " + count +
            ",\n  \"negativeIncrements\": " + negative + ",\n  \"equalTransitionsFrom\": [" + string.Join(", ",eq) +
            "],\n  \"minRatioFrom100\": {\"q\":" + minAt + ",\"delta\":" + minDelta + ",\"phi\":" + phi[minAt] +
            "},\n  \"verifiedOEISRows\": " + checkedReference + ",\n  \"deltaInt32LE_SHA256\": \"" + sha + "\"\n}\n";
        File.WriteAllText(output,report,new UTF8Encoding(false));
        Console.WriteLine(report);
    }
}
