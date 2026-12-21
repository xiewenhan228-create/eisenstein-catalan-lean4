using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Numerics;
using System.Threading;
using System.Threading.Tasks;

struct EInt : IEquatable<EInt>
{
    public BigInteger a;
    public BigInteger b;
    public EInt(BigInteger aVal, BigInteger bVal) { a = aVal; b = bVal; }
    public bool Equals(EInt other) { return a == other.a && b == other.b; }
    public override bool Equals(object obj) { return obj is EInt && Equals((EInt)obj); }
    public override int GetHashCode()
    {
        unchecked { return (a.GetHashCode() * 397) ^ b.GetHashCode(); }
    }
}

class VerifyEisensteinCatalanCrossCheck
{
    static readonly EInt[] UNITS = new EInt[]
    {
        new EInt(1, 0), new EInt(-1, 0),
        new EInt(0, 1), new EInt(0, -1),
        new EInt(-1, -1), new EInt(1, 1)
    };

    static readonly int[] PRIMES_5_TO_61 = new int[]
    {
        5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61
    };

    static EInt EMul(EInt x, EInt y)
    {
        BigInteger bd = x.b * y.b;
        return new EInt(x.a * y.a - bd, x.a * y.b + x.b * y.a - bd);
    }

    static EInt EPow(EInt x, int n)
    {
        EInt res = new EInt(BigInteger.One, BigInteger.Zero);
        EInt baseVal = x;
        int e = n;
        while (e > 0)
        {
            if ((e & 1) != 0) res = EMul(res, baseVal);
            e >>= 1;
            if (e > 0) baseVal = EMul(baseVal, baseVal);
        }
        return res;
    }

    static BigInteger ENorm(EInt x)
    {
        return x.a * x.a - x.a * x.b + x.b * x.b;
    }

    static BigInteger Isqrt(BigInteger n)
    {
        if (n <= 0) return BigInteger.Zero;
        if (n < 4) return BigInteger.One;
        int bitLen = (int)Math.Ceiling(BigInteger.Log(n, 2.0)) + 2;
        BigInteger x = BigInteger.One << ((bitLen + 1) / 2);
        while (true)
        {
            BigInteger y = (x + n / x) >> 1;
            if (y >= x) return x;
            x = y;
        }
    }

    static bool ExactKthRoot(BigInteger n, int k, out BigInteger root)
    {
        root = BigInteger.Zero;
        if (n < 0) return false;
        if (n == 0 || n == 1) { root = n; return true; }
        int bits = (int)Math.Ceiling(BigInteger.Log(n, 2.0)) + 2;
        BigInteger hi = BigInteger.One << ((bits + k - 1) / k);
        BigInteger lo = BigInteger.One;
        while (lo <= hi)
        {
            BigInteger mid = (lo + hi) >> 1;
            BigInteger p = BigInteger.Pow(mid, k);
            int cmp = p.CompareTo(n);
            if (cmp == 0) { root = mid; return true; }
            if (cmp < 0) lo = mid + 1;
            else hi = mid - 1;
        }
        return false;
    }

    static bool IsExactPthPower(EInt w, int p)
    {
        BigInteger nw = ENorm(w);
        if (nw == 0) return true;
        BigInteger r;
        if (!ExactKthRoot(nw, p, out r)) return false;
        long rLong = (long)r;
        long bMax = (long)Isqrt((4 * r) / 3);
        for (long b = -bMax; b <= bMax; b++)
        {
            long rem = 4 * rLong - 3 * b * b;
            if (rem < 0) continue;
            long s = (long)Math.Sqrt(rem);
            while ((s + 1) * (s + 1) <= rem) s++;
            while (s * s > rem) s--;
            if (s * s == rem)
            {
                long[] sOpts = s == 0 ? new long[] { 0 } : new long[] { s, -s };
                foreach (long ss in sOpts)
                {
                    if (((ss + b) & 1) == 0)
                    {
                        long a = (ss + b) / 2;
                        if (EPow(new EInt(a, b), p).Equals(w)) return true;
                    }
                }
            }
        }
        return false;
    }

    static bool IsExact4thPowerBig(BigInteger bA, BigInteger bB, bool allowBothSigns, out bool isUnit)
    {
        isUnit = false;
        BigInteger nw = bA * bA - bA * bB + bB * bB;
        if (nw == 0) return true;
        BigInteger r2 = Isqrt(nw);
        if (r2 * r2 != nw) return false;
        BigInteger r = Isqrt(r2);
        if (r * r != r2) return false;

        int[] signs = allowBothSigns ? new int[] { 1, -1 } : new int[] { 1 };
        foreach (int sigma in signs)
        {
            BigInteger As = sigma * bA;
            BigInteger Bs = sigma * bB;
            BigInteger t3 = 2 * r2 - 2 * As + Bs;
            if (t3 < 0 || (t3 % 3) != 0) continue;
            BigInteger vAbs = Isqrt(t3 / 3);
            if (3 * vAbs * vAbs != t3) continue;
            BigInteger s2 = 2 * r2 + 2 * As - Bs;
            BigInteger sAbs = Isqrt(s2);
            if (sAbs * sAbs != s2) continue;

            BigInteger[] vOpts = vAbs == 0 ? new BigInteger[] { 0 } : new BigInteger[] { vAbs, -vAbs };
            BigInteger[] sOpts = sAbs == 0 ? new BigInteger[] { 0 } : new BigInteger[] { sAbs, -sAbs };
            foreach (BigInteger vv in vOpts)
            {
                foreach (BigInteger ss in sOpts)
                {
                    if (((ss + vv) & 1) == 0)
                    {
                        BigInteger uu = (ss + vv) / 2;
                        EInt gCand = new EInt(uu, vv);
                        if (EMul(gCand, gCand).Equals(new EInt(As, Bs)))
                        {
                            BigInteger t3a = 2 * r - 2 * uu + vv;
                            if (t3a < 0 || (t3a % 3) != 0) continue;
                            BigInteger va = Isqrt(t3a / 3);
                            if (3 * va * va != t3a) continue;
                            BigInteger sa2 = 2 * r + 2 * uu - vv;
                            BigInteger sa = Isqrt(sa2);
                            if (sa * sa != sa2) continue;
                            BigInteger[] vaO = va == 0 ? new BigInteger[] { 0 } : new BigInteger[] { va, -va };
                            BigInteger[] saO = sa == 0 ? new BigInteger[] { 0 } : new BigInteger[] { sa, -sa };
                            foreach (BigInteger vva in vaO)
                            {
                                foreach (BigInteger ssa in saO)
                                {
                                    if (((ssa + vva) & 1) == 0)
                                    {
                                        BigInteger uua = (ssa + vva) / 2;
                                        if (EPow(new EInt(uua, vva), 4).Equals(new EInt(As, Bs)))
                                        {
                                            isUnit = (r == 1);
                                            return true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        return false;
    }

    static bool[,] BuildMask(int mod, bool bothSigns)
    {
        bool[,] mask = new bool[mod, mod];
        for (int u = 0; u < mod; u++)
        {
            for (int v = 0; v < mod; v++)
            {
                EInt p4 = EPow(new EInt(u, v), 4);
                int r0 = (int)(((p4.a % mod) + mod) % mod);
                int r1 = (int)(((p4.b % mod) + mod) % mod);
                mask[r0, r1] = true;
                if (bothSigns)
                {
                    mask[(mod - r0) % mod, (mod - r1) % mod] = true;
                }
            }
        }
        return mask;
    }

    static int Mod(long x, int m)
    {
        int r = (int)(x % m);
        return r < 0 ? r + m : r;
    }

    static int ModBig(BigInteger x, int m)
    {
        int r = (int)(x % m);
        return r < 0 ? r + m : r;
    }

    static long FloorDiv2(long x)
    {
        return x >= 0 ? x / 2 : (x - 1) / 2;
    }

    static long CeilDiv2(long x)
    {
        return x >= 0 ? (x + 1) / 2 : x / 2;
    }

    // Cross-Check A: [Check 3] Subcase (2, p)
    static void CrossCheckExp2SubcaseA()
    {
        Stopwatch sw = Stopwatch.StartNew();
        int[][] cases = new int[][]
        {
            new int[] { 5, 1, 91506 },
            new int[] { 5, 2, 24 },
            new int[] { 7, 1, 24 }
        };
        long totalTested = 0;
        int hits = 0;

        foreach (int[] c in cases)
        {
            int p = c[0], k = c[1], maxNtau = c[2];
            long shiftPow = 1L << (k * p - 2);
            int bMax = (int)Math.Sqrt((4.0 * maxNtau) / 3.0) + 1;
            List<int> bList = new List<int>();
            for (int b = -bMax; b <= bMax; b++)
                if (3L * b * b <= 4L * maxNtau) bList.Add(b);

            Parallel.ForEach(bList, delegate(int b)
            {
                long rem = 4L * maxNtau - 3L * b * b;
                long sLim = (long)Math.Sqrt(rem);
                while ((sLim + 1) * (sLim + 1) <= rem) sLim++;
                while (sLim * sLim > rem) sLim--;
                long aMin = CeilDiv2(b - sLim);
                long aMax = FloorDiv2(b + sLim);
                long localTested = 0;
                for (long a = aMin; a <= aMax; a++)
                {
                    if (a == 0 && b == 0) continue;
                    long nt = a * a - a * b + (long)b * b;
                    if (nt <= 0 || nt > maxNtau) continue;
                    foreach (int sgn in new int[] { 1, -1 })
                    {
                        localTested++;
                        EInt g1 = new EInt(sgn + shiftPow * a, shiftPow * b);
                        EInt g1p = EPow(g1, p);
                        BigInteger d0 = g1p.a - sgn;
                        BigInteger d1 = g1p.b;
                        EInt quot = new EInt(d0 / shiftPow, d1 / shiftPow);
                        if ((quot.a & 1) == 0 && (quot.b & 1) == 0) continue;
                        if (IsExactPthPower(quot, p))
                            Interlocked.Increment(ref hits);
                    }
                }
                Interlocked.Add(ref totalTested, localTested);
            });
        }
        sw.Stop();
        Console.WriteLine("[C# Check 3] (2, p) Subcase A: tested={0:N0}, hits={1}, time={2:F3}s",
            totalTested, hits, sw.Elapsed.TotalSeconds);
        if (totalTested != 664320 || hits != 0) Environment.Exit(1);
    }

    // Cross-Check B: [Check 4a] & [Check 4b] Case (4, 4)
    static void CrossCheckCase44()
    {
        Stopwatch sw = Stopwatch.StartNew();
        long tested4a = 0;
        int hits4a = 0;
        for (int a = -12; a <= 12; a++)
        {
            for (int b = -12; b <= 12; b++)
            {
                int ng = a * a - a * b + b * b;
                if (ng >= 1 && ng <= 83)
                {
                    EInt g4 = EPow(new EInt(a, b), 4);
                    foreach (EInt u in UNITS)
                    {
                        EInt ug4 = EMul(u, g4);
                        for (int a1 = 0; a1 <= 12; a1++)
                        {
                            BigInteger scale = BigInteger.One << a1;
                            EInt alpha = new EInt(1 + scale * ug4.a, scale * ug4.b);
                            BigInteger na = ENorm(alpha);
                            if (na <= 1 || na >= 47841288) continue;
                            tested4a++;
                            EInt a4 = EPow(alpha, 4);
                            bool isU;
                            if (IsExact4thPowerBig(1 - a4.a, -a4.b, false, out isU))
                                hits4a++;
                        }
                    }
                }
            }
        }

        const long MAX_N = 47841287L;
        bool[,] mask9 = BuildMask(9, false);
        bool[,] mask5 = BuildMask(5, false);
        bool[,] mask13 = BuildMask(13, false);
        bool[,] mask17 = BuildMask(17, false);
        bool[,] mask37 = BuildMask(37, false);

        int bLim = (int)Math.Sqrt((4.0 * MAX_N) / 3.0) + 4;
        List<int> bList = new List<int>();
        for (int b = -bLim; b <= bLim; b++)
        {
            if (((b % 4) + 4) % 4 == 1 && 3L * b * b <= 4L * MAX_N)
                bList.Add(b);
        }

        long total4b = 0;
        long survivors4b = 0;
        int unitHits = 0;
        int nonUnitHits = 0;

        Parallel.ForEach(bList, delegate(int b)
        {
            long rem = 4L * MAX_N - 3L * b * b;
            long sLim = (long)Math.Sqrt(rem);
            while ((sLim + 1) * (sLim + 1) <= rem) sLim++;
            while (sLim * sLim > rem) sLim--;

            long lo = CeilDiv2(b - sLim);
            long hi = FloorDiv2(b + sLim);
            long rem4 = ((lo % 4) + 4) % 4;
            long lo4 = rem4 == 0 ? lo : lo + (4 - rem4);

            long localTested = 0;
            long localSurv = 0;
            for (long a = lo4; a <= hi; a += 4)
            {
                if ((a + b) % 3 == 0) continue;
                localTested++;
                checked
                {
                    long a2 = a * a;
                    long b2 = (long)b * b;
                    long ab = a * b;
                    long c = a2 - b2;
                    long d = 2 * ab - b2;
                    long d2 = d * d;
                    long A4 = c * c - d2;
                    long B4 = 2 * c * d - d2;
                    long T0 = -1 - A4;
                    long T1 = -B4;

                    if (!mask9[Mod(T0, 9), Mod(T1, 9)]) continue;
                    if (!mask5[Mod(T0, 5), Mod(T1, 5)]) continue;
                    if (!mask13[Mod(T0, 13), Mod(T1, 13)]) continue;
                    if (!mask17[Mod(T0, 17), Mod(T1, 17)]) continue;
                    if (!mask37[Mod(T0, 37), Mod(T1, 37)]) continue;

                    localSurv++;
                    bool isUnit;
                    if (IsExact4thPowerBig(T0, T1, false, out isUnit))
                    {
                        if (isUnit && (a * a - a * b + (long)b * b == 1))
                            Interlocked.Increment(ref unitHits);
                        else
                            Interlocked.Increment(ref nonUnitHits);
                    }
                }
            }
            Interlocked.Add(ref total4b, localTested);
            Interlocked.Add(ref survivors4b, localSurv);
        });

        sw.Stop();
        Console.WriteLine("[C# Check 4] (4, 4): 4a_tested={0:N0} (hits={1}), 4b_tested={2:N0} (survivors={3}, unitHits={4}, nonUnitHits={5}), time={6:F3}s",
            tested4a, hits4a, total4b, survivors4b, unitHits, nonUnitHits, sw.Elapsed.TotalSeconds);
        if (tested4a != 6024 || hits4a != 0 || total4b != 7231171 || survivors4b != 22395 || unitHits != 1 || nonUnitHits != 0)
            Environment.Exit(1);
    }

    // Cross-Check C: [Check 5] All Higher Minimal Exponents (m_0 >= 4, n_0 in primes 5..61)
    static void CrossCheckHigherExponents()
    {
        Stopwatch sw = Stopwatch.StartNew();
        BigInteger limit102 = BigInteger.One << 102;
        HashSet<EInt> signedPowers = new HashSet<EInt>();
        List<EInt> positiveHalfPowers = new List<EInt>(2600000);

        foreach (int p in PRIMES_5_TO_61)
        {
            long approx = (long)Math.Pow(2.0, 102.0 / p) + 2;
            while (BigInteger.Pow(approx, p) >= limit102) approx--;
            long maxNb = approx;
            if (maxNb < 3) continue;

            long bMax = (long)Math.Sqrt((4.0 * maxNb) / 3.0) + 1;
            for (long b = 0; b <= bMax; b++)
            {
                long rem = 4 * maxNb - 3 * b * b;
                if (rem < 0) continue;
                long sLim = (long)Math.Sqrt(rem);
                while ((sLim + 1) * (sLim + 1) <= rem) sLim++;
                while (sLim * sLim > rem) sLim--;
                long lo = CeilDiv2(b - sLim);
                long hi = FloorDiv2(b + sLim);
                if (b == 0 && lo < 2) lo = 2;
                for (long a = lo; a <= hi; a++)
                {
                    long nb = a * a - a * b + b * b;
                    if (nb >= 3 && nb <= maxNb)
                    {
                        EInt val = EPow(new EInt(a, b), p);
                        positiveHalfPowers.Add(val);
                        signedPowers.Add(val);
                        signedPowers.Add(new EInt(-val.a, -val.b));
                    }
                }
            }
        }

        // 5.1 Check (p, q)
        int hitsPQ = 0;
        foreach (EInt val in signedPowers)
        {
            EInt rem = new EInt(1 - val.a, -val.b);
            if (signedPowers.Contains(rem)) hitsPQ++;
        }

        // 5.2 Check (4, p)
        bool[,] mask16 = BuildMask(16, true);
        bool[,] mask9 = BuildMask(9, true);
        bool[,] mask5 = BuildMask(5, true);
        bool[,] mask13 = BuildMask(13, true);
        bool[,] mask17 = BuildMask(17, true);

        long surv4p = 0;
        int hits4p = 0;
        Parallel.For(0, positiveHalfPowers.Count, delegate(int idx)
        {
            EInt val = positiveHalfPowers[idx];
            for (int dSign = -1; dSign <= 1; dSign += 2)
            {
                BigInteger T0 = 1 - dSign * val.a;
                BigInteger T1 = -dSign * val.b;
                if (!mask16[ModBig(T0, 16), ModBig(T1, 16)]) continue;
                if (!mask9[ModBig(T0, 9), ModBig(T1, 9)]) continue;
                if (!mask5[ModBig(T0, 5), ModBig(T1, 5)]) continue;
                if (!mask13[ModBig(T0, 13), ModBig(T1, 13)]) continue;
                if (!mask17[ModBig(T0, 17), ModBig(T1, 17)]) continue;

                Interlocked.Increment(ref surv4p);
                bool isUnit;
                if (IsExact4thPowerBig(T0, T1, true, out isUnit))
                {
                    if (!isUnit) Interlocked.Increment(ref hits4p);
                }
            }
        });

        sw.Stop();
        long totalSigned = 2L * positiveHalfPowers.Count;
        Console.WriteLine("[C# Check 5] Higher Exponents (5..61): signedPowers={0:N0}, hitsPQ={1}, surv4p={2}, hits4p={3}, time={4:F3}s",
            totalSigned, hitsPQ, surv4p, hits4p, sw.Elapsed.TotalSeconds);
        if (totalSigned != 5111244 || hitsPQ != 0 || surv4p != 12810 || hits4p != 0)
            Environment.Exit(1);
    }

    static void Main()
    {
        Console.WriteLine("==============================================================================");
        Console.WriteLine(" Independent .NET C# BigInteger Full Cross-Verification Suite");
        Console.WriteLine("==============================================================================");
        Stopwatch totalSw = Stopwatch.StartNew();
        CrossCheckExp2SubcaseA();
        CrossCheckCase44();
        CrossCheckHigherExponents();
        totalSw.Stop();
        Console.WriteLine("==============================================================================");
        Console.WriteLine(" ALL C# INDEPENDENT CROSS-CHECKS MATCHED PYTHON 100% IN {0:F3}s.", totalSw.Elapsed.TotalSeconds);
        Console.WriteLine("==============================================================================");
    }
}
