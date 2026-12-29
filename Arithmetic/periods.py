"""Independent check of Theorem 4 for k < 29. Python 3.9+, no input files.

Use a directly checked period identity instead of iterating to a repeated
state. Check both orientations by binary search in the right-hand orbit.
Test the stronger endpoint D=k^2 for k>2 and the sharp D=3 for k=2.
"""
from bisect import bisect_left
from math import gcd

def factors(x):
    out = {}
    d = 2
    while d*d <= x:
        while x % d == 0:
            out[d] = out.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        out[x] = 1
    return out

def parameters(c):
    phi = c
    for p in factors(c):
        phi = phi//p*(p-1)
    n = 60*phi//gcd(60, phi)
    divisors = [1]
    prime_exponents = factors(n)
    for p, exp in prime_exponents.items():
        divisors = [d*p**j for d in divisors for j in range(exp+1)]
    modulus = 2
    for d in divisors:
        p = d+1
        if factors(p) == {p: 1}:
            modulus *= p**(1+prime_exponents.get(p, 0))
    return n, modulus

def powers(t, B, M, period):
    # Once B^(32+period) = B^32 mod M, multiplying by B proves the
    # same relation at every later exponent. No period guess is trusted.
    if pow(B, 32+period, M) != pow(B, 32, M):
        raise ArithmeticError(("period", t,B,M,period))
    residues = set()
    value = t
    for _ in range(31+period):
        value = value*B % M
        residues.add(value)
    return residues

def check(record=None):
    triples = states = 0
    counts = [0,0,0]
    for k in range(2,29):
        for s in range(2,k+1):
            c = k*k+s
            n,A = parameters(c)
            cache = {}
            for r in range(1,s):
                triples += 1
                b = k*k+r
                gap = s*c-r*b
                positive_bound = gap+2*(k*k-1) if k == 2 else gap+2*k*k
                for index,(M,period) in enumerate(((A,n),(16*A,16*n),(29*A,28*n))):
                    if M not in cache:
                        v = sorted(powers(s,c,M,period))
                        cache[M] = [v[-1]-M] + v + [v[0]+M]
                    v = cache[M]
                    u = powers(r,b,M,period)
                    states += len(u)+len(v)-2
                    neg = pos = M
                    for x in u:
                        i = bisect_left(v,x)
                        if v[i] == x:
                            neg = pos = 0
                            break
                        neg = min(neg, v[i]-x)
                        pos = min(pos, x-v[i-1])
                    if record is not None:
                        record(k, r, s, M, len(u), len(v)-2, neg, pos)
                    if (k,r,s) == (11,7,10):
                        print(f"(11,7,10) M={M//A}A={M}, |U|={len(u)}, |V|={len(v)-2}, "
                              f"g_-={neg}, g_+={pos}, required g_+ >= {positive_bound}")
                    if neg == gap and pos >= positive_bound:
                        counts[index] += 1
                        break
                else:
                    raise ArithmeticError(("spacing", k,r,s))
    if (triples, counts, states) != (3654,[3650,3,1],17100869):
        raise ArithmeticError(("totals", triples, counts, states))
    print("Explicit periods and both directed comparisons passed through D=3 for k=2 "
          "and D=k^2 for 3 <= k <= 28.")
    print("Triples", triples, "successes by pass", counts, "orbit sizes summed", states)

if __name__ == "__main__":
    check()
