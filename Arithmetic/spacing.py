"""Theorem 4 for 2 <= k <= 28. Python 3.9+, no input files.

For Z = r b^L - s c^m we must exclude -delta < Z < delta + 2D.
The first powers attain -delta. A zero circular gap is a failed check.
"""

from math import gcd, isqrt, lcm


def modulus(c):
    """The paper's A = 2 * product p^(1+v_p(n)) over primes p with p-1 | n."""
    phi = sum(gcd(i, c) == 1 for i in range(c))
    n = lcm(60, phi)
    A = 2
    for d in range(1, n+1):
        if n % d:
            continue
        p = d+1
        if any(p % f == 0 for f in range(2, isqrt(p)+1)):
            continue
        A *= p
        rest = n
        while rest % p == 0:
            A *= p
            rest //= p
    return A


def orbit(t, B, M):
    """All residues of t B^j for j >= 1, including the initial transient."""
    u = t*B % M
    seen = set()
    while u not in seen:
        seen.add(u)
        u = B*u % M
    return sorted(seen)


def gaps(U, V, M):
    """Return g_+, g_- for sorted nonempty orbits U and V modulo M.

    For each u, bracket it by its two neighbors in V. The predecessor
    gives the shortest step V -> u, the successor the shortest u -> V.
    The index only advances. Extend each end to cover the wraparound.
    """
    right = [V[-1]-M, *V, V[0]+M]
    i = 1
    pos = neg = M
    for u in U:
        while right[i] < u:
            i += 1
        if right[i] == u:
            return 0, 0
        from_v = u - right[i-1]
        to_v = right[i] - u
        if from_v < pos:
            pos = from_v
        if to_v < neg:
            neg = to_v
    return pos, neg


def passes(delta, target, pos, neg):
    return neg == delta and pos >= target


def check(record=None):
    """Call record(k,r,s,M,|U|,|V|,g_-,g_+) on each trial if supplied."""
    counts = [0, 0, 0]
    totals = [0, 0, 0]
    longest = 0
    tight = []
    for k in range(2, 29):
        shift = 3 if k == 2 else k*k
        for s in range(2, k+1):
            c = k*k+s
            A = modulus(c)
            # Sort the right orbit just once per modulus, for all r < s.
            right = {}
            for r in range(1, s):
                b = k*k+r
                delta = s*c-r*b
                target = delta+2*shift
                for i, M in enumerate((A, 16*A, 29*A)):
                    if M not in right:
                        right[M] = orbit(s, c, M)
                    V = right[M]
                    U = orbit(r, b, M)
                    pos, neg = gaps(U, V, M)
                    if record is not None:
                        record(k, r, s, M, len(U), len(V), neg, pos)
                    counts[i] += 1
                    totals[i] += len(U)+len(V)
                    longest = max(longest, len(U), len(V))
                    if (k,r,s) == (11,7,10):
                        print(f"(11,7,10) M={M//A}A={M}, |U|={len(U)}, |V|={len(V)}, "
                              f"g_-={neg}, g_+={pos}, required g_+ >= {target}")
                    if passes(delta, target, pos, neg):
                        if i:
                            print("Resolved at multiplier", M//A, (k,r,s), "g_-, g_+:", neg, pos)
                        if pos == target:
                            tight.append((k,r,s,neg,pos))
                        break
                else:
                    raise ArithmeticError(("unresolved pair", k,r,s))

    if (counts != [3654, 4, 1] or totals != [17042111, 52518, 6240]
            or longest != 29280 or tight != [(2,1,2,7,13)]):
        raise ArithmeticError("Reported summary does not match the calculation")
    print("Directed bounds passed through D=3 for k=2 and D=k^2 for 3 <= k <= 28.")
    print("Pairs tested at A, 16A, 29A:", counts)
    print("Orbit sizes with multiplicity:", totals, "total", sum(totals))
    print("Longest orbit:", longest, "tight positive bound (k,r,s,g_-,g_+):", tight)


if __name__ == "__main__":
    check()
