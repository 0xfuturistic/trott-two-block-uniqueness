"""Independent exact arithmetic tests for the three-block argument.

Run with Python 3.9+ using python3 analytic_tests.py. No dependencies or network.
This script reads no Lean code, precomputed tables, or other project scripts.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial as fac, isqrt, prod


def check(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def divided_difference(nodes):
    weight = fac(len(nodes)-1)
    return {i: F(weight, prod(i-j for j in nodes if j != i)) for i in nodes}


def recurrence_tests():
    tested = 0
    for E in range(1, 10):
        for size in range(1, E+1):
            for D in combinations(range(E+1), size):
                # Coefficient by coefficient, including holes at either endpoint.
                N, h = E-size, max(D)
                P = divided_difference([i for i in range(E+1) if i not in D])
                R = divided_difference([i for i in range(E) if i not in D[:-1]])
                S = divided_difference([i for i in range(E+1) if i not in D[:-1]])
                for i in range(E+1):
                    check(P.get(i,0)==R.get(i,0)+F(E-h,N+1)*S.get(i,0), E,D,i)
                tested += 1
    print("Omission recurrence verified coefficientwise on", tested, "sets with E up to 9.")


@lru_cache(None)
def grouped(m, ell):
    # Derive the coefficients by the original divided difference.
    N, E, w = 3*ell+2, 2*m+ell, m-ell-1
    H = comb(E,N)*comb(2*w,w)
    nodes = [a*m+j for a in range(3) for j in range(ell+1)]
    poly = divided_difference(nodes)
    ha = {}
    for i, v in poly.items():
        check((H*v).denominator == 1, m,ell,i)
        ha[i] = int(H*v)
    # Derive the constant block a second way by expanding the beta integrals.
    def moment(p):
        return F(fac(p-1)*fac(ell),fac(p+ell))
    for j in range(ell+1):
        a = (F(fac(N),fac(ell)**3)*(-1)**(ell-j)*comb(ell,j)
             *moment(m-j)*moment(2*m-j))
        check(a==poly[j], "beta", m,ell,j)
        check(poly[E-j]==(-1)**N*a, "reflection", m,ell,j)
    return ha, H, N, E, w


@lru_cache(None)
def degree(m,b,d):
    # For q=479/500, determine floor((q Bm/X-2)/3) using only integers.
    def enough(ell):
        v = 500*(3*ell+2)
        return v<=479*m or b**(v-479*m)<=d**v
    lo, hi = 0,m
    while lo+1<hi:
        mid=(lo+hi)//2
        if enough(mid):
            lo=mid
        else:
            hi=mid
    check(enough(lo) and not enough(lo+1), "rounding")
    return lo


def exact_case(m,b,d,s=None):
    c = b+d
    if s is None:
        s = isqrt(b)
    check(m>=96 and b>=730 and d>0 and d*d<=b and s>0 and s*s<=b and 729*d<=25*b, "domain",m,b,d)
    ell=degree(m,b,d)
    ha,H,N,E,w=grouped(m,ell)
    check(w>=21 and 100*ell<=64*(m-1),"degree")
    check(8*H*5**N<=7**E,"scale")
    # P0 = H b^E P(c/b). No numerical evaluation of alternating sums.
    P0=sum(a*c**i*b**(E-i) for i,a in ha.items())
    check(H*d**N*b**(2*w)<=P0<=H*d**N*c**(2*w),"omission bound")
    T=b**ell*s*s
    check(0<2*T*P0<b**E,"integer scale")
    # Each block is scaled by H b^ell.
    A,G,C = [sum(ha[i*m+j]*c**j*b**(ell-j) for j in range(ell+1))
             for i in range(3)]
    Pu = F(P0,b**(2*m))
    U = F(c**m,b**m)
    check(Pu==A+U*G+U**2*C,"block decomposition")
    eps=F(1,b**(m-1))
    # Bound the substitution error uniformly on |U-V| <= eps.
    check(eps*(Pu/U+abs(A)/U+2*U*abs(C))<Pu,"perturbation")
    p=(2*s*c**m+b**m)//(2*b**m)
    V=F(p,s)
    Qu=A+V*G+V**2*C
    check((Qu*s*s).denominator==1,"clearing")
    check(U*(Qu-Pu)==(V-U)*(Pu-A+U*V*C),"elimination")
    check(abs(p*b**m-s*c**m)>s*b,"nearest numerator")
    return ell


def product_test():
    for m in range(1,14):
        for ell in range(m):
            grouped(m,ell)
    print("All 91 supports at m=1 through 13 pass the beta, reflection and integrality tests.")
    # Test denominators both above and below the increment, including s=1.
    count = 0
    for m,b in [(96,730),(96,731),(96,1024),(97,730),(100,1024),
                (101,1024),(128,16385),(192,72900)]:
        cap=min(isqrt(b),25*b//729)
        cases=sorted(set([1,2,max(1,cap-1),cap]))
        if b==16385:
            cases.append(126)
        for d in cases:
            for s in sorted({1, max(d-1,1), isqrt(b)}):
                exact_case(m,b,d,s)
                count+=1
    print("Exact evaluation at", count, "admissible boundary and interior points passed.")
    check(729*26>25*730 and 729*25<=25*730,"extreme offsets")
    print("The excluded extreme (k,r,s)=(27,1,27) fails the ratio condition as expected.")


def compare_constants():
    check(754**95<27*729**95 and 754**20<2*729**20,"short case")
    check(730**2>2**19 and 729**50>25**50*2**243,"input logs")
    check(7**125<2**351 and 5**25>2**58,"factorial majorant")
    check(1728**200<2**(23*96) and 97**200<2**23*96**200,"log 18m")
    # Reconstruct the integrand maximum without relying on the displayed comparison.
    a=F(16,25)
    u,v=1-5*a/4,2-5*a/4
    def maximum1000(r):
        first,second=1000*r,1000*a
        check(first.denominator==second.denominator==1,"rational exponent")
        return (r/(r+a))**int(first)*(a/(r+a))**int(second)
    val=F(108**640*2**8,5**800)*maximum1000(u)*maximum1000(v)
    check(val<2**95,"density")
    check(F('0.292')*96+F('9.5')*(1-F('0.042')*96)==-F('0.772'),"error")
    print("Fixed integer comparisons and normalized error bounds passed.")


def endpoints():
    # A separate convexity check, independent of the draft's quadratic certificate.
    # G(B,X,m) dominates the log of 2HTP. It is convex in B at fixed X.
    # For B=B0 it is convex in X, and on B=hX for h=1,2 it is linear in X.
    for q,delta,B0,X0,limits in [(F('.958'),0,F('9.5'),F('4.86'),['-1.88','-1.49','-141'])]:
        # Table entries are rounded upward. Use 0.347 for the constant.
        def G(B,X,m):
            return F('.347')-2*B/3+3*X+m*(F('5.716')-(q-delta)*B+q*B*(B-F('4.252'))/(3*X))
        for h in (1,2):
            slope = -(q-delta)*h+q*h*h/3
            check(slope<0 and 3-F(2,3)*h+96*slope<0,"ray",q,h)
        for (B,X),cap in dict(zip([(B0,X0),(2*X0,X0),(B0,B0)],limits)).items():
            check(G(B,X,97)<G(B,X,96)<F(cap),"vertex",q,B,X)
            print("Vertex B={}, X={}, q={} passes with G(96)={}.".format(
                B,X,q,G(B,X,96)))


if __name__=="__main__":
    recurrence_tests()
    product_test()
    compare_constants()
    endpoints()
    print("PASS. The script tests selected steps with exact arithmetic.")
