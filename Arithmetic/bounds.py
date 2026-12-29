"""Run python3 -B bounds.py from any clean copy. Python 3.9+, standard library.

All comparisons use integers and fractions. The §2 checks are samples.
For §§5.1–5.3 we verify the numerical inequalities and algebra, using
the analytic arguments in the paper (including the one-variable maxima).
No other files, floating-point logarithms or network access are needed.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def windows():
    count = 0
    for k in range(1, 21):
        for r in range(1, 2*k+2):
            b = k*k + r
            entries = set(range(1, 3*k+4))
            entries.update(b**i+j for i in (1, 2, 3) for j in (-1, 0, 1))
            for a in sorted(entries):
                power = b
                while power <= a:
                    power *= b
                left, right = F(a, k*a+1), F(a+1, k*(a+1)+1)
                start = k*power + a
                meet = max(left, F(start, b*power)) < min(right, F(start+1, b*power))
                N = a*(k*(a+1)+1)
                lo, hi = power*(a*r-k), power*((a+1)*r-k)
                require(meet == (lo <= N < hi), ("window", k,r,a))
                E = r*power-k*a
                require(r*(hi-N) == E*((a+1)*r-k)-a*b, ("lower error", k,r,a))
                require(r*(N-lo) == a*(b+k*r)-E*(a*r-k), ("upper error", k,r,a))
                count += 1
    print(f"§2   Interval and error identities passed in {count:,} sample cases.")


# Inputs from §4.2. All logarithms in §§4–5 are to base two.
B0, X0, m0 = F("9.5"), F("4.86"), 96
q, log_t = F("0.96"), F("0.05")


def box():
    require(F(28, 841) < F(25, 729) and 754**95 < 27*729**95, "§3.1 short powers")
    require(730**2 > 2**19 and B0 == F(19, 2), "§4.2 B")
    require(729**50 > 2**243 * 25**50 and X0 == F(243, 50), "§4.2 X")
    require(754**20 < 2*729**20 and log_t == F(1, 20), "§4.2 log t")
    require(2*q/3 == F(16, 25) < F(2, 3), "§4.2 degree cap")
    print("§4.2 B >= 9.5, X >= 4.86, log t < 0.05 and degree cap verified.")


def outer():
    # The prefactor induction has slack one. The identity is quadratic.
    for j in (0, 1, 2):
        require(9*(j+1)**2 - (3*j+2)*(3*j+4) == 1, "§5.1 prefactor")
    require(F(25, 16)-1 == F(9, 16) and 2*F(25, 16)-1 == F(34, 16), "§5.1 weights")
    # Maximize z^a(1-z)^b at a/(a+b). In the third bracket z=uv/t.
    u, v, z = (F(a, a+16) for a in (5, 30, 4))
    require((u, v, z) == (F(5, 21), F(15, 23), F(1, 5)), "§5.1 maximizers")
    ratio = 27**16 * u**5*(1-u)**16 * v**30*(1-v)**16 * z**4*(1-z)**16
    require(ratio == F(24**48 * 15**30, 5**15 * 21**21 * 23**46) < F(9, 2),
            "§5.1 rational comparison")
    require(9**5 < 2**16 and F(16, 5*25) == F("0.128"), "§5.1 exponential bound")
    print("§5.1 W^16 < 2 × (9/2) = 9. Outer exponent 0.128 verified.")


def positivity():
    # ε ≤ 1/4 leaves 3/4 of P for the outer terms. ε includes the factor 2.
    require(F(2, 730**(m0-1)) < F(1, 4), "§5.2 epsilon")
    require((1 + F(5, 4))*2 / F(3, 4) == 6, "§5.2 substitution coefficient")
    require((6*m0)**5 < 2**48, "§5.2 log(6m)/m < 0.1 at m=96")
    a = log_t + F("0.128")
    b = a + F(48, 5*m0)
    require(a == F("0.178") and b == F("0.278"), "§5.2 log coefficients")
    # The bound b*m+B*(1-(1-q)*m) decreases in both variables.
    require(1-q == F("0.04") and b-(1-q)*B0 < 0 and 1-(1-q)*m0 < 0, "§5.2 slopes")
    upper = b*m0 + B0*(1-(1-q)*m0)
    require(upper == -F("0.292"), "§5.2 margin")
    print(f"§5.2 Substitution log ratio < {upper} = -0.292 at the worst endpoint.")


def scale():
    require(7**100 < 2**281 and 5**25 > 2**58, "§5.3 logs of 7 and 5")
    # Before substitution the two expressions are affine in each variable
    # h, X, m, N separately (B=hX). Two values per variable certify equality.
    # After N=qhm-3 both sides have degree at most two in h and at
    # most one in X,m. The 3 by 2 by 2 grid certifies the identity.
    for h, X, m in product((F(1), F(3, 2), F(2)), (X0, F(6)), (m0, m0+1)):
        B = h*X
        N0 = q*h*m - 3
        left = (3-h)*B + F("4.25")*h

        for N in (F(0), F(1), N0):
            ell = (N-2)/3
            E, w = 2*m+ell, m-ell-1
            raw = 3*(B + F(281,100)*E - F(58,25)*N + B*ell - N*X + 2*log_t*w)
            mid = B - F("5.72") + F("17.16")*m - N*(3*X-B+F("4.25"))
            require(raw == mid, "§5.3 expansion in N")
            # Replacing N by its lower bound N0 increases the expression.
            if N == N0:
                require(mid == F("7.03")+(9-2*h)*X + m*(F("17.16")-q*left), "§5.3 N0")
                separated = (F("31.33") - F("0.3312")*m
                             - ((2+q*m)*h-9)*(X-X0)
                             - (F("0.39")*q*m-F("9.72"))*(2-h)
                             - q*m*(2-h)*(B-B0))
                require(mid == separated, "§5.3 decomposition into three products")
    # Together with X>=X0, h in [1,2], B>=B0 and m>=96, the
    # following inequalities prove all three products nonnegative.
    require((2+q*m0)-9 > 0, "§5.3 coefficient of X-X0 at h=1 and m=96")
    require(2*X0 == F("9.72") and F("5.25")-X0 == F("0.39"), "§5.3 h coefficients")
    require(-2*X0 + (F("5.25")-X0)*q*m0 > 0, "§5.3 coefficient of 2-h at m=96")
    constant = F("7.03") + (9-2*2)*X0
    slope = F("17.16") - q*(2*X0 + 19 - F("5.25")*2)
    require((constant, slope) == (F("31.33"), -F("0.3312")), "§5.3 final line")
    upper = constant + slope*m0
    require(upper == -F("0.4652"), "§5.3 margin")
    print(f"§5.3 3 log(2HTP) < 31.33 - 0.3312 m <= {upper} = -0.4652.")


if __name__ == "__main__":
    windows()
    box()
    outer()
    positivity()
    scale()
    require(901%29 == 2 and gcd(901, 929) == 1 and 929 < 31**2, "§6 example")
    print("PASS. All fixed comparisons and polynomial identities verified exactly.")
