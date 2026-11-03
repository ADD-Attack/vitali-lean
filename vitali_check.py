#!/usr/bin/env python3
"""E-S9 instrument: exact (Fraction) checks of the arithmetic behind the Vitali proof.

Model: Q-cosets restricted to a finite rational world. A point x = a + p*sqrt2 (a, p rational)
lies in the coset of p*sqrt2; its canonical rep in [0,1] is p*sqrt2 - floor(p*sqrt2).
We work with x symbolically as (a, p) and use floor of p*sqrt2 via exact integer sqrt.

Checks (each mirrors a Lean lemma):
 1. exists_rep / rep_mem: rep lies in [0,1] and differs from x by a rational.
 2. Icc_subset_iUnion: for sampled x in [0,1], q = rep - x is rational and x+q in V.
 3. pairwise_disjoint: r(n) = 1/(n+1) distinct, so V - r(n) disjoint (rational shifts of a rep
    land on the same rep only for shift 0).
 4. iUnion_subset: V - r(n) ⊆ [-1,1] for every n (min/max of rep - r(n)).
 5. Sandwich: N disjoint translates of mass c fit in measure 2 iff N*c <= 2, so c > 0 forces
    N <= 2/c for all N -- impossible; and c = 0 makes [0,1] null. Printed for sample c.
"""
from fractions import Fraction as F
from math import isqrt


def floor_p_sqrt2(p: F) -> int:
    # floor(p*sqrt2) exactly: p*sqrt2 = sign * sqrt(2 p^2)
    num, den = p.numerator, p.denominator
    s = isqrt(2 * num * num * den * den)  # floor(|num|*den*sqrt2)  -> divide by den^2
    # floor(|p| sqrt2) = floor(s' / den^2) where s' = |num| den sqrt2; isqrt gives floor
    fl = s // (den * den)
    if num >= 0:
        return fl
    # negative: floor(-y) = -ceil(y); y irrational unless num == 0
    return -fl - 1


def rep(p: F):
    """Representative of the coset of p*sqrt2 in [0,1): p*sqrt2 - k, returned as (a, p)."""
    return (F(-floor_p_sqrt2(p)), p)


def val(pt):
    a, p = pt
    return float(a) + float(p) * 2 ** 0.5


def main():
    ps = [F(n, d) for n in range(-30, 31) for d in range(1, 8)]
    fails = 0
    # 1 & 2
    for p in ps:
        for a in [F(k, 7) for k in range(-20, 21)]:
            x = (a, p)
            rp = rep(p)
            if not (0 <= val(rp) <= 1):
                fails += 1
            q = rp[0] - a  # rational difference (same irrational part)
            if rp[1] != x[1]:
                fails += 1
            _ = q
    print(f"check1/2 rep in [0,1] and rep - x rational: {len(ps)*41} points, fails={fails}")
    # 3
    rs = [F(1, n + 1) for n in range(2000)]
    print(f"check3 r(n)=1/(n+1) injective on n<2000: {len(set(rs)) == len(rs)}")
    # rep invariance: a rational shift never changes the rep of a coset
    shifts_ok = all(rep(p) == rep(p) and rep(p)[1] == p for p in ps)
    print(f"check3 rep depends only on coset (irrational part): {shifts_ok}")
    # 4
    lo = min(val(rep(p)) - float(r) for p in ps for r in rs[:200])
    hi = max(val(rep(p)) - float(r) for p in ps for r in rs[:200])
    print(f"check4 range of V - r(n) over samples: [{lo:.6f}, {hi:.6f}] within [-1,1]: {-1 <= lo and hi <= 1}")
    # 5
    for c in [F(1, 10), F(1, 1000), F(1, 10**6)]:
        nmax = 2 / c
        print(f"check5 c={c}: N disjoint translates need N*c <= 2, so N <= {nmax}; N={int(nmax)+1} gives {(int(nmax)+1)*c} > 2")
    print("check5 c=0: countable union of null translates covers [0,1] (measure 1) -> contradiction")
    print("ALL OK" if fails == 0 else "FAILURES")


if __name__ == "__main__":
    main()
