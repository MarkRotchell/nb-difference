"""Generate reference_values.csv: high-precision values for the tests.

Each value is computed by two independent routes at 60 significant digits and
kept only if they agree to 30. Run from this directory:

    python make_reference.py

Routes, for X = Y - Z:

    pmf  A: Ong's form, p2^r2 f_NB(k; r1, p1) 2F1(r1 + k, r2; k + 1; q1 q2)
            (parameters exchanged for k < 0), with mpmath's hyp2f1.
         B: S(k) - S(k + 1), with S from route A for sf, at enough extra
            precision to keep 60 digits after the subtraction.
    sf   A: the convolution form, sum_m f_NB(m; r2, p2) S_NB(k + m; r1, p1),
            at any integer k, with S_NB from mpmath's incomplete beta.
         B: the upper tail beyond the largest k, summed term by term from the
            route-A pmf, then route-A pmf values added on going down.
    cdf  A and B: as for sf, applied to -X, which has the parameters exchanged.

The Appell form is not used: mpmath's appellf1 takes over a second per call
when q1 is near 1, and the table needs thousands of calls.
"""

from __future__ import annotations

import csv
from collections.abc import Callable
from pathlib import Path
from typing import TypeAlias

import mpmath as mp
from mpmath import mpf  # mpmath has no type stubs, so mpf is Any to a type checker

Params: TypeAlias = tuple[mpf | int, mpf | int, mpf | int, mpf | int]

DPS = 60
AGREE = mp.mpf(10) ** -30

# (r1, p1, r2, p2). The first ten are the test cases; then long tails, q1 q2
# near 1, and large r, where scipy.special.hyp2f1 fails.
PARAMS = [
    (2.7, 0.3, 1.4, 0.6),
    (3, 0.4, 2.5, 0.5),
    (0.4, 0.7, 5, 0.2),
    (5, 0.2, 0.4, 0.7),
    (4, 0.35, 6, 0.45),
    (2.5, 0.5, 2.5, 0.3),
    (1, 0.5, 1, 0.5),
    (25.0, 0.6, 18.5, 0.55),
    (0.5, 0.2, 0.8, 0.25),
    (0.5, 0.9, 30, 0.1),
    (0.8, 0.05, 1.3, 0.1),
    (2.7, 0.03, 1.4, 0.02),
    (40.5, 0.05, 0.7, 0.04),
    (400.5, 0.5, 350.3, 0.45),
    (1000.5, 0.8, 2.5, 0.3),
]
KS = list(range(-25, 41)) + [-400, -150, 150, 400]


def nb_pmf(k: int, r: mpf | int, p: mpf) -> mpf:
    return mp.binomial(k + r - 1, k) * p**r * (1 - p) ** k


def ong_pmf(k: int, r1: mpf | int, p1: mpf, r2: mpf | int, p2: mpf) -> mpf:
    if k < 0:
        return ong_pmf(-k, r2, p2, r1, p1)
    return p2**r2 * nb_pmf(k, r1, p1) * mp.hyp2f1(r1 + k, r2, k + 1, (1 - p1) * (1 - p2))


class Convolution:
    """P(X >= k) = sum_m f_NB(m; r2, p2) S_NB(k + m; r1, p1), any integer k.

    The terms with m >= M sum to at most S_NB(k + M; r1, p1) P(Z >= M), which
    decides when to stop. Values are cached for each working precision.
    """

    def __init__(self, r1: mpf | int, p1: mpf, r2: mpf | int, p2: mpf) -> None:
        self.r1, self.q1, self.r2, self.p2, self.q2 = r1, 1 - p1, r2, p2, 1 - p2
        self.cache: dict[int, tuple[dict[int, mpf], list[mpf]]] = {}

    def _tables(self) -> tuple[dict[int, mpf], list[mpf]]:
        return self.cache.setdefault(mp.mp.dps, ({}, [self.p2**self.r2]))

    def _sy(self, j: int) -> mpf:
        sy, _ = self._tables()
        if j <= 0:
            return mp.mpf(1)
        if j not in sy:
            sy[j] = mp.betainc(j, self.r1, 0, self.q1, regularized=True)
        return sy[j]

    def _fz(self, m: int) -> mpf:
        _, fz = self._tables()
        while len(fz) <= m:
            n = len(fz) - 1
            fz.append(fz[-1] * self.q2 * (n + self.r2) / (n + 1))
        return fz[m]

    def sf(self, k: int) -> mpf:
        total, m = mp.mpf(0), 0
        while True:
            total += self._fz(m) * self._sy(k + m)
            m += 1
            if m % 50 == 0:
                bound = self._sy(k + m) * mp.betainc(m, self.r2, 0, self.q2, regularized=True)
                if bound < total * mp.mpf(10) ** -(mp.mp.dps + 5):
                    return total


def difference(f: Callable[[], tuple[mpf, mpf]]) -> mpf:
    """a - b for (a, b) = f(), with enough extra digits to keep DPS of them.

    The subtraction loses about log10(|a| / |a - b|) digits, so f is
    recomputed with that many more, rounded up to a multiple of 20 so that
    cached values at each precision are reused.
    """
    extra = 20
    while True:
        with mp.workdps(DPS + extra):
            a, b = f()
            v = a - b
        if v != 0:
            lost = max(0, int(mp.log10(abs(a) / abs(v))) + 1)
            if extra >= lost + 10:
                return +v
            extra = 20 * ((lost + 10 + 19) // 20)
        else:
            extra *= 2


def upper_tail_sum(k0: int, P: Params) -> mpf:
    """sum_{j >= k0} P(X = j), term by term, to 10^-(DPS + 5) of the total."""
    total, j, small = mp.mpf(0), k0, 0
    while small < 50:
        t = ong_pmf(j, *P)
        total += t
        small = small + 1 if t < total * mp.mpf(10) ** -(DPS + 5) else 0
        j += 1
    return total


def reference(P: Params) -> list[tuple[str, mpf | int, mpf | int, mpf | int, mpf | int, int, str]]:
    r1, p1, r2, p2 = P
    swap = (r2, p2, r1, p1)
    lo, hi = min(KS), max(KS)
    pmf = {j: ong_pmf(j, *P) for j in range(lo, hi + 1)}

    # Route B for sf and cdf: tails beyond the range, then running sums inward.
    sf_b, s = {}, upper_tail_sum(hi + 1, P)
    for j in range(hi, lo - 1, -1):
        s += pmf[j]
        sf_b[j] = s
    cdf_b, c = {}, upper_tail_sum(-lo + 1, swap)  # P(X <= lo - 1) = P(-X >= 1 - lo)
    for j in range(lo, hi + 1):
        c += pmf[j]
        cdf_b[j] = c

    conv, conv_swap = Convolution(*P), Convolution(*swap)

    def pmf_b(k: int) -> mpf:
        return difference(lambda: (conv.sf(k), conv.sf(k + 1)))

    rows = []
    for k in KS:
        for kind, a, b in (
            ("pmf", pmf[k], pmf_b(k)),
            ("sf", conv.sf(k), sf_b[k]),
            ("cdf", conv_swap.sf(-k), cdf_b[k]),
        ):
            if abs(a - b) > AGREE * abs(a):
                raise RuntimeError(f"routes disagree: {kind}{P} at k={k}: {a} vs {b}")
            rows.append((kind, *P, k, mp.nstr(a, 30)))
    return rows


def main() -> None:
    mp.mp.dps = DPS
    rows = []
    for given in PARAMS:
        r1, p1, r2, p2 = (x if isinstance(x, int) else mp.mpf(x) for x in given)
        rows += reference((r1, p1, r2, p2))
        print("done", given, flush=True)
    path = Path(__file__).with_name("reference_values.csv")
    with path.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["function", "r1", "p1", "r2", "p2", "k", "value"])
        for kind, r1, p1, r2, p2, k, v in rows:
            w.writerow([kind, repr(float(r1)), repr(float(p1)), repr(float(r2)), repr(float(p2)), k, v])
    print(f"wrote {len(rows)} values to {path.name}")


if __name__ == "__main__":
    main()
