"""The NB-difference distribution: the law of X = Y - Z.

Y ~ NB(r1, p1) and Z ~ NB(r2, p2) are independent. NB(r, p) counts failures
before the r-th success, so P(Y = k) = C(k + r - 1, k) p^r (1 - p)^k for
k = 0, 1, ..., with r > 0 real and 0 < p < 1.

Functions:

    pmf(k, r1, p1, r2, p2)  P(X = k)
    sf(k, r1, p1, r2, p2)   P(X >= k)   (note: >=, unlike scipy's P(X > k))
    cdf(k, r1, p1, r2, p2)  P(X <= k)

Each takes a scalar k, returning a float, or an array-like k, returning an
array of the same shape. See their docstrings for details.

Method, following the note.

* If r1 is a positive integer, P(X = k) and P(X >= k) for k >= 0 are finite
  sums of r1 binomial and negative binomial terms.
* Otherwise P(X = k), k >= 0, is Ong's Gauss hypergeometric form

      P(X = k) = p2^r2 f_NB(k; r1, p1) 2F1(r1 + k, r2; k + 1; q1 q2),

  and P(X >= k), at any integer k, is the convolution form

      P(X >= k) = sum_m f_NB(m; r2, p2) S_NB(k + m; r1, p1),

  which is the Appell F1 form with one of its two sums done exactly, by the
  incomplete beta function S_NB(j; r, p) = I_q(j, r).

The two series are summed directly: each term comes from the previous one by
the term ratio, and the sum stops once a rigorous bound on the remainder is
below 1e-17 of the total. Terms are carried as a float times a power of two,
so neither a huge 2F1 value nor a tiny prefactor such as p2^r2 overflows or
underflows on the way. scipy.special.hyp2f1 is not used: in parts of the
parameter space (q1 q2 near 1, or large r) it returns wrong values without
warning.

Exchanging (r1, p1) and (r2, p2) turns X into -X, which gives P(X = k) for
k < 0 and P(X <= k) for every k. No result is computed as 1 minus another, so
sf and cdf are accurate in relative terms everywhere.

Results below about 1e-308 lose precision and then underflow to 0.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Iterable, Sequence
from typing import Any, TypeAlias, overload

import numpy as np
from numpy.typing import NDArray
from scipy import special, stats

__all__ = ["pmf", "sf", "cdf"]

Floats: TypeAlias = NDArray[np.float64]
Scalar: TypeAlias = float | np.integer[Any] | np.floating[Any]
"""A single value of k: a Python or NumPy number."""
Array: TypeAlias = NDArray[np.integer[Any] | np.floating[Any]] | Sequence[Any]
"""Several values of k: a NumPy array or a (possibly nested) sequence."""

_Vectorised: TypeAlias = Callable[[Floats], Floats]

# Use the finite sums for integer r1 up to this size; above it, the series are
# cheaper.
_MAX_CLOSED_FORM_TERMS = 100_000

# Stop a series when the bound on its remainder falls below this fraction of
# the partial sum.
_RTOL = 1e-17

# Rescale the running sum by a power of two once it exceeds 2^_RESCALE_AT, and
# multiply at most e^_MAX_LOG_STEP into a term between rescalings, so that no
# intermediate value leaves the double-precision range.
_RESCALE_AT = 400
_MAX_LOG_STEP = 300.0


def _check(r1: float, p1: float, r2: float, p2: float) -> None:
    for name, r in (("r1", r1), ("r2", r2)):
        if not (math.isfinite(r) and r > 0):
            raise ValueError(f"{name} must be a positive real number, got {r}")
    for name, p in (("p1", p1), ("p2", p2)):
        if not 0 < p < 1:
            raise ValueError(f"{name} must lie strictly between 0 and 1, got {p}")


def _modified_p(p1: float, p2: float) -> float:
    """p2' = p2 / (1 - q1 q2), with 1 - q1 q2 written to avoid cancellation."""
    return p2 / (p1 + p2 - p1 * p2)


def _closed_form_terms(r1: float) -> int | None:
    """The number of terms r1 if the finite sums apply, otherwise None."""
    if float(r1).is_integer() and r1 <= _MAX_CLOSED_FORM_TERMS:
        return int(r1)
    return None


def _series(
    ratio: _Vectorised, ratio_bound: Callable[[float], float], weight: _Vectorised | None = None
) -> tuple[float, int]:
    """sum_m c_m w_m over m >= 0, where c_0 = 1 and c_{m+1} = c_m ratio(m).

    ratio(m) and weight(m) take arrays of m. The weights must lie in [0, 1] and
    not increase with m (default: all 1). ratio_bound(M) must bound ratio(m)
    for every m >= M. Once ratio_bound(M) < 1, the terms with m >= M sum to at
    most w_M c_M / (1 - ratio_bound(M)), which decides when to stop.

    Returns (s, e) with the sum equal to s 2^e.
    """
    total, c, e = 0.0, 1.0, 0
    m0, block = 0, 64
    while True:
        m = np.arange(m0, m0 + block, dtype=float)
        rho = ratio(m)
        w = np.ones(block) if weight is None else weight(m)
        step = max(1, min(block, int(_MAX_LOG_STEP // max(np.abs(np.log(rho)).max(), 1e-300))))
        for i in range(0, block, step):
            r = rho[i:i + step]
            cs = c * np.concatenate(([1.0], np.cumprod(r[:-1])))
            total += math.fsum(cs * w[i:i + step])
            c = float(cs[-1] * r[-1])
            big = max(total, c)
            if big > 2.0**_RESCALE_AT:
                shift = math.frexp(big)[1]
                total, c, e = math.ldexp(total, -shift), math.ldexp(c, -shift), e + shift
        m0 += block
        bound_ratio = ratio_bound(m0)
        if bound_ratio < 1:
            w_next = 1.0 if weight is None else float(weight(np.array([float(m0)]))[0])
            if w_next * c / (1 - bound_ratio) <= _RTOL * total:
                return total, e
        block = min(2 * block, 4096)


def _scaled(value: float, log_value: float) -> tuple[float, int]:
    """(mantissa, exponent) of a positive number, from its value if that is a
    normal float, and otherwise from its natural logarithm."""
    if value > 1e-300:
        return math.frexp(value)
    log2 = log_value / math.log(2)
    whole = math.floor(log2)
    return 2.0 ** (log2 - whole), whole


def _product(parts: Iterable[tuple[float, int]], s: float, e: int) -> float:
    """The product of (mantissa, exponent) pairs and s 2^e, as a float."""
    mant, exp = math.frexp(s)
    exp += e
    for pm, pe in parts:
        mant *= pm
        exp += pe
    return math.ldexp(mant, exp)


def _pmf_series(k: int, r1: float, p1: float, r2: float, p2: float) -> float:
    """P(X = k), k >= 0, by Ong's form: the 2F1 series summed directly."""
    a, b, c, z = r1 + k, r2, k + 1.0, (1 - p1) * (1 - p2)

    def ratio(m: Floats) -> Floats:
        return (a + m) * (b + m) * z / ((c + m) * (m + 1))

    def ratio_bound(M: float) -> float:
        return z * max(1.0, (a + M) / (c + M)) * max(1.0, (b + M) / (1 + M))

    s, e = _series(ratio, ratio_bound)
    parts = [
        _scaled(p2**r2, r2 * math.log(p2)),
        _scaled(float(stats.nbinom.pmf(k, r1, p1)), float(stats.nbinom.logpmf(k, r1, p1))),
    ]
    return _product(parts, s, e)


def _sf_series(k: int, r1: float, p1: float, r2: float, p2: float) -> float:
    """P(X >= k), any integer k, by the convolution form summed directly.

    c_m = f_NB(m; r2, p2) / p2^r2 has ratio q2 (m + r2) / (m + 1); the weights
    are S_NB(k + m; r1, p1) = I_q1(k + m, r1), which is 1 for k + m <= 0.
    """
    q1, q2 = 1 - p1, 1 - p2

    def weight(m: Floats) -> Floats:
        j = k + m
        return np.asarray(np.where(j >= 1, special.betainc(np.maximum(j, 1.0), r1, q1), 1.0), dtype=np.float64)

    def ratio(m: Floats) -> Floats:
        return q2 * (m + r2) / (m + 1)

    def ratio_bound(M: float) -> float:
        return q2 * max(1.0, (M + r2) / (M + 1))

    s, e = _series(ratio, ratio_bound, weight)
    return _product([_scaled(p2**r2, r2 * math.log(p2))], s, e)


def _upper_pmf(k: int, r1: float, p1: float, r2: float, p2: float) -> float:
    """P(X = k) for integer k >= 0."""
    n1 = _closed_form_terms(r1)
    if n1 is None:
        return _pmf_series(k, r1, p1, r2, p2)
    j = np.arange(n1)
    terms = stats.nbinom.pmf(j, r2, _modified_p(p1, p2)) * stats.binom.pmf(k + j, k + n1 - 1, 1 - p1)
    return p1 * math.fsum(terms)


def _tail(k: int, r1: float, p1: float, r2: float, p2: float) -> float:
    """P(X >= k) for any integer k."""
    n1 = _closed_form_terms(r1)
    if n1 is None or k < 0:
        return _sf_series(k, r1, p1, r2, p2)
    j = np.arange(n1)
    # P(U >= k + j) for U ~ Bin(k + n1 - 1, q1); scipy's sf is P(U > .).
    terms = stats.nbinom.pmf(j, r2, _modified_p(p1, p2)) * stats.binom.sf(k + j - 1, k + n1 - 1, 1 - p1)
    return math.fsum(terms)


def _pmf1(k: float, r1: float, p1: float, r2: float, p2: float) -> float:
    if not k.is_integer():
        return 0.0
    n = int(k)
    return _upper_pmf(n, r1, p1, r2, p2) if n >= 0 else _upper_pmf(-n, r2, p2, r1, p1)


def _sf1(k: float, r1: float, p1: float, r2: float, p2: float) -> float:
    return _tail(math.ceil(k), r1, p1, r2, p2)


def _cdf1(k: float, r1: float, p1: float, r2: float, p2: float) -> float:
    # P(X <= k) = P(-X >= -k).
    return _tail(-math.floor(k), r2, p2, r1, p1)


def _apply(
    f: Callable[[float, float, float, float, float], float],
    k: Scalar | Array,
    r1: float,
    p1: float,
    r2: float,
    p2: float,
) -> float | Floats:
    r1, p1, r2, p2 = float(r1), float(p1), float(r2), float(p2)
    _check(r1, p1, r2, p2)
    ks = np.asarray(k, dtype=np.float64)
    if not np.all(np.isfinite(ks)):
        raise ValueError("k must be finite")
    out = np.array([f(float(x), r1, p1, r2, p2) for x in ks.ravel()], dtype=np.float64).reshape(ks.shape)
    if ks.ndim == 0 and not isinstance(k, np.ndarray):
        return float(out)
    return out


@overload
def pmf(k: Scalar, r1: float, p1: float, r2: float, p2: float) -> float: ...
@overload
def pmf(k: Array, r1: float, p1: float, r2: float, p2: float) -> Floats: ...
def pmf(k: Scalar | Array, r1: float, p1: float, r2: float, p2: float) -> float | Floats:
    """Probability mass function, P(X = k).

    X = Y - Z, where Y ~ NB(r1, p1) and Z ~ NB(r2, p2) are independent, and
    NB(r, p) counts the failures before the r-th success.

    Parameters
    ----------
    k : float or array_like of float
        The value or values of k. Non-integer values give 0.
    r1, r2 : float
        Dispersion parameters of Y and Z: any positive real numbers.
    p1, p2 : float
        Success probabilities of Y and Z, strictly between 0 and 1.

    Returns
    -------
    float or numpy.ndarray
        A float for a scalar k; otherwise an array of float64 with the shape
        of k (a NumPy array, even 0-dimensional, gives an array).

    Raises
    ------
    ValueError
        If a parameter is out of range, or k is not finite.

    Notes
    -----
    For integer r1 and k >= 0 this is a finite sum of r1 terms; otherwise it
    is Ong's 2F1 form, summed directly to full double precision. Values for
    k < 0 come from the same formulas with the parameters exchanged. The
    relative error is a few units in 1e-14 down to values of about 1e-300.

    Examples
    --------
    With r1 = r2 = 1, X has the skew discrete Laplace distribution, and
    P(X = 0) = p1 p2 / (1 - q1 q2):

    >>> round(pmf(0, 1, 0.5, 1, 0.5), 15)
    0.333333333333333
    >>> pmf([-1, 0, 1], 2.7, 0.3, 1.4, 0.6)
    array([0.03054502, 0.06216152, 0.08576115])
    """
    return _apply(_pmf1, k, r1, p1, r2, p2)


@overload
def sf(k: Scalar, r1: float, p1: float, r2: float, p2: float) -> float: ...
@overload
def sf(k: Array, r1: float, p1: float, r2: float, p2: float) -> Floats: ...
def sf(k: Scalar | Array, r1: float, p1: float, r2: float, p2: float) -> float | Floats:
    """Survival function, P(X >= k).

    Note the non-strict inequality: scipy's ``sf`` is P(X > k) instead.

    X = Y - Z, where Y ~ NB(r1, p1) and Z ~ NB(r2, p2) are independent, and
    NB(r, p) counts the failures before the r-th success.

    Parameters
    ----------
    k : float or array_like of float
        The value or values of k. Non-integer values are rounded up.
    r1, r2 : float
        Dispersion parameters of Y and Z: any positive real numbers.
    p1, p2 : float
        Success probabilities of Y and Z, strictly between 0 and 1.

    Returns
    -------
    float or numpy.ndarray
        A float for a scalar k; otherwise an array of float64 with the shape
        of k (a NumPy array, even 0-dimensional, gives an array).

    Raises
    ------
    ValueError
        If a parameter is out of range, or k is not finite.

    Notes
    -----
    For integer r1 and k >= 0 this is a finite sum of r1 terms; otherwise it
    is the convolution form, summed directly to full double precision, at any
    k. Nothing is computed as 1 minus another probability, so small values are
    accurate in relative terms on both sides of 0: the relative error is a few
    units in 1e-15 down to values of about 1e-300.

    Examples
    --------
    With r1 = 1, P(X >= k) = (p2')^r2 q1^k for k >= 0, where
    p2' = p2 / (1 - q1 q2):

    >>> round(sf(3, 1, 0.5, 2, 0.5), 15)  # (2/3)^2 (1/2)^3 = 1/18
    0.055555555555556
    >>> sf([-1, 0, 1], 2.7, 0.3, 1.4, 0.6)
    array([0.97528369, 0.94473867, 0.88257715])
    """
    return _apply(_sf1, k, r1, p1, r2, p2)


@overload
def cdf(k: Scalar, r1: float, p1: float, r2: float, p2: float) -> float: ...
@overload
def cdf(k: Array, r1: float, p1: float, r2: float, p2: float) -> Floats: ...
def cdf(k: Scalar | Array, r1: float, p1: float, r2: float, p2: float) -> float | Floats:
    """Cumulative distribution function, P(X <= k).

    X = Y - Z, where Y ~ NB(r1, p1) and Z ~ NB(r2, p2) are independent, and
    NB(r, p) counts the failures before the r-th success.

    Parameters
    ----------
    k : float or array_like of float
        The value or values of k. Non-integer values are rounded down.
    r1, r2 : float
        Dispersion parameters of Y and Z: any positive real numbers.
    p1, p2 : float
        Success probabilities of Y and Z, strictly between 0 and 1.

    Returns
    -------
    float or numpy.ndarray
        A float for a scalar k; otherwise an array of float64 with the shape
        of k (a NumPy array, even 0-dimensional, gives an array).

    Raises
    ------
    ValueError
        If a parameter is out of range, or k is not finite.

    Notes
    -----
    P(X <= k) = P(-X >= -k), and -X has the NB-difference distribution with
    the parameters exchanged, so this is ``sf`` of that distribution at -k,
    with the same accuracy.

    Examples
    --------
    >>> round(cdf(0, 2.7, 0.3, 1.4, 0.6), 12)
    0.11742284915
    >>> cdf([-1, 0, 1], 2.7, 0.3, 1.4, 0.6)
    array([0.05526133, 0.11742285, 0.203184  ])
    """
    return _apply(_cdf1, k, r1, p1, r2, p2)

