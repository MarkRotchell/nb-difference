"""Tests for nbdifference.

The accuracy tests compare against reference_values.csv, written by
make_reference.py: each value there was computed by two independent routes at
60 significant digits, which agreed to 30. Neither route is the series the
module sums.
"""

from __future__ import annotations

import csv
import math
from collections import defaultdict
from pathlib import Path
from typing import TypeAlias

import numpy as np
import pytest

import nbdifference as nbd

RTOL = 1e-13
SMALLEST = 1e-300  # below this, double precision cannot hold the value

Params: TypeAlias = tuple[float, float, float, float]
Table: TypeAlias = dict[tuple[str, Params], list[tuple[int, float]]]


def _load() -> Table:
    table: Table = defaultdict(list)
    with Path(__file__).with_name("reference_values.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            params = (float(row["r1"]), float(row["p1"]), float(row["r2"]), float(row["p2"]))
            table[row["function"], params].append((int(row["k"]), float(row["value"])))
    return table


REFERENCE = _load()
PARAMS = sorted({params for _, params in REFERENCE})


@pytest.mark.parametrize("function, params", sorted(REFERENCE))
def test_against_reference(function: str, params: Params) -> None:
    rows = [(k, v) for k, v in REFERENCE[function, params] if v >= SMALLEST]
    ks = [k for k, _ in rows]
    got = getattr(nbd, function)(ks, *params)
    errs = [(abs(g - v) / v, k) for g, (k, v) in zip(got, rows)]
    worst, at = max(errs)
    assert worst < RTOL, f"{function}{params}: relative error {worst:.1e} at k={at}"


@pytest.mark.parametrize("params", PARAMS)
def test_consistency(params: Params) -> None:
    """The pmf is the difference of consecutive sf values, and with the two
    tails it sums to 1 (all positive terms, so nothing cancels)."""
    ks = np.arange(-60, 61)
    f = nbd.pmf(ks, *params)
    s = nbd.sf(ks, *params)
    np.testing.assert_allclose(f[:-1], s[:-1] - s[1:], rtol=1e-9, atol=1e-15)
    total = math.fsum([nbd.cdf(-61, *params), *f, nbd.sf(61, *params)])
    assert math.isclose(total, 1.0, rel_tol=1e-12)


@pytest.mark.parametrize("params", [(3, 0.4, 2.5, 0.5), (4, 0.35, 6, 0.45), (1, 0.2, 0.7, 0.6)])
def test_finite_sums_match_series(params: Params) -> None:
    """For integer r1 the finite sums and the general series agree."""
    for k in (0, 1, 5, 30, 150):
        assert math.isclose(nbd._upper_pmf(k, *params), nbd._pmf_series(k, *params), rel_tol=1e-13)
        assert math.isclose(nbd._tail(k, *params), nbd._sf_series(k, *params), rel_tol=1e-13)


def test_r1_equal_one() -> None:
    """For r1 = 1 and k >= 0, P(X >= k) = (p2')^r2 q1^k exactly."""
    r2, p1, p2 = 2.3, 0.4, 0.3
    p2m = p2 / (1 - (1 - p1) * (1 - p2))
    for k in (0, 3, 17, 90):
        assert math.isclose(nbd.sf(k, 1, p1, r2, p2), p2m**r2 * (1 - p1) ** k, rel_tol=1e-14)


def test_non_integer_k() -> None:
    params = (2.7, 0.3, 1.4, 0.6)
    assert nbd.pmf(2.5, *params) == 0.0
    assert nbd.sf(2.5, *params) == nbd.sf(3, *params)
    assert nbd.cdf(-2.5, *params) == nbd.cdf(-3, *params)


def test_scalar_and_array_shapes() -> None:
    params = (2.7, 0.3, 1.4, 0.6)
    assert isinstance(nbd.pmf(3, *params), float)
    assert nbd.sf([[0, 1], [2, 3]], *params).shape == (2, 2)


@pytest.mark.parametrize("bad", [(0, 0.5, 1, 0.5), (1, 0, 1, 0.5), (1, 0.5, 1, 1.0), (-1, 0.5, 1, 0.5)])
def test_invalid_parameters(bad: Params) -> None:
    with pytest.raises(ValueError):
        nbd.pmf(0, *bad)
