# The negative binomial difference distribution

[![CI](https://github.com/MarkRotchell/nb-difference/actions/workflows/ci.yml/badge.svg)](https://github.com/MarkRotchell/nb-difference/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25799071.svg)](https://doi.org/10.5281/zenodo.25799071)

Let $X = Y - Z$, where $Y \sim \mathrm{NB}(r_1, p_1)$ and $Z \sim \mathrm{NB}(r_2, p_2)$ are independent negative binomial counts. This repository has finite sums and other formulas for the distribution of $X$, Lean 4 proofs that the formulas are correct, and a Python module that evaluates them.

<p align="center"><img src="note/shapes.png" width="720" alt="The pmf of X for four parameter choices: sharp-peaked and smooth, symmetric and skewed."></p>

Its shape ranges from a sharp peak to a smooth bell, and its spread and the weights of its two tails can be tuned separately.

The distribution itself is not new: it has been introduced independently at least five times, and its pmf is known in terms of the Gauss hypergeometric function. None of those sources evaluates the cdf other than as an infinite sum. The new results here include:

- **Finite sums for the cdf and survival function** when $r_1$ or $r_2$ is an integer.
- **The survival function for all real $r_1, r_2$** as a single value of Appell's function $F_1$.
- **A recurrence for the survival function**, and a correction to the published recurrence for the pmf.
- **A stopped random walk** whose displacement has this distribution, when $r_1 = r_2$ is an integer.

The [note](note/note.pdf) lists every result with its source or its Lean theorem. A longer paper with written proofs is in preparation.

## Two of the results

Write $q_i = 1 - p_i$ and $p_2' = p_2 / (1 - q_1 q_2)$, and let $S(k) = P(\cdot \ge k)$ denote a survival function. Negative binomials count failures before the $r$-th success.

**Integer $r_1$.** For $k \ge 0$, the survival function is a sum of $r_1$ terms:

```math
P(X \ge k) = \sum_{j=0}^{r_1 - 1} f_{\mathrm{NB}}(j;\, r_2, p_2') \cdot S_{\mathrm{Bin}}(k + j;\; k + r_1 - 1,\, q_1).
```

**Real $r_1, r_2$.** For $k \ge 0$,

```math
P(X \ge k) = p_2^{r_2}\, f_{\mathrm{NB}}(k;\, r_1, p_1) \cdot F_1(r_1 + k;\; 1, r_2;\; k + 1;\; q_1,\, q_1 q_2).
```

Here $F_1$ is Appell's first hypergeometric function ([DLMF §16.13](https://dlmf.nist.gov/16.13)).

Both results have lower-tail counterparts with the parameters exchanged. The note gives these, and a short explanation of why the first sum is finite.

## Proved in Lean

Each result is a theorem about random variables: $Y$ and $Z$ are independent with the stated laws, and the result concerns a probability such as $P(Y - Z \ge k)$. Every theorem uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which [`lean/Axioms.lean`](lean/Axioms.lean) checks.

| Result | Lean theorem | File |
|---|---|---|
| Survival function as a binomial difference, integer $r_1$ | `survival_eq_binomial_sub` | [`ClosedForm.lean`](lean/NBDifference/ClosedForm.lean) |
| Finite sums for the survival function and cdf | `survival_closed_form`, `survival_closed_form'`, `cdf_closed_form`, `cdf_closed_form'` | [`ClosedForm.lean`](lean/NBDifference/ClosedForm.lean) |
| Finite sums for the pmf | `pmf_closed_form`, `pmf_elementary` | [`ClosedForm.lean`](lean/NBDifference/ClosedForm.lean) |
| Convolution form of the survival function, real $r_1, r_2$ | `survival_convolution` | [`ClosedForm.lean`](lean/NBDifference/ClosedForm.lean) |
| Appell $F_1$ form of the survival function | `survival_appell` | [`Appell.lean`](lean/NBDifference/Appell.lean) |
| Recurrences for the pmf and survival function | `pmf_recurrence`, `survival_recurrence` | [`Recurrence.lean`](lean/NBDifference/Recurrence.lean) |
| Stopped lazy random walk, equal integer $r$ | `map_displacement_eq_map_sub`, `map_sub_eq_map_displacement` | [`LazyWalk.lean`](lean/NBDifference/LazyWalk.lean) |

To trust a result, check its statement and the definitions it uses. Mathlib supplies the binomial distribution; the library defines the negative binomial for real $r$ (`negBinomial`, in [`NegativeBinomial.lean`](lean/NBDifference/NegativeBinomial.lean)) and Appell's $F_1$ as a double series (`appellF1`).

To build, install Lean with [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake exe cache get    # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

## Python

[`python/nbdifference.py`](python/nbdifference.py) is a single module with `pmf`, `sf` and `cdf`. It needs NumPy and SciPy.

```python
>>> from nbdifference import pmf, sf, cdf
>>> sf([0, 10, 100], 3, 0.4, 1.7, 0.3)      # P(X >= k), with r1 = 3, p1 = 0.4, r2 = 1.7, p2 = 0.3
array([6.13595306e-01, 3.28281669e-02, 1.85230444e-20])
>>> cdf(-600, 2.5, 0.4, 1.7, 0.3)           # P(X <= -600)
1.8976752152094175e-92
```

Note that `sf(k)` is $P(X \ge k)$, not SciPy's $P(X > k)$.

When $r_1$ is an integer, the module uses the finite sums. Otherwise it sums the hypergeometric series of the pmf and the convolution form of the survival function directly, stopping on a rigorous bound for the remainder. Lower-tail values use the same formulas with the parameters exchanged, so nothing is computed by subtracting from 1, and small probabilities in either tail keep their relative accuracy. Against reference values computed two independent ways at 60 significant digits, the relative error is below $10^{-13}$ for values down to about $10^{-300}$.

To run the tests, from `python/`:

```sh
pip install -r requirements.txt
python -m pytest --doctest-modules nbdifference.py test_nbdifference.py
```

The reference values are in `reference_values.csv`; `make_reference.py` regenerates them with mpmath.

## The note

[`note/note.pdf`](note/note.pdf) is the catalogue of results. To rebuild it, from `note/`:

```sh
python lean_links.py         # links each cited theorem to its line; fails if one is missing
python make_figure_data.py   # the pmf values in the figure, from the Python module
pdflatex note && bibtex note && pdflatex note && pdflatex note
```

The figure above is the note's, built on its own by `fig_shapes_standalone.tex`.

## Citing

For the results, please cite the note, which is archived on Zenodo as a preprint:

> Rotchell, M. (2026). *The negative binomial difference distribution: closed forms and recurrences* [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.25799311

For the Lean library or the Python module, please cite the software release:

> Rotchell, M. (2026). *The negative binomial difference distribution: closed forms and recurrences* [Software]. Zenodo. https://doi.org/10.5281/zenodo.25799071

Both DOIs always resolve to the latest version. The v1.0.0 versions are [10.5281/zenodo.25799312](https://doi.org/10.5281/zenodo.25799312) (note) and [10.5281/zenodo.25799072](https://doi.org/10.5281/zenodo.25799072) (software). GitHub's *Cite this repository* button, in the sidebar, gives the software citation from [`CITATION.cff`](CITATION.cff) in other formats, including BibTeX.

## Use of AI

The author started this work from the recurrences, posed the questions behind the other results, directed the work, and is responsible for the content. The other results were developed in conversation with AI models, including Claude, made by Anthropic. Claude also wrote the Lean proofs and the Python module, and helped to search the literature and draft the note.

## Licence

The code (Lean and Python) is under the [Apache License 2.0](LICENSE). The note is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
