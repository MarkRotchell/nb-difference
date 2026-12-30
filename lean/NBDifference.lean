import NBDifference.Appell
import NBDifference.Binomial
import NBDifference.ClosedForm
import NBDifference.Independence
import NBDifference.LazyWalk
import NBDifference.NegativeBinomial
import NBDifference.RandomWalk
import NBDifference.Recurrence

/-!
# The negative binomial difference distribution

Standard background is in `Binomial`, `NegativeBinomial` and `Independence`. The results of the note
are the declarations marked `theorem` in `ClosedForm`, `Appell`, `Recurrence` and `RandomWalk`;
supporting facts are marked `lemma`.

## Reading the statements

* `I` is the interval `[0, 1]`, so `p : I` is a probability.
* `HasLaw Y μ P`: the random variable `Y` has distribution `μ`. Here `P` is the underlying
  probability.
* `Y ⟂ᵢ[P] Z`: `Y` and `Z` are independent.
* `P.real A`, `μ.real A`: the probability of `A`, as a real number.
* `{n}`, `Set.Ici n`, `Set.Iic n`: the sets `= n`, `≥ n` and `≤ n`.
* `range n`: the numbers `0, …, n - 1`.
* `HasSum f a`: the infinite series `∑ f` converges, with sum `a`.
-/
