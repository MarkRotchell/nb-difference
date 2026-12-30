import Mathlib

/-!
# Binomial probabilities

Standard facts about the binomial distribution, which Mathlib defines as `Bin(n, p)`: the pmf and
survival function as real numbers, and their recursions in the number of trials.

## References

* N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Chapter 3.
* [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov), cited as DLMF.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ProbabilityTheory

namespace NBDifference

/-- The binomial pmf: the probability of `w` successes in `n` trials, each with probability `p`. -/
noncomputable def binomialPMF (n : ℕ) (p : ℝ) (w : ℕ) : ℝ :=
  n.choose w * p ^ w * (1 - p) ^ (n - w)

/-- More than `n` successes in `n` trials has probability zero. -/
lemma binomialPMF_eq_zero {n w : ℕ} (h : n < w) (p : ℝ) : binomialPMF n p w = 0 := by
  simp [binomialPMF, Nat.choose_eq_zero_of_lt h]

/-- Condition on the last trial: `w + 1` successes in `n + 1` trials means either a failure after
`w + 1` successes, or a success after `w`. This is Pascal's rule (DLMF 26.3.5) for probabilities. -/
lemma binomialPMF_succ (n : ℕ) (p : ℝ) (w : ℕ) :
    binomialPMF (n + 1) p (w + 1) = (1 - p) * binomialPMF n p (w + 1) + p * binomialPMF n p w := by
  rcases lt_or_ge w n with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp only [binomialPMF, Nat.choose_succ_succ, show w + d + 1 + 1 - (w + 1) = d + 1 by omega,
      show w + d + 1 - (w + 1) = d by omega, show w + d + 1 - w = d + 1 by omega]
    push_cast
    ring
  · rw [binomialPMF_eq_zero (show n < w + 1 by omega)]
    simp only [binomialPMF, Nat.choose_succ_succ,
      Nat.choose_eq_zero_of_lt (show n < w + 1 by omega),
      show n + 1 - (w + 1) = n - w by omega]
    push_cast
    ring

/-- Condition on the last trial, for no successes: the last trial must fail too. -/
lemma binomialPMF_zero (n : ℕ) (p : ℝ) :
    binomialPMF (n + 1) p 0 = (1 - p) * binomialPMF n p 0 := by
  simp [binomialPMF]; ring

/-- Condition on the last trial. -/
lemma sum_binomialPMF_succ (n : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    ∑ w ∈ range (n + 2), binomialPMF (n + 1) p w * g w =
      (1 - p) * ∑ w ∈ range (n + 1), binomialPMF n p w * g w +
        p * ∑ w ∈ range (n + 1), binomialPMF n p w * g (w + 1) := by
  have h : ∑ w ∈ range (n + 1), binomialPMF n p w * g w =
      ∑ w ∈ range (n + 1), binomialPMF n p (w + 1) * g (w + 1) + binomialPMF n p 0 * g 0 := by
    rw [← sum_range_succ' (fun w ↦ binomialPMF n p w * g w), sum_range_succ _ (n + 1),
      binomialPMF_eq_zero (Nat.lt_succ_self n)]
    ring
  rw [sum_range_succ', binomialPMF_zero, h, mul_add, mul_sum, mul_sum, add_right_comm,
    ← sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun w _ ↦ by rw [binomialPMF_succ]; ring
  · ring

/-- The binomial survival function `P(Bin(n, p) ≥ k)`. -/
noncomputable def binomialSurvival (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ∑ w ∈ range (n + 1), binomialPMF n p w * if k ≤ w then 1 else 0

/-- Condition on the last trial, for the survival function. -/
lemma binomialSurvival_succ (n : ℕ) (p : ℝ) (k : ℕ) :
    binomialSurvival (n + 1) p (k + 1) =
      (1 - p) * binomialSurvival n p (k + 1) + p * binomialSurvival n p k := by
  simp only [binomialSurvival, sum_binomialPMF_succ, Nat.add_le_add_iff_right]

/-- At least `k` successes in `n < k` trials has probability zero. -/
lemma binomialSurvival_eq_zero {n k : ℕ} (h : n < k) (p : ℝ) : binomialSurvival n p k = 0 :=
  sum_eq_zero fun w hw ↦ by rw [if_neg (by have := mem_range.1 hw; omega), mul_zero]

/-- At least zero successes is certain. This is the binomial theorem
(DLMF 1.2.2) for `p + (1 - p)`. -/
lemma binomialSurvival_zero (n : ℕ) (p : ℝ) : binomialSurvival n p 0 = 1 := by
  have := (add_pow p (1 - p) n).symm
  simp only [add_sub_cancel, one_pow] at this
  simp only [binomialSurvival, Nat.zero_le, if_true, mul_one]
  rw [← this]
  exact sum_congr rfl fun w _ ↦ by simp only [binomialPMF]; ring

/-- `P(Bin ≥ k) = P(Bin = k) + P(Bin ≥ k + 1)`. -/
lemma binomialSurvival_sub (n : ℕ) (p : ℝ) (k : ℕ) :
    binomialSurvival n p k = binomialPMF n p k + binomialSurvival n p (k + 1) := by
  have h : binomialPMF n p k = ∑ w ∈ range (n + 1), binomialPMF n p w * if w = k then 1 else 0 := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
    split_ifs with h
    · rfl
    · exact binomialPMF_eq_zero (by omega) p
  rw [h, binomialSurvival, binomialSurvival, ← sum_add_distrib]
  refine sum_congr rfl fun w _ ↦ ?_
  rcases lt_trichotomy k w with h | h | h
  · simp [h.le, h.ne', Nat.succ_le_of_lt h]
  · simp [h]
  · simp [h.not_ge, h.ne, show ¬ k + 1 ≤ w by omega]

/-- `binomialSurvival` is the probability that Mathlib's `Bin(n, p)` gives to `{k, k + 1, …}`. -/
lemma binomial_real_Ici (n : ℕ) (p : I) (k : ℕ) :
    Bin(n, p).real (Set.Ici k) = binomialSurvival n p k := by
  have h : ∀ k, 1 - ∑ i ∈ range k, binomialPMF n p i = binomialSurvival n p k := by
    intro k
    induction k with
    | zero => simp [binomialSurvival_zero]
    | succ k ih => rw [sum_range_succ, ← sub_sub, ih, binomialSurvival_sub]; ring
  rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, ← coe_range,
    ← sum_measureReal_singleton, ← h]
  simp only [binomial_real_singleton, binomialPMF]

end NBDifference
