import NBDifference.Binomial

/-!
# The negative binomial distribution

Mathlib has no negative binomial distribution, so this file defines it, for real `r`, and proves
standard facts about it.

* `negBinomial r p`: the law `NB(r, p)`, as a measure on `ℕ`.
* `modified p a`: the modified success probability, `p₁'` or `p₂'` in the note.
* `nbPMF_eq_binomialPMF`, `one_sub_sum_nbPMF`: the link to Bernoulli trials, for integer `r`.
* `hasSum_thinning`: keeping each of `NB(r, p)` items with probability `a` leaves
  `NB(r, modified p a)` items.

## References

* N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Chapter 5.
* [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov), cited as DLMF.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ProbabilityTheory

namespace NBDifference

/-! ### Definitions -/

/-- `P(N = n)` for `N ~ NB(r, p)`, the number of failures before the `r`-th success. -/
noncomputable def nbPMF (r p : ℝ) (n : ℕ) : ℝ :=
  Ring.choose (r + n - 1) n * p ^ r * (1 - p) ^ n

/-- The negative binomial distribution `NB(r, p)`, for real `r`, as a measure on `ℕ`. -/
noncomputable def negBinomial (r : ℝ) (p : I) : Measure ℕ :=
  Measure.sum fun n ↦ ENNReal.ofReal (nbPMF r p n) • Measure.dirac n

/-- The modified success probability lies between 0 and 1. -/
lemma modified_mem (p a : I) : (p : ℝ) / (1 - (1 - p) * (1 - a)) ∈ I := by
  obtain ⟨p, hp0, hp1⟩ := p
  obtain ⟨a, ha0, ha1⟩ := a
  have h : p ≤ 1 - (1 - p) * (1 - a) := by nlinarith [mul_nonneg ha0 (sub_nonneg.2 hp1)]
  exact ⟨div_nonneg hp0 (hp0.trans h), div_le_one_of_le₀ h (hp0.trans h)⟩

/-- The modified success probability `p / (1 - (1 - p) (1 - a))`. -/
noncomputable def modified (p a : I) : I := ⟨p / (1 - (1 - p) * (1 - a)), modified_mem p a⟩

/-- The modified success probability is positive when `p` is. -/
lemma modified_pos {p : I} (hp : 0 < p) (a : I) : 0 < modified p a := by
  have hp' : (0 : ℝ) < p := hp
  have h : 0 < 1 - (1 - (p : ℝ)) * (1 - a) := by
    nlinarith [mul_nonneg a.2.1 (sub_nonneg.2 p.2.2)]
  exact div_pos hp' h

/-! ### The negative binomial coefficients -/

/-- The coefficient in the pmf is `(r)ₙ / n!`, where `(r)ₙ` is the rising factorial (DLMF 1.2.6). -/
lemma choose_eq (r : ℝ) (n : ℕ) :
    Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r / n.factorial := by
  rw [← Ring.multichoose_eq, eq_div_iff (by positivity), mul_comm, ← nsmul_eq_mul,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]

/-- The coefficient in the pmf is non-negative. -/
lemma choose_nonneg {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 ≤ Ring.choose (r + n - 1) n := by
  rw [choose_eq]
  exact div_nonneg (ascPochhammer_pos n r hr).le (by positivity)

/-- The identity `(r)ᵢ₊w = (r)w (r + w)ᵢ`, written for the pmf's coefficients. Used for thinning. -/
lemma choose_mul_choose (r : ℝ) (w i : ℕ) :
    Ring.choose (r + (i + w : ℕ) - 1) (i + w) * ((i + w).choose w : ℝ) =
      Ring.choose (r + w - 1) w * Ring.choose (r + w + i - 1) i := by
  have h := congrArg (Polynomial.eval r) (ascPochhammer_mul ℝ w i)
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast] at h
  rw [choose_eq, choose_eq, choose_eq, add_comm i w, ← h, Nat.cast_add_choose]
  field_simp

/-- The binomial series `∑ (r)ₙ / n! xⁿ = (1 - x)⁻ʳ` for `|x| < 1` (DLMF 4.6.7). -/
lemma hasSum_choose {x : ℝ} (hx : |x| < 1) (r : ℝ) :
    HasSum (fun n : ℕ ↦ Ring.choose (r + n - 1) n * x ^ n) (1 / (1 - x) ^ r) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero r).hasSum (y := x)
    (by simpa [enorm_eq_nnnorm, ← NNReal.coe_lt_one] using hx)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h

/-- The pmf is non-negative. -/
lemma nbPMF_nonneg {r : ℝ} (hr : 0 < r) (p : I) (n : ℕ) : 0 ≤ nbPMF r p n :=
  mul_nonneg (mul_nonneg (choose_nonneg hr n) (Real.rpow_nonneg p.2.1 r))
    (pow_nonneg (sub_nonneg.2 p.2.2) n)

/-- The pmf sums to 1. -/
lemma hasSum_nbPMF (r : ℝ) {p : I} (hp : 0 < p) : HasSum (nbPMF r p) 1 := by
  have hp' : (0 : ℝ) < p := hp
  have h := (hasSum_choose (x := 1 - p) (by rw [abs_lt]; constructor <;> linarith [p.2.2]) r
    ).mul_left ((p : ℝ) ^ r)
  rw [sub_sub_cancel, mul_one_div_cancel (Real.rpow_pos_of_pos hp' r).ne'] at h
  exact h.congr_fun fun n ↦ by simp only [nbPMF]; ring

/-- The distribution `negBinomial r p` gives `{n}` the probability `nbPMF r p n`. -/
lemma negBinomial_real_singleton {r : ℝ} (hr : 0 < r) (p : I) (n : ℕ) :
    (negBinomial r p).real {n} = nbPMF r p n := by
  rw [measureReal_def, negBinomial, Measure.sum_smul_dirac_singleton,
    ENNReal.toReal_ofReal (nbPMF_nonneg hr p n)]

/-- `NB(r, p)` is a probability distribution, for every real `r > 0` and `0 < p ≤ 1`. -/
lemma isProbabilityMeasure_negBinomial {r : ℝ} (hr : 0 < r) {p : I} (hp : 0 < p) :
    IsProbabilityMeasure (negBinomial r p) :=
  (hasSum_nbPMF r hp).isProbabilityMeasure_sum_dirac (nbPMF_nonneg hr p)

/-! ### Bernoulli trials and thinning -/

/-- **Bernoulli-trial duality**, equality form: for integer `r = s + 1`, exactly `n` failures before
the `r`-th success means `n` failures in the first `n + s` trials, then a success. -/
lemma nbPMF_eq_binomialPMF (s : ℕ) (p : ℝ) (n : ℕ) :
    nbPMF (s + 1 : ℕ) p n = p * binomialPMF (n + s) (1 - p) n := by
  have h : ((s + 1 : ℕ) : ℝ) + n - 1 = ((n + s : ℕ) : ℝ) := by push_cast; ring
  rw [nbPMF, h, Ring.choose_natCast, Real.rpow_natCast, binomialPMF, sub_sub_cancel,
    Nat.add_sub_cancel_left]
  ring

/-- **Bernoulli-trial duality**, tail form: for integer `r = s + 1`, at least `n` failures before
the `r`-th success means at least `n` failures in the first `n + s` trials. Both sides are the
incomplete beta function `I₁₋ₚ(n, r)`: compare DLMF 8.17.5 and 8.17.24. -/
lemma one_sub_sum_nbPMF (s : ℕ) (p : ℝ) (n : ℕ) :
    1 - ∑ i ∈ range n, nbPMF (s + 1 : ℕ) p i = binomialSurvival (n + s) (1 - p) n := by
  induction n with
  | zero => simp [binomialSurvival_zero]
  | succ n ih =>
    rw [sum_range_succ, ← sub_sub, ih, nbPMF_eq_binomialPMF, add_right_comm, binomialSurvival_succ,
      sub_sub_cancel]
    linear_combination p * binomialSurvival_sub (n + s) (1 - p) n

/-- **Bernoulli thinning**: if each of `NB(r, p)` items is kept independently with probability `a`,
the number kept is `NB(r, modified p a)`. The sum is over the original number of items `m`. -/
lemma hasSum_thinning (r : ℝ) {p a : I} (hp : 0 < p) (w : ℕ) :
    HasSum (fun m ↦ nbPMF r p m * binomialPMF m a w) (nbPMF r (modified p a) w) := by
  have hp' : (0 : ℝ) < p := hp
  have hp1 := p.2.2
  have ha0 := a.2.1
  have ha1 := a.2.2
  set x : ℝ := (1 - p) * (1 - a) with hx
  have hx0 : 0 ≤ x := mul_nonneg (by linarith) (by linarith)
  have hx1 : x < 1 := by nlinarith
  have hpos : 0 < 1 - x := by linarith
  have key := (hasSum_choose (abs_lt.2 ⟨by linarith, hx1⟩) (r + w)).mul_left
    (Ring.choose (r + w - 1) w * (p : ℝ) ^ r * ((1 - p) * a) ^ w)
  rw [← hasSum_nat_add_iff' w, sum_eq_zero fun i hi ↦ by
    rw [binomialPMF_eq_zero (mem_range.1 hi), mul_zero], sub_zero]
  have h1 : 1 - (p : ℝ) / (1 - x) = (1 - p) * a / (1 - x) := by
    field_simp
    rw [hx]; ring
  have hv : nbPMF r (modified p a) w =
      Ring.choose (r + w - 1) w * (p : ℝ) ^ r * ((1 - p) * a) ^ w * (1 / (1 - x) ^ (r + w)) := by
    simp only [nbPMF, modified]
    rw [← hx, h1, Real.div_rpow hp'.le hpos.le, div_pow, Real.rpow_add hpos, Real.rpow_natCast]
    field_simp
  rw [hv]
  refine key.congr_fun fun i ↦ ?_
  have h := choose_mul_choose r w i
  simp only [nbPMF, binomialPMF, Nat.add_sub_cancel]
  rw [hx, mul_pow, mul_pow, pow_add]
  linear_combination ((p : ℝ) ^ r * (1 - p) ^ i * (1 - p) ^ w * (a : ℝ) ^ w * (1 - a) ^ i) * h

/-! ### Tail probabilities -/

/-- The cdf `P(N ≤ n)` is a sum of pmf values. -/
lemma negBinomial_real_Iic {r : ℝ} (hr : 0 < r) {p : I} (hp : 0 < p) (n : ℕ) :
    (negBinomial r p).real (Set.Iic n) = ∑ i ∈ range (n + 1), nbPMF r p i := by
  have := isProbabilityMeasure_negBinomial hr hp
  have h : Set.Iic n = (range (n + 1) : Set ℕ) := by ext; simp
  rw [h, ← sum_measureReal_singleton]
  exact sum_congr rfl fun i _ ↦ negBinomial_real_singleton hr p i

/-- For integer `r = s + 1`, the survival function `P(N ≥ n)` is a binomial survival function. -/
lemma negBinomial_real_Ici (s : ℕ) {p : I} (hp : 0 < p) (n : ℕ) :
    (negBinomial (s + 1 : ℕ) p).real (Set.Ici n) = binomialSurvival (n + s) (1 - p) n := by
  have hr : (0 : ℝ) < (s + 1 : ℕ) := by positivity
  have := isProbabilityMeasure_negBinomial hr hp
  rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, ← coe_range,
    ← sum_measureReal_singleton, ← one_sub_sum_nbPMF]
  simp only [negBinomial_real_singleton hr]

end NBDifference
