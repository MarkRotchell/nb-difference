import NBDifference.Independence
import NBDifference.NegativeBinomial

/-!
# Closed forms when a dispersion parameter is an integer

Throughout, `Y ~ NB(r₁, p₁)` and `Z ~ NB(r₂, p₂)` are independent. An integer dispersion parameter
is written `n₁` or `n₂`; the other one is an arbitrary positive real.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ProbabilityTheory

namespace NBDifference

/-! ### Steps of the proof -/

/-- **Block decomposition.** Anything obeying the one-trial recursion for `n + m` trials can be
computed from the first `n` trials and the number `w` of successes in the remaining `m`. -/
lemma block_split {p : ℝ} {H : ℕ → ℕ → ℝ}
    (hH : ∀ n k, H (n + 1) (k + 1) = p * H n (k + 1) + (1 - p) * H n k) (n m k : ℕ) :
    H (n + m) (k + m) = ∑ w ∈ range (m + 1), binomialPMF m p w * H n (k + w) := by
  induction m generalizing k with
  | zero => simp [binomialPMF]
  | succ m ih =>
    have h := ih (k + 1)
    rw [show k + 1 + m = k + m + 1 by ring] at h
    rw [sum_binomialPMF_succ, ← add_assoc, ← add_assoc, hH, ih k, h, add_comm]
    simp only [add_assoc, add_comm 1]

/-- The common core of the closed forms: the infinite sum over the values `m` of `Z` becomes a
finite sum over `j`, the number of successes in the last `m` trials. `H` stands for either the binomial pmf
or the binomial survival function, which obey the same one-trial recursion. -/
lemma hasSum_core (r : ℝ) {p a : I} (hp : 0 < p) {H : ℕ → ℕ → ℝ}
    (hH : ∀ n k, H (n + 1) (k + 1) = a * H n (k + 1) + (1 - a) * H n k)
    (h0 : ∀ n k, n < k → H n k = 0) (s k : ℕ) :
    HasSum (fun m ↦ nbPMF r p m * H (k + m + s) (k + m))
      (∑ j ∈ range (s + 1), nbPMF r (modified p a) j * H (k + s) (k + j)) := by
  have h : ∀ m, nbPMF r p m * H (k + m + s) (k + m) =
      ∑ j ∈ range (s + 1), nbPMF r p m * binomialPMF m a j * H (k + s) (k + j) := by
    intro m
    rw [show k + m + s = k + s + m by ring, block_split hH, mul_sum]
    simp only [mul_assoc]
    rcases le_total m s with hms | hms
    · refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj ↦ ?_
      rw [binomialPMF_eq_zero (by simpa using hj)]; ring
    · refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hj ↦ ?_).symm
      rw [h0 _ _ (by have := mem_range.not.1 hj; omega)]; ring
  simp only [h]
  exact hasSum_sum fun j _ ↦ (hasSum_thinning r hp j).mul_right _

/-- Summation by parts, relating the two forms of the survival function. -/
lemma sum_mul_tail (f T : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ range t, f j * T j =
      ∑ j ∈ range t, (T j - T (j + 1)) * ∑ i ∈ range (j + 1), f i + T t * ∑ i ∈ range t, f i := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih, sum_range_succ _ t, sum_range_succ f t]; ring

/-! ### The closed forms -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y Z : Ω → ℕ}
variable {r₁ r₂ : ℝ} {n₁ n₂ : ℕ} {p₁ p₂ : I}

/-- **Convolution form** (real `r₁`, `r₂`), at every integer `k`. When `k + m ≤ 0` the factor
`P(Y ≥ k + m)` is `1`. -/
theorem survival_convolution (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial r₁ p₁) P) (hZ : HasLaw Z (negBinomial r₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℤ) :
    HasSum (fun m : ℕ ↦ (negBinomial r₂ p₂).real {m} *
        (negBinomial r₁ p₁).real {y : ℕ | k + m ≤ (y : ℤ)})
      (P.real {ω | k ≤ (Y ω : ℤ) - Z ω}) := by
  have := isProbabilityMeasure_negBinomial hr₁ hp₁
  have := isProbabilityMeasure_negBinomial hr₂ hp₂
  convert hasSum_of_indep hY hZ h (fun m ↦ {y : ℕ | k + m ≤ (y : ℤ)}) using 3
  ext ω
  simp only [Set.mem_ofPred_eq]
  omega

/-- The convolution form at `k ≥ 0`, where the tail of `Y` is `P(Y ≥ k + m)` for `k + m : ℕ`. -/
lemma survival_convolution_nat (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial r₁ p₁) P) (hZ : HasLaw Z (negBinomial r₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℕ) :
    HasSum (fun m ↦ (negBinomial r₂ p₂).real {m} * (negBinomial r₁ p₁).real (Set.Ici (k + m)))
      (P.real {ω | (k : ℤ) ≤ (Y ω : ℤ) - Z ω}) := by
  convert survival_convolution hr₁ hr₂ hp₁ hp₂ hY hZ h k using 4 with m
  ext y
  simp only [Set.mem_Ici, Set.mem_ofPred_eq]
  omega

/-- **Closed form for the survival function**, `r₁` a positive integer, `r₂` real. -/
theorem survival_closed_form (hn₁ : 0 < n₁) (hr₂ : 0 < r₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial n₁ p₁) P) (hZ : HasLaw Z (negBinomial r₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℕ) :
    P.real {ω | (k : ℤ) ≤ (Y ω : ℤ) - Z ω} =
      ∑ j ∈ range n₁, (negBinomial r₂ (modified p₂ p₁)).real {j} *
        Bin(k + n₁ - 1, σ p₁).real (Set.Ici (k + j)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hn₁
  rw [zero_add] at *
  have h1 := survival_convolution_nat (by positivity) hr₂ hp₁ hp₂ hY hZ h k
  have h2 := hasSum_core r₂ (p := p₂) (a := p₁) hp₂ (H := fun n k ↦ binomialSurvival n (1 - p₁) k)
    (fun n k ↦ by simpa using binomialSurvival_succ n (1 - p₁) k)
    (fun n k h ↦ binomialSurvival_eq_zero h _) s k
  simp only [negBinomial_real_singleton hr₂, negBinomial_real_Ici s hp₁] at h1
  simp only [negBinomial_real_singleton hr₂, binomial_real_Ici, unitInterval.coe_symm_eq,
    ← add_assoc, Nat.add_sub_cancel]
  exact h1.unique h2

/-- **Closed form for the survival function**, dual version. -/
theorem survival_closed_form' (hn₁ : 0 < n₁) (hr₂ : 0 < r₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial n₁ p₁) P) (hZ : HasLaw Z (negBinomial r₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℕ) :
    P.real {ω | (k : ℤ) ≤ (Y ω : ℤ) - Z ω} =
      ∑ j ∈ range n₁, Bin(k + n₁ - 1, σ p₁).real {k + j} *
        (negBinomial r₂ (modified p₂ p₁)).real (Set.Iic j) := by
  have hm : 0 < modified p₂ p₁ := modified_pos hp₂ p₁
  rw [survival_closed_form hn₁ hr₂ hp₁ hp₂ hY hZ h k, sum_mul_tail]
  simp only [binomial_real_Ici]
  rw [binomialSurvival_eq_zero (show k + n₁ - 1 < k + n₁ by omega), zero_mul, add_zero]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [binomialSurvival_sub _ _ (k + j), add_assoc, add_sub_cancel_right,
    negBinomial_real_Iic hr₂ hm,
    binomial_real_singleton, binomialPMF]
  simp only [negBinomial_real_singleton hr₂]

/-- **Closed form for the pmf**, `r₁` a positive integer, `r₂` real. -/
theorem pmf_closed_form (hn₁ : 0 < n₁) (hr₂ : 0 < r₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial n₁ p₁) P) (hZ : HasLaw Z (negBinomial r₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℕ) :
    P.real {ω | (Y ω : ℤ) - Z ω = k} =
      p₁ * ∑ j ∈ range n₁, (negBinomial r₂ (modified p₂ p₁)).real {j} *
        Bin(k + n₁ - 1, σ p₁).real {k + j} := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hn₁
  rw [zero_add] at *
  have hs : (0 : ℝ) < (s + 1 : ℕ) := by positivity
  have := isProbabilityMeasure_negBinomial hs hp₁
  have := isProbabilityMeasure_negBinomial hr₂ hp₂
  have h1 := hasSum_of_indep hY hZ h (fun m ↦ {k + m})
  have he : {ω | (Y ω : ℤ) - Z ω = k} = {ω | Y ω ∈ ({k + Z ω} : Set ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  have h2 := (hasSum_core r₂ (p := p₂) (a := p₁) hp₂ (H := fun n k ↦ binomialPMF n (1 - p₁) k)
    (fun n k ↦ by simpa using binomialPMF_succ n (1 - p₁) k)
    (fun n k h ↦ binomialPMF_eq_zero h _) s k).mul_left
    (p₁ : ℝ)
  simp only [negBinomial_real_singleton hr₂, negBinomial_real_singleton hs,
    nbPMF_eq_binomialPMF] at h1
  simp only [negBinomial_real_singleton hr₂, binomial_real_singleton, unitInterval.coe_symm_eq,
    ← add_assoc, Nat.add_sub_cancel]
  rw [he]
  exact h1.unique (h2.congr_fun fun m ↦ by ring)

/-- **Elementary closed form for the pmf**. -/
theorem pmf_elementary (hn₁ : 0 < n₁) (hr₂ : 0 < r₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial n₁ p₁) P) (hZ : HasLaw Z (negBinomial r₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℕ) {q₁ q₂ : ℝ} (hq₁ : q₁ = 1 - p₁) (hq₂ : q₂ = 1 - p₂) :
    P.real {ω | (Y ω : ℤ) - Z ω = k} =
      p₁ ^ n₁ * (p₂ : ℝ) ^ r₂ / (1 - q₁ * q₂) ^ r₂ * q₁ ^ k *
        ∑ j ∈ range n₁, Ring.choose (r₂ + j - 1) j * (k + n₁ - 1).choose (k + j) *
          (q₁ * q₂ / (1 - q₁ * q₂)) ^ j := by
  have hp₁' : (0 : ℝ) < p₁ := hp₁
  have hp₂' : (0 : ℝ) < p₂ := hp₂
  have hD : 0 < 1 - q₁ * q₂ := by
    rw [hq₁, hq₂]; nlinarith [p₁.2.2, p₂.2.2, mul_nonneg hp₁'.le (sub_nonneg.2 p₂.2.2)]
  have hm : ((modified p₂ p₁ : I) : ℝ) = p₂ / (1 - q₁ * q₂) := by
    rw [hq₁, hq₂, mul_comm]; rfl
  have hm' : 1 - (p₂ : ℝ) / (1 - q₁ * q₂) = p₁ * q₂ / (1 - q₁ * q₂) := by
    field_simp
    rw [hq₁, hq₂]; ring
  rw [pmf_closed_form hn₁ hr₂ hp₁ hp₂ hY hZ h k, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.1 hj
  have hpow : (p₁ : ℝ) ^ n₁ = p₁ * p₁ ^ j * p₁ ^ (k + n₁ - 1 - (k + j)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [negBinomial_real_singleton hr₂, binomial_real_singleton, nbPMF, hm, hm',
    unitInterval.coe_symm_eq, ← hq₁, show 1 - q₁ = p₁ by rw [hq₁]; ring,
    Real.div_rpow hp₂'.le hD.le, hpow, div_pow, div_pow, mul_pow, mul_pow, pow_add]
  ring

/-- **Closed form for the cdf at `-k ≤ 0`**, `r₂` a positive integer, `r₁` real. -/
theorem cdf_closed_form (hr₁ : 0 < r₁) (hn₂ : 0 < n₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial r₁ p₁) P) (hZ : HasLaw Z (negBinomial n₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℕ) :
    P.real {ω | (Y ω : ℤ) - Z ω ≤ -k} =
      ∑ j ∈ range n₂, (negBinomial r₁ (modified p₁ p₂)).real {j} *
        Bin(k + n₂ - 1, σ p₂).real (Set.Ici (k + j)) := by
  rw [← survival_closed_form hn₂ hr₁ hp₂ hp₁ hZ hY h.symm k]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  omega

/-- **Closed form for the pmf at `-k ≤ 0`**, `r₂` a positive integer, `r₁` real. -/
theorem pmf_closed_form_neg (hr₁ : 0 < r₁) (hn₂ : 0 < n₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial r₁ p₁) P) (hZ : HasLaw Z (negBinomial n₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℕ) :
    P.real {ω | (Y ω : ℤ) - Z ω = -k} =
      p₂ * ∑ j ∈ range n₂, (negBinomial r₁ (modified p₁ p₂)).real {j} *
        Bin(k + n₂ - 1, σ p₂).real {k + j} := by
  rw [← pmf_closed_form hn₂ hr₁ hp₂ hp₁ hZ hY h.symm k]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  omega

/-- **Closed form for the cdf at `-k ≤ 0`**, dual version. -/
theorem cdf_closed_form' (hr₁ : 0 < r₁) (hn₂ : 0 < n₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial r₁ p₁) P) (hZ : HasLaw Z (negBinomial n₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℕ) :
    P.real {ω | (Y ω : ℤ) - Z ω ≤ -k} =
      ∑ j ∈ range n₂, Bin(k + n₂ - 1, σ p₂).real {k + j} *
        (negBinomial r₁ (modified p₁ p₂)).real (Set.Iic j) := by
  rw [← survival_closed_form' hn₂ hr₁ hp₂ hp₁ hZ hY h.symm k]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  omega

/-- **Elementary closed form for the pmf at `-k ≤ 0`**. -/
theorem pmf_elementary_neg (hr₁ : 0 < r₁) (hn₂ : 0 < n₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial r₁ p₁) P) (hZ : HasLaw Z (negBinomial n₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℕ) {q₁ q₂ : ℝ} (hq₁ : q₁ = 1 - p₁) (hq₂ : q₂ = 1 - p₂) :
    P.real {ω | (Y ω : ℤ) - Z ω = -k} =
      (p₁ : ℝ) ^ r₁ * p₂ ^ n₂ / (1 - q₁ * q₂) ^ r₁ * q₂ ^ k *
        ∑ j ∈ range n₂, Ring.choose (r₁ + j - 1) j * (k + n₂ - 1).choose (k + j) *
          (q₁ * q₂ / (1 - q₁ * q₂)) ^ j := by
  rw [mul_comm ((p₁ : ℝ) ^ r₁), mul_comm q₁ q₂,
    ← pmf_elementary hn₂ hr₁ hp₂ hp₁ hZ hY h.symm k hq₂ hq₁]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  omega

/-- **The identity behind the closed forms**: the upper tail of `Y - Z` is that of a binomial minus
an independent negative binomial. The binomial depends on `k`. -/
theorem survival_eq_binomial_sub {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {U W : Ω' → ℕ} (hn₁ : 0 < n₁) (hr₂ : 0 < r₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial n₁ p₁) P) (hZ : HasLaw Z (negBinomial r₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℕ) (hU : HasLaw U Bin(k + n₁ - 1, σ p₁) P')
    (hW : HasLaw W (negBinomial r₂ (modified p₂ p₁)) P') (h' : U ⟂ᵢ[P'] W) :
    P.real {ω | (k : ℤ) ≤ (Y ω : ℤ) - Z ω} = P'.real {ω | (k : ℤ) ≤ (U ω : ℤ) - W ω} := by
  have := isProbabilityMeasure_negBinomial hr₂ (modified_pos hp₂ p₁)
  have h1 := hasSum_of_indep hU hW h' (fun m ↦ Set.Ici (k + m))
  have he : {ω | (k : ℤ) ≤ (U ω : ℤ) - W ω} = {ω | U ω ∈ Set.Ici (k + W ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    omega
  rw [survival_closed_form hn₁ hr₂ hp₁ hp₂ hY hZ h k, he]
  refine (hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_).unique h1
  rw [binomial_real_Ici, binomialSurvival_eq_zero (by have := mem_range.not.1 hm; omega), mul_zero]

end NBDifference
