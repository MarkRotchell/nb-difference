import NBDifference.ClosedForm

/-!
# The survival function as an Appell `F₁`

For all real `r₁, r₂ > 0`, the survival function of `Y - Z` is a negative binomial probability times
one value of Appell's first hypergeometric function.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ProbabilityTheory

namespace NBDifference

/-- The rising factorial `(a)ₙ = a (a + 1) ⋯ (a + n - 1)`, also called the Pochhammer symbol
(DLMF 5.2(iii)). -/
noncomputable def poch (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval a

/-- The `(m, n)` term of Appell's `F₁`. -/
noncomputable def appellTerm (a b b' c x y : ℝ) (i : ℕ × ℕ) : ℝ :=
  poch a (i.1 + i.2) * poch b i.1 * poch b' i.2 /
    (poch c (i.1 + i.2) * i.1.factorial * i.2.factorial) * x ^ i.1 * y ^ i.2

/-- **Appell's first hypergeometric function** `F₁(a; b, b'; c; x, y)` (DLMF 16.13.1). -/
noncomputable def appellF1 (a b b' c x y : ℝ) : ℝ := ∑' i : ℕ × ℕ, appellTerm a b b' c x y i

/-- Splitting a rising factorial: `(a)ₘ₊ₙ = (a)ₘ (a + m)ₙ`. -/
lemma poch_add (a : ℝ) (m n : ℕ) : poch a (m + n) = poch a m * poch (a + m) n := by
  have h := congrArg (Polynomial.eval a) (ascPochhammer_mul ℝ m n)
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast] at h
  exact h.symm

/-- `(1)ₙ = n!`. -/
lemma poch_one (n : ℕ) : poch 1 n = n.factorial := ascPochhammer_eval_one ℝ n

/-- `(a)ₙ` is positive when `a` is. -/
lemma poch_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < poch a n := ascPochhammer_pos n a ha

/-- The negative binomial pmf in terms of the rising factorial. -/
lemma nbPMF_eq_poch (r p : ℝ) (n : ℕ) :
    nbPMF r p n = poch r n / n.factorial * p ^ r * (1 - p) ^ n := by
  rw [nbPMF, choose_eq, poch]

/-- Factoring `P(Y = k)` out of `P(Y = k + i)`. -/
lemma nbPMF_add (r p : ℝ) (k i : ℕ) :
    nbPMF r p (k + i) = nbPMF r p k * (poch (r + k) i / poch (k + 1) i * (1 - p) ^ i) := by
  have h := poch_add 1 k i
  rw [poch_one, poch_one, add_comm (1 : ℝ)] at h
  have h0 := (poch_pos (show (0 : ℝ) < k + 1 by positivity) i).ne'
  rw [nbPMF_eq_poch, nbPMF_eq_poch, h, poch_add, pow_add]
  field_simp

/-- The survival function `P(N ≥ n)` is the sum of the pmf from `n` onwards. -/
lemma hasSum_nbPMF_tail {r : ℝ} (hr : 0 < r) {p : I} (hp : 0 < p) (n : ℕ) :
    HasSum (fun m ↦ nbPMF r p (m + n)) ((negBinomial r p).real (Set.Ici n)) := by
  have := isProbabilityMeasure_negBinomial hr hp
  rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, ← coe_range,
    ← sum_measureReal_singleton]
  simp only [negBinomial_real_singleton hr]
  exact (hasSum_nat_add_iff' n).2 (hasSum_nbPMF r hp)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y Z : Ω → ℕ}
variable {r₁ r₂ : ℝ} {p₁ p₂ : I}

/-- The double series converges absolutely, to the survival function. -/
theorem hasSum_survival_appell (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial r₁ p₁) P) (hZ : HasLaw Z (negBinomial r₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℕ) :
    HasSum (fun i ↦ (p₂ : ℝ) ^ r₂ * nbPMF r₁ p₁ k *
        appellTerm (r₁ + k) 1 r₂ (k + 1) (1 - p₁) ((1 - p₁) * (1 - p₂)) i)
      (P.real {ω | (k : ℤ) ≤ (Y ω : ℤ) - Z ω}) := by
  have hconv := survival_convolution_nat hr₁ hr₂ hp₁ hp₂ hY hZ h k
  simp only [negBinomial_real_singleton hr₂] at hconv
  set g : ℕ × ℕ → ℝ := fun i ↦ nbPMF r₂ p₂ i.1 * nbPMF r₁ p₁ (i.2 + (k + i.1)) with hg
  have hfib : ∀ n, HasSum (fun m ↦ g (n, m))
      (nbPMF r₂ p₂ n * (negBinomial r₁ p₁).real (Set.Ici (k + n))) := fun n ↦
    (hasSum_nbPMF_tail hr₁ hp₁ (k + n)).mul_left _
  have hsum : Summable g := by
    refine (summable_prod_of_nonneg fun i ↦
      mul_nonneg (nbPMF_nonneg hr₂ p₂ _) (nbPMF_nonneg hr₁ p₁ _)).2
        ⟨fun n ↦ (hfib n).summable, ?_⟩
    exact hconv.summable.congr fun n ↦ (hfib n).tsum_eq.symm
  have htot : HasSum g (P.real {ω | (k : ℤ) ≤ (Y ω : ℤ) - Z ω}) := by
    rw [hconv.unique (hsum.hasSum.prod_fiberwise hfib)]
    exact hsum.hasSum
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 htot).congr_fun fun i ↦ ?_
  obtain ⟨m, n⟩ := i
  have h0 := (poch_pos (show (0 : ℝ) < k + 1 by positivity) (m + n)).ne'
  simp only [hg, Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, appellTerm]
  rw [show m + (k + n) = k + (m + n) by ring, nbPMF_add, nbPMF_eq_poch r₂, poch_one, mul_pow,
    pow_add]
  field_simp

/-- **Appell form of the survival function**, for all real `r₁, r₂ > 0`. -/
theorem survival_appell (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial r₁ p₁) P) (hZ : HasLaw Z (negBinomial r₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℕ) :
    P.real {ω | (k : ℤ) ≤ (Y ω : ℤ) - Z ω} =
      p₂ ^ r₂ * (negBinomial r₁ p₁).real {k} *
        appellF1 (r₁ + k) 1 r₂ (k + 1) (1 - p₁) ((1 - p₁) * (1 - p₂)) := by
  rw [negBinomial_real_singleton hr₁, appellF1, ← tsum_mul_left]
  exact (hasSum_survival_appell hr₁ hr₂ hp₁ hp₂ hY hZ h k).tsum_eq.symm

end NBDifference
