import NBDifference.Independence
import NBDifference.NegativeBinomial

/-!
# Recurrences for the pmf and the survival function

Both hold for all real `r₁, r₂ > 0` and at every integer `k`, positive or not. The proof is a
telescoping sum: the recurrence applied to the `m`-th term of the convolution is `T m - T (m + 1)`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped unitInterval ProbabilityTheory Topology

namespace NBDifference

/-- The ratio of consecutive pmf values: `(n + 1) P(N = n + 1) = (1 - p) (n + r) P(N = n)`. -/
lemma nbPMF_succ (r p : ℝ) (n : ℕ) :
    (n + 1) * nbPMF r p (n + 1) = (1 - p) * (n + r) * nbPMF r p n := by
  have h := ascPochhammer_succ_eval n r
  simp only [nbPMF, choose_eq]
  rw [h, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

/-- `m P(N = m)` tends to zero, so the telescoping sum leaves nothing behind at infinity. -/
lemma tendsto_mul_nbPMF (r : ℝ) {p : I} (hp : 0 < p) :
    Tendsto (fun m : ℕ ↦ m * nbPMF r p m) atTop (𝓝 0) := by
  have hp' : (0 : ℝ) < p := hp
  have h := (hasSum_nbPMF (r + 1) hp).summable.tendsto_atTop_zero.const_mul
    (Ring.choose (r + (1 : ℕ) - 1) 1 * (1 - p) / p)
  rw [mul_zero] at h
  refine (tendsto_add_atTop_iff_nat 1).1 (h.congr fun i ↦ ?_)
  have hc := choose_mul_choose r 1 i
  simp only [Nat.choose_one_right] at hc
  simp only [nbPMF]
  rw [Real.rpow_add_one hp'.ne', pow_succ]
  field_simp
  simp only [Nat.cast_one] at hc ⊢
  linear_combination (-(1 - (p : ℝ)) ^ i * (1 - p)) * hc

/-- The negative binomial pmf, extended by zero to the integers. -/
noncomputable def nbPMFInt (r p : ℝ) (n : ℤ) : ℝ := if 0 ≤ n then nbPMF r p n.toNat else 0

/-- `nbPMF_succ` at every integer, including negative ones, where both sides are zero. -/
lemma nbPMFInt_succ (r p : ℝ) (n : ℤ) :
    (n + 1) * nbPMFInt r p (n + 1) = (1 - p) * (n + r) * nbPMFInt r p n := by
  rcases lt_trichotomy n (-1) with h | rfl | h
  · simp [nbPMFInt, show ¬ 0 ≤ n by omega, show ¬ 0 ≤ n + 1 by omega]
  · simp [nbPMFInt]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    have := nbPMF_succ r p m
    simpa [nbPMFInt, show (0 : ℤ) ≤ m + 1 by omega, Int.toNat_natCast_add_one] using this

/-- The extended pmf lies between -1 and 1. -/
lemma nbPMFInt_mem {r : ℝ} (hr : 0 < r) {p : I} (hp : 0 < p) (n : ℤ) :
    |nbPMFInt r p n| ≤ 1 := by
  unfold nbPMFInt
  split_ifs
  · rw [abs_of_nonneg (nbPMF_nonneg hr p _)]
    exact le_hasSum (hasSum_nbPMF r hp) _ fun j _ ↦ nbPMF_nonneg hr p j
  · simp

/-- The extended pmf is `P(N = n)` for any integer `n`. -/
lemma negBinomial_real_int {r : ℝ} (hr : 0 < r) (p : I) (n : ℤ) :
    (negBinomial r p).real {y : ℕ | (y : ℤ) = n} = nbPMFInt r p n := by
  unfold nbPMFInt
  split_ifs with h
  · rw [← negBinomial_real_singleton hr]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  · rw [show {y : ℕ | (y : ℤ) = n} = ∅ by ext y; simp; omega, measureReal_empty]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y Z : Ω → ℕ}
variable {r₁ r₂ : ℝ} {p₁ p₂ : I}

/-- The convolution form of the pmf, at any integer `k`. -/
lemma hasSum_pmf (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial r₁ p₁) P) (hZ : HasLaw Z (negBinomial r₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) (k : ℤ) :
    HasSum (fun m : ℕ ↦ nbPMF r₂ p₂ m * nbPMFInt r₁ p₁ (k + m))
      (P.real {ω | (Y ω : ℤ) - Z ω = k}) := by
  have := isProbabilityMeasure_negBinomial hr₁ hp₁
  have := isProbabilityMeasure_negBinomial hr₂ hp₂
  have h1 := hasSum_of_indep hY hZ h (fun m ↦ {y : ℕ | (y : ℤ) = k + m})
  simp only [negBinomial_real_int hr₁, negBinomial_real_singleton hr₂] at h1
  convert h1 using 3
  ext ω
  simp only [Set.mem_ofPred_eq]
  omega

/-- **Three-term recurrence for the pmf**, at every integer `k`. -/
theorem pmf_recurrence (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial r₁ p₁) P) (hZ : HasLaw Z (negBinomial r₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) {f : ℤ → ℝ} (hf : ∀ k, f k = P.real {ω | (Y ω : ℤ) - Z ω = k})
    {q₁ q₂ : ℝ} (hq₁ : q₁ = 1 - p₁) (hq₂ : q₂ = 1 - p₂) (k : ℤ) :
    q₂ * (k + 1 - r₂) * f (k + 1) - ((1 + q₁ * q₂) * k + q₁ * q₂ * (r₁ - r₂)) * f k +
      q₁ * (k + r₁ - 1) * f (k - 1) = 0 := by
  have hs : ∀ k, HasSum (fun m : ℕ ↦ nbPMF r₂ p₂ m * nbPMFInt r₁ p₁ (k + m)) (f k) := fun k ↦
    hf k ▸ hasSum_pmf hr₁ hr₂ hp₁ hp₂ hY hZ h k
  set a := nbPMFInt r₁ p₁
  set b := nbPMF r₂ p₂
  set T : ℕ → ℝ := fun m ↦ m * b m * (a (k + m) - q₁ * a (k + m - 1)) with hT
  have hsum := (((hs (k + 1)).mul_left (q₂ * (k + 1 - r₂))).sub
    ((hs k).mul_left ((1 + q₁ * q₂) * k + q₁ * q₂ * (r₁ - r₂)))).add
      ((hs (k - 1)).mul_left (q₁ * (k + r₁ - 1)))
  have hterm : ∀ m : ℕ, q₂ * (k + 1 - r₂) * (b m * a (k + 1 + m)) -
      ((1 + q₁ * q₂) * k + q₁ * q₂ * (r₁ - r₂)) * (b m * a (k + m)) +
        q₁ * (k + r₁ - 1) * (b m * a (k - 1 + m)) = T m - T (m + 1) := by
    intro m
    have h1 := nbPMFInt_succ r₁ p₁ (k + m)
    have h2 := nbPMFInt_succ r₁ p₁ (k + m - 1)
    have h3 := nbPMF_succ r₂ p₂ m
    rw [← hq₁] at h1 h2
    rw [← hq₂] at h3
    rw [sub_add_cancel] at h2
    simp only [hT]
    rw [show k + 1 + (m : ℤ) = k + m + 1 by ring, show k - 1 + (m : ℤ) = k + m - 1 by ring,
      show k + ((m + 1 : ℕ) : ℤ) = k + m + 1 by push_cast; ring, add_sub_cancel_right]
    push_cast at h1 h2 ⊢
    linear_combination (q₂ * b m) * h1 - b m * h2 + (a (k + m + 1) - q₁ * a (k + m)) * h3
  simp only [hterm] at hsum
  have hlim : Tendsto T atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m : ℕ ↦ m * b m * (1 + |q₁|)) (fun m ↦ ?_)
      (by simpa using (tendsto_mul_nbPMF r₂ hp₂).mul_const (1 + |q₁|))
    have hb : 0 ≤ (m : ℝ) * b m := mul_nonneg m.cast_nonneg (nbPMF_nonneg hr₂ p₂ m)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hb
    rw [abs_mul]
    exact add_le_add (nbPMFInt_mem hr₁ hp₁ _)
      (mul_le_of_le_one_right (abs_nonneg _) (nbPMFInt_mem hr₁ hp₁ _))
  refine tendsto_nhds_unique hsum.tendsto_sum_nat ?_
  simp only [sum_range_sub']
  simpa [hT] using hlim.const_sub (T 0)

/-- **Four-term recurrence for the survival function**, at every integer `k`. -/
theorem survival_recurrence (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial r₁ p₁) P) (hZ : HasLaw Z (negBinomial r₂ p₂) P)
    (h : Y ⟂ᵢ[P] Z) {S : ℤ → ℝ} (hS : ∀ k, S k = P.real {ω | k ≤ (Y ω : ℤ) - Z ω})
    {q₁ q₂ : ℝ} (hq₁ : q₁ = 1 - p₁) (hq₂ : q₂ = 1 - p₂) (k : ℤ) {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ = q₁ * (k + r₁ - 1)) (ht₂ : t₂ = q₂ * (k + 1 - r₂))
    (ht₃ : t₃ = (1 + q₁ * q₂) * k + q₁ * q₂ * (r₁ - r₂)) :
    t₁ * S (k - 1) - (t₁ + t₃) * S k + (t₂ + t₃) * S (k + 1) - t₂ * S (k + 2) = 0 := by
  have := isProbabilityMeasure_negBinomial hr₁ hp₁
  have := hY.isProbabilityMeasure
  have hmeas : AEMeasurable (fun ω ↦ (Y ω : ℤ) - Z ω) P :=
    (measurable_of_countable (Nat.cast : ℕ → ℤ)).comp_aemeasurable hY.aemeasurable |>.sub
      ((measurable_of_countable (Nat.cast : ℕ → ℤ)).comp_aemeasurable hZ.aemeasurable)
  have hf : ∀ k, S k - S (k + 1) = P.real {ω | (Y ω : ℤ) - Z ω = k} := by
    intro k
    have hu : {ω | k ≤ (Y ω : ℤ) - Z ω} =
        {ω | (Y ω : ℤ) - Z ω = k} ∪ {ω | k + 1 ≤ (Y ω : ℤ) - Z ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      omega
    have hd : Disjoint {ω | (Y ω : ℤ) - Z ω = k} {ω | k + 1 ≤ (Y ω : ℤ) - Z ω} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      omega
    have hm : NullMeasurableSet {ω | k + 1 ≤ (Y ω : ℤ) - Z ω} P :=
      hmeas.nullMeasurableSet_preimage (measurableSet_Ici (a := k + 1))
    rw [hS, hS, hu, measureReal_union₀ hm hd.aedisjoint]
    ring
  have hr := pmf_recurrence hr₁ hr₂ hp₁ hp₂ hY hZ h hf hq₁ hq₂ k
  rw [sub_add_cancel, show k + 1 + 1 = k + 2 by ring] at hr
  rw [ht₁, ht₂, ht₃]
  linear_combination hr

end NBDifference
