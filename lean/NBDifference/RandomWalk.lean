import NBDifference.NegativeBinomial

/-!
# Generating functions for the equal-`r` case

Tools for `LazyWalk.lean`, which proves that for `r₁ = r₂ = r` an integer, `Y - Z` has the law of a
lazy walk stopped at its `r`-th rest. They are: the generating function of `NB(r, p)`, the
exponential integral of `Y - Z`, its factorisation (`genFun_mul`), and the fact that exponential
integrals finite near `0` determine the law of an integer random variable.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped unitInterval ProbabilityTheory Topology ENNReal

namespace NBDifference

/-- The probability generating function of `NB(r, p)` at `s ≥ 0`, possibly infinite. -/
noncomputable def genFun (r p s : ℝ) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (nbPMF r p n) * ENNReal.ofReal s ^ n

/-- The negative binomial generating function: `∑ P(N = n) sⁿ = (p / (1 - (1 - p) s))ʳ` while
`(1 - p) s < 1`. -/
lemma hasSum_genFun (r : ℝ) {p : I} (hp : 0 < p) {s : ℝ} (hs : 0 ≤ s) (h : (1 - p) * s < 1) :
    HasSum (fun n ↦ nbPMF r p n * s ^ n) ((p / (1 - (1 - p) * s)) ^ r) := by
  have hp' : (0 : ℝ) < p := hp
  have h0 : 0 ≤ (1 - (p : ℝ)) * s := mul_nonneg (sub_nonneg.2 p.2.2) hs
  have key := (hasSum_choose (abs_lt.2 ⟨by linarith, h⟩) r).mul_left ((p : ℝ) ^ r)
  rw [mul_one_div, ← Real.div_rpow hp'.le (by linarith)] at key
  exact key.congr_fun fun n ↦ by simp only [nbPMF]; rw [mul_pow]; ring

/-- The value of `genFun` where the series converges. -/
lemma genFun_of_lt {r : ℝ} (hr : 0 < r) {p : I} (hp : 0 < p) {s : ℝ} (hs : 0 ≤ s)
    (h : (1 - p) * s < 1) : genFun r p s = ENNReal.ofReal ((p / (1 - (1 - p) * s)) ^ r) := by
  have key := hasSum_genFun r hp hs h
  rw [← key.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (nbPMF_nonneg hr p n) (pow_nonneg hs n)) key.summable, genFun]
  simp only [ENNReal.ofReal_mul (nbPMF_nonneg hr p _), ENNReal.ofReal_pow hs]

/-- `genFun` is infinite when `(1 - p) s ≥ 1`. -/
lemma genFun_of_ge {r : ℝ} (hr : 0 < r) {p : I} (hp : 0 < p) {s : ℝ} (hs : 0 ≤ s)
    (h : 1 ≤ (1 - p) * s) : genFun r p s = ⊤ := by
  have hp' : (0 : ℝ) < p := hp
  have hq : (0 : ℝ) < 1 - p := by
    rcases (sub_nonneg.2 p.2.2).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; linarith
  by_contra hne
  have hsum : Summable fun n ↦ nbPMF r p n * s ^ n := by
    refine (ENNReal.summable_toReal hne).congr fun n ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (nbPMF_nonneg hr p n), ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hs]
  obtain ⟨y, hy, hyp⟩ := ((tendsto_rpow_atTop hr).eventually_gt_atTop
    (∑' n, nbPMF r p n * s ^ n) |>.and (eventually_gt_atTop (p : ℝ))).exists
  have hy0 : 0 < y := hp'.trans hyp
  set s' := (1 - p / y) / (1 - (p : ℝ)) with hs'
  have hmul : (1 - (p : ℝ)) * s' = 1 - p / y := by rw [hs']; field_simp
  have hpy : 0 < (p : ℝ) / y := div_pos hp' hy0
  have hs0 : 0 ≤ s' := div_nonneg (by rw [sub_nonneg, div_le_one hy0]; exact hyp.le) hq.le
  have hle : s' ≤ s := by
    rw [hs', div_le_iff₀ hq]; linarith
  have key := hasSum_genFun r hp hs0 (by rw [hmul]; linarith)
  rw [hmul, sub_sub_cancel, div_div_cancel₀ hp'.ne'] at key
  exact hy.not_ge (hasSum_le (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hle n)
    (nbPMF_nonneg hr p n)) key hsum.hasSum)

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
variable {P : Measure Ω} {P' : Measure Ω'} {Y Z : Ω → ℕ}
variable {r : ℝ} {p₁ p₂ c u : I}

/-- `P(N = n)`, as a value in `[0, ∞]`. -/
lemma negBinomial_singleton (r : ℝ) (p : I) (n : ℕ) :
    negBinomial r p {n} = ENNReal.ofReal (nbPMF r p n) := by
  rw [negBinomial, Measure.sum_smul_dirac_singleton]

/-- `E[s ^ Y]` is the generating function of `Y`. -/
lemma lintegral_pow (p : I) (hY : HasLaw Y (negBinomial r p) P) (s : ℝ) :
    ∫⁻ ω, ENNReal.ofReal s ^ Y ω ∂P = genFun r p s := by
  rw [hY.lintegral_comp (f := fun n ↦ ENNReal.ofReal s ^ n) (by fun_prop), lintegral_countable',
    genFun]
  simp only [negBinomial_singleton, mul_comm]

/-- `E[exp(t (Y - Z))]` is a product of two generating functions, because `Y` and `Z` are
independent. -/
lemma lintegral_exp_sub (hY : HasLaw Y (negBinomial r p₁) P) (hZ : HasLaw Z (negBinomial r p₂) P)
    (h : Y ⟂ᵢ[P] Z) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (((Y ω : ℤ) - Z ω : ℤ) : ℝ))) ∂P =
      genFun r p₁ (Real.exp t) * genFun r p₂ (Real.exp (-t)) := by
  have hm : ∀ s : ℝ, Measurable fun n : ℕ ↦ ENNReal.ofReal s ^ n := fun s ↦ .of_discrete
  have e := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    ((hm (Real.exp t)).comp_aemeasurable hY.aemeasurable)
    ((hm (Real.exp (-t))).comp_aemeasurable hZ.aemeasurable) (h.comp (hm _) (hm _))
  simp only [Function.comp_apply] at e
  rw [← lintegral_pow p₁ hY, ← lintegral_pow p₂ hZ, ← e]
  refine lintegral_congr fun ω ↦ ?_
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),
    ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  push_cast
  ring_nf

/-- The factorisation behind the lazy walk: with `c = p₁ p₂ / (1 + q₁ q₂)` and `u = q₁ / (q₁ + q₂)`,
the generating functions of `NB(r, p₁)` at `eᵗ` and `NB(r, p₂)` at `e⁻ᵗ` multiply to that of
`NB(r, c)` at `u eᵗ + (1 - u) e⁻ᵗ`, including where they are infinite. -/
lemma genFun_mul (hr : 0 < r) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hc : (c : ℝ) = p₁ * p₂ / (1 + (1 - p₁) * (1 - p₂)))
    (hu : (u : ℝ) * ((1 - p₁) + (1 - p₂)) = 1 - p₁) (t : ℝ) :
    genFun r p₁ (Real.exp t) * genFun r p₂ (Real.exp (-t)) =
      genFun r c (u * Real.exp t + (1 - u) * Real.exp (-t)) := by
  have hp₁' : (0 : ℝ) < p₁ := hp₁
  have hp₂' : (0 : ℝ) < p₂ := hp₂
  have hq₁ : (0 : ℝ) ≤ 1 - p₁ := sub_nonneg.2 p₁.2.2
  have hq₂ : (0 : ℝ) ≤ 1 - p₂ := sub_nonneg.2 p₂.2.2
  have hs := Real.exp_pos t
  have hs' := Real.exp_pos (-t)
  have hss : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hD : 0 < 1 + (1 - (p₁ : ℝ)) * (1 - p₂) := by positivity
  have hc0 : 0 < c := by
    rw [← Subtype.coe_lt_coe, hc]; exact div_pos (mul_pos hp₁' hp₂') hD
  have hG : 0 ≤ (u : ℝ) * Real.exp t + (1 - u) * Real.exp (-t) :=
    add_nonneg (mul_nonneg u.2.1 hs.le) (mul_nonneg (sub_nonneg.2 u.2.2) hs'.le)
  set A := (1 - (p₁ : ℝ)) * Real.exp t with hA
  set B := (1 - (p₂ : ℝ)) * Real.exp (-t) with hB
  have hA0 : 0 ≤ A := mul_nonneg hq₁ hs.le
  have hB0 : 0 ≤ B := mul_nonneg hq₂ hs'.le
  have hAB : A * B = (1 - p₁) * (1 - p₂) := by
    rw [hA, hB]; linear_combination (1 - (p₁ : ℝ)) * (1 - p₂) * hss
  have hAB1 : A * B < 1 := by rw [hAB]; nlinarith
  have key : 1 - (1 - (c : ℝ)) * (u * Real.exp t + (1 - u) * Real.exp (-t)) =
      (1 - A) * (1 - B) / (1 + (1 - p₁) * (1 - p₂)) := by
    rw [hc, eq_div_iff hD.ne']
    have e : (1 - (1 - (p₁ : ℝ) * p₂ / (1 + (1 - p₁) * (1 - p₂))) *
        (u * Real.exp t + (1 - u) * Real.exp (-t))) * (1 + (1 - p₁) * (1 - p₂)) =
        (1 + (1 - p₁) * (1 - p₂)) - (1 + (1 - (p₁ : ℝ)) * (1 - p₂) - p₁ * p₂) *
          (u * Real.exp t + (1 - u) * Real.exp (-t)) := by
      field_simp
    rw [e]
    have hAB' := hAB
    rw [hA, hB] at hAB' ⊢
    linear_combination (Real.exp (-t) - Real.exp t) * hu - hAB'
  have hne : ∀ {p : I} {s : ℝ}, 0 < p → 0 ≤ s → (1 - p) * s < 1 → genFun r p s ≠ 0 := by
    intro p s hp hs h
    have hp' : (0 : ℝ) < p := hp
    rw [genFun_of_lt hr hp hs h, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos (div_pos hp' (by linarith)) r
  rcases lt_or_ge A 1 with h1 | h1
  · rcases lt_or_ge B 1 with h2 | h2
    · have h3 : (1 - (c : ℝ)) * (u * Real.exp t + (1 - u) * Real.exp (-t)) < 1 := by
        have := div_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) hD
        linarith
      rw [genFun_of_lt hr hp₁ hs.le h1, genFun_of_lt hr hp₂ hs'.le h2, genFun_of_lt hr hc0 hG h3,
        key, ← hA, ← hB,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hp₁'.le (by linarith)) r),
        ← Real.mul_rpow (div_nonneg hp₁'.le (by linarith)) (div_nonneg hp₂'.le (by linarith)), hc]
      congr 2
      have := sub_pos.2 h1
      have := sub_pos.2 h2
      field_simp
    · have hA1 : A < 1 := h1
      rw [genFun_of_ge hr hp₂ hs'.le h2, ENNReal.mul_top (hne hp₁ hs.le h1), genFun_of_ge hr hc0 hG]
      have := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 h1).le (sub_nonpos.2 h2)) hD.le
      linarith
  · have h2 : B < 1 := by nlinarith
    rw [genFun_of_ge hr hp₁ hs.le h1, ENNReal.top_mul (hne hp₂ hs'.le h2), genFun_of_ge hr hc0 hG]
    have := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) (sub_pos.2 h2).le) hD.le
    linarith

/-- Two integer random variables with the same exponential integrals, finite near `0`, have the same
law. -/
lemma map_eq_of_lintegral_exp [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : Ω → ℤ}
    {X' : Ω' → ℤ} (hX : AEMeasurable X P) (hX' : AEMeasurable X' P')
    (h : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X' ω)) ∂P')
    (hfin : ∀ᶠ t in 𝓝 (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P ≠ ⊤) :
    P.map X = P'.map X' := by
  have hcast : Measurable ((↑) : ℤ → ℝ) := measurable_of_countable _
  have hXr : AEMeasurable (fun ω ↦ (X ω : ℝ)) P := hcast.comp_aemeasurable hX
  have hXr' : AEMeasurable (fun ω ↦ (X' ω : ℝ)) P' := hcast.comp_aemeasurable hX'
  have hmgf : mgf (fun ω ↦ (X ω : ℝ)) P = mgf (fun ω ↦ (X' ω : ℝ)) P' := by
    ext t
    rw [mgf, mgf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        (by fun_prop), integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        (by fun_prop), h]
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ (X ω : ℝ)) P) := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hfin] with t ht
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact ht.lt_top
  have hreal : P.map (fun ω ↦ (X ω : ℝ)) = P'.map (fun ω ↦ (X' ω : ℝ)) := by
    have := Measure.isProbabilityMeasure_map hXr
    have := Measure.isProbabilityMeasure_map hXr'
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have e := eqOn_complexMGF_of_mgf hmgf (x := t * Complex.I) (by simpa using h0)
    rwa [← complexMGF_id_mul_I, ← complexMGF_id_mul_I, complexMGF_id_map hXr,
      complexMGF_id_map hXr']
  refine Measure.ext_of_singleton fun k ↦ ?_
  have e := congrArg (fun m : Measure ℝ ↦ m {(k : ℝ)}) hreal
  simp only [Measure.map_apply_of_aemeasurable hXr (measurableSet_singleton _),
    Measure.map_apply_of_aemeasurable hXr' (measurableSet_singleton _)] at e
  rw [Measure.map_apply_of_aemeasurable hX (measurableSet_singleton _),
    Measure.map_apply_of_aemeasurable hX' (measurableSet_singleton _)]
  convert e using 2 <;> · ext; simp

/-- `E[exp(t (Y - Z))]` is finite for `t` near zero. -/
lemma eventually_lintegral_exp_sub_ne_top (hr : 0 < r) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hY : HasLaw Y (negBinomial r p₁) P) (hZ : HasLaw Z (negBinomial r p₂) P) (h : Y ⟂ᵢ[P] Z) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (((Y ω : ℤ) - Z ω : ℤ) : ℝ))) ∂P ≠ ⊤ := by
  have hp₁' : (0 : ℝ) < p₁ := hp₁
  have hp₂' : (0 : ℝ) < p₂ := hp₂
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (1 - (p₁ : ℝ)) * Real.exp t < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hp₁')
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), (1 - (p₂ : ℝ)) * Real.exp (-t) < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hp₂')
  filter_upwards [h1, h2] with t ht1 ht2
  have e := lintegral_exp_sub hY hZ h t
  rw [genFun_of_lt hr hp₁ (Real.exp_nonneg _) ht1,
    genFun_of_lt hr hp₂ (Real.exp_nonneg _) ht2] at e
  exact e ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

end NBDifference
