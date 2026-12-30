import Mathlib

/-!
# Conditioning on an independent variable

The law of total probability for two independent variables with values in `ℕ`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NBDifference

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y Z : Ω → ℕ}

/-- Condition on the value of `Z`. -/
lemma hasSum_of_indep {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hY : HasLaw Y μ P) (hZ : HasLaw Z ν P) (h : Y ⟂ᵢ[P] Z) (S : ℕ → Set ℕ) :
    HasSum (fun m ↦ ν.real {m} * μ.real (S m)) (P.real {ω | Y ω ∈ S (Z ω)}) := by
  have := hY.isProbabilityMeasure
  have hlaw : P.map (fun ω ↦ (Z ω, Y ω)) = ν.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hY.aemeasurable).1 h.symm,
      hZ.map_eq, hY.map_eq]
  have hS : MeasurableSet {x : ℕ × ℕ | x.2 ∈ S x.1} := .of_discrete
  have key : P {ω | Y ω ∈ S (Z ω)} = ∑' m, μ (S m) * ν {m} := by
    rw [← lintegral_countable']
    calc P {ω | Y ω ∈ S (Z ω)} = P.map (fun ω ↦ (Z ω, Y ω)) {x | x.2 ∈ S x.1} :=
          (Measure.map_apply_of_aemeasurable (hZ.aemeasurable.prodMk hY.aemeasurable) hS).symm
      _ = ∫⁻ m, μ (S m) ∂ν := by rw [hlaw, Measure.prod_apply hS]; rfl
  have hfin : ∑' m, μ (S m) * ν {m} ≠ ⊤ := key ▸ measure_ne_top _ _
  have h' := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq fun m ↦ ENNReal.ne_top_of_tsum_ne_top hfin m, ← key] at h'
  simpa [measureReal_def, mul_comm] using h'

end NBDifference
