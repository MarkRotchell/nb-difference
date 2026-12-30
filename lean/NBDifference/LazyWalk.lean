import NBDifference.RandomWalk

/-!
# The equal-`r` case, `r` an integer, as a stopped lazy walk

A lazy walk on `ℤ` moves up with probability `b`, down with probability `a`, and rests with
probability `c = 1 - a - b`. Its displacement at the `r`-th rest has the NB-difference distribution
with `r₁ = r₂ = r`.

As in the paper, the proof computes the generating function of the displacement, which is
`(c / (1 - a s⁻¹ - b s))ʳ`, and factorises it (`genFun_mul`). The paper gets the `r`-th power by
cutting the walk into `r` independent stretches, each ending in a rest. Here it comes from summing
over the time `n` of the `r`-th rest and the times of the `r - 1` earlier ones.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped unitInterval ProbabilityTheory Topology ENNReal

namespace NBDifference

/-! ### The walk -/

/-- The law of one increment: `+1` with probability `b`, `-1` with probability `a`, otherwise
`0`. -/
noncomputable def lazyLaw (a b : ℝ) : Measure ℤ :=
  ENNReal.ofReal b • Measure.dirac 1 + ENNReal.ofReal a • Measure.dirac (-1) +
    ENNReal.ofReal (1 - a - b) • Measure.dirac 0

/-- The time of the `r`-th rest (increment `0`) of a walk with increments `x 0, x 1, …`. -/
noncomputable def restTime (x : ℕ → ℤ) (r : ℕ) : ℕ := Nat.nth (fun i ↦ x i = 0) (r - 1)

/-- The sum of the increments before the `r`-th rest. -/
noncomputable def displacement (x : ℕ → ℤ) (r : ℕ) : ℤ := ∑ i ∈ range (restTime x r), x i

/-- The `(j + 1)`-th rest is at time `n`: there are `j` rests before time `n`, and one at `n`. -/
def RestAt (x : ℕ → ℤ) (j n : ℕ) : Prop := Nat.count (fun i ↦ x i = 0) n = j ∧ x n = 0

/-- `RestAt` identifies the stopping time. -/
lemma RestAt.restTime_eq {x : ℕ → ℤ} {j n : ℕ} (h : RestAt x j n) : restTime x (j + 1) = n := by
  rw [restTime, Nat.add_sub_cancel, ← h.1]
  exact Nat.nth_count (p := fun i ↦ x i = 0) h.2

/-- If there is no `(j + 1)`-th rest, `restTime` is `0` by convention. This has probability zero. -/
lemma restTime_eq_zero {x : ℕ → ℤ} {j : ℕ} (h : ∀ n, ¬ RestAt x j n) : restTime x (j + 1) = 0 := by
  rw [restTime, Nat.add_sub_cancel]
  by_cases hf : ∀ hf : (Set.ofPred fun i ↦ x i = 0).Finite, j < #hf.toFinset
  · exact absurd ⟨Nat.count_nth hf, Nat.nth_mem j hf⟩ (h _)
  · push Not at hf
    obtain ⟨hf, hj⟩ := hf
    exact Nat.nth_of_card_le hf hj

/-! ### Summing over the times of the rests -/

/-- The factor for time `i`: the increment is a rest if `i ∈ S`, and otherwise it is a move, which
contributes `g`. -/
noncomputable def factor (g : ℤ → ℝ≥0∞) (S : Finset ℕ) (i : ℕ) (x : ℤ) : ℝ≥0∞ :=
  if i ∈ S then (if x = 0 then 1 else 0) else (if x = 0 then 0 else g x)

open Classical in
/-- A walk with `j` rests before time `n` has exactly one set `S` of rest times. -/
lemma sum_factor {g : ℤ → ℝ≥0∞} (hg : g 0 = 1) (x : ℕ → ℤ) (j n : ℕ) :
    ∑ S ∈ powersetCard j (range n), ∏ i ∈ range n, factor g S i (x i) =
      if Nat.count (fun i ↦ x i = 0) n = j then ∏ i ∈ range n, g (x i) else 0 := by
  set R := (range n).filter fun i ↦ x i = 0 with hR
  have hcard : Nat.count (fun i ↦ x i = 0) n = #R := Nat.count_eq_card_filter_range _ n
  have hzero : ∀ S ∈ powersetCard j (range n), S ≠ R → ∏ i ∈ range n, factor g S i (x i) = 0 := by
    intro S hS hne
    have hsub := (mem_powersetCard.1 hS).1
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ R) := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.ext hcon)
    have hin : i ∈ range n := by
      by_contra hin
      exact hi ⟨fun h ↦ absurd (hsub h) hin, fun h ↦ absurd (mem_filter.1 h).1 hin⟩
    refine prod_eq_zero hin ?_
    simp only [hR, mem_filter, hin, true_and] at hi
    by_cases h1 : i ∈ S <;> by_cases h2 : x i = 0 <;> simp_all [factor]
  have hone : ∏ i ∈ range n, factor g R i (x i) = ∏ i ∈ range n, g (x i) := by
    refine prod_congr rfl fun i hi ↦ ?_
    have hi' : i < n := mem_range.1 hi
    by_cases h : x i = 0 <;> simp [factor, hR, hi', h, hg]
  rw [hcard]
  split_ifs with h
  · rw [sum_eq_single_of_mem R (mem_powersetCard.2 ⟨filter_subset _ _, h⟩) hzero, hone]
  · exact sum_eq_zero fun S hS ↦ hzero S hS fun e ↦ h (e ▸ (mem_powersetCard.1 hS).2)

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
variable {P : Measure Ω} {P' : Measure Ω'} {Y Z : Ω → ℕ} {ξ : ℕ → Ω' → ℤ}
variable {p₁ p₂ : I} {a b : ℝ}

/-- The probability that one increment is a rest. -/
lemma lintegral_rest (a b : ℝ) :
    ∫⁻ x : ℤ, (if x = 0 then 1 else 0) ∂(lazyLaw a b) = ENNReal.ofReal (1 - a - b) := by
  rw [lazyLaw, lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    lintegral_dirac]
  simp

/-- The contribution of one increment that is a move. -/
lemma lintegral_move (a b : ℝ) (g : ℤ → ℝ≥0∞) :
    ∫⁻ x : ℤ, (if x = 0 then 0 else g x) ∂(lazyLaw a b) =
      ENNReal.ofReal b * g 1 + ENNReal.ofReal a * g (-1) := by
  rw [lazyLaw, lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    lintegral_dirac]
  simp

open Classical in
/-- The part of the generating function from walks whose `(j + 1)`-th rest is at time `n`. There are
`n.choose j` ways to place the earlier rests. -/
lemma lintegral_restAt (hξ : ∀ i, HasLaw (ξ i) (lazyLaw a b) P') (hξm : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ P') {g : ℤ → ℝ≥0∞} (hg : g 0 = 1) (j n : ℕ) :
    ∫⁻ ω, (if RestAt (fun i ↦ ξ i ω) j n then ∏ i ∈ range n, g (ξ i ω) else 0) ∂P' =
      n.choose j * ENNReal.ofReal (1 - a - b) ^ (j + 1) *
        (ENNReal.ofReal b * g 1 + ENNReal.ofReal a * g (-1)) ^ (n - j) := by
  set G := ENNReal.ofReal b * g 1 + ENNReal.ofReal a * g (-1) with hG
  set c := ENNReal.ofReal (1 - a - b) with hc
  have hm : ∀ S i, Measurable (factor g S i) := fun _ _ ↦ .of_discrete
  have hsplit : ∀ ω, (if RestAt (fun i ↦ ξ i ω) j n then ∏ i ∈ range n, g (ξ i ω) else 0) =
      ∑ S ∈ powersetCard j (range n), ∏ i ∈ range (n + 1), factor g (insert n S) i (ξ i ω) := by
    intro ω
    have h : ∀ S ∈ powersetCard j (range n),
        ∏ i ∈ range (n + 1), factor g (insert n S) i (ξ i ω) =
          (∏ i ∈ range n, factor g S i (ξ i ω)) * if ξ n ω = 0 then 1 else 0 := by
      intro S _
      rw [prod_range_succ]
      congr 1
      · refine prod_congr rfl fun i hi ↦ ?_
        have : i ≠ n := (mem_range.1 hi).ne
        simp [factor, this]
      · simp [factor]
    rw [sum_congr rfl h, ← sum_mul, sum_factor hg (fun i ↦ ξ i ω)]
    by_cases h1 : Nat.count (fun i ↦ ξ i ω = 0) n = j <;> by_cases h2 : ξ n ω = 0 <;>
      simp [RestAt, h1, h2]
  have hterm : ∀ S ∈ powersetCard j (range n),
      ∫⁻ ω, ∏ i ∈ range (n + 1), factor g (insert n S) i (ξ i ω) ∂P' =
        c ^ (j + 1) * G ^ (n - j) := by
    intro S hS
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hS
    have hn : n ∉ S := fun h ↦ by simpa using hsub h
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (range (n + 1))
      (fun i ω ↦ factor g (insert n S) i (ξ i ω))
      (hind.comp (fun i ↦ factor g (insert n S) i) fun i ↦ hm _ i) fun i ↦ (hm _ i).comp (hξm i)]
    have hfac : ∀ i, ∫⁻ ω, factor g (insert n S) i (ξ i ω) ∂P' =
        if i ∈ insert n S then c else G := by
      intro i
      rw [(hξ i).lintegral_comp (hm _ i).aemeasurable]
      unfold factor
      split_ifs
      · exact lintegral_rest a b
      · exact lintegral_move a b g
    have hsub' : insert n S ⊆ range (n + 1) :=
      insert_subset (self_mem_range_succ n) (hsub.trans (range_subset_range.2 n.le_succ))
    rw [prod_congr rfl fun i _ ↦ hfac i, prod_ite, prod_const, prod_const, filter_mem_eq_inter,
      inter_eq_right.2 hsub', filter_notMem_eq_sdiff, card_sdiff_of_subset hsub',
      card_insert_of_notMem hn, hcard, card_range, Nat.add_sub_add_right]
  have hmeas : ∀ S ∈ powersetCard j (range n),
      Measurable fun ω ↦ ∏ i ∈ range (n + 1), factor g (insert n S) i (ξ i ω) := fun S _ ↦
    Finset.measurable_prod _ fun i _ ↦ (hm _ i).comp (hξm i)
  simp only [hsplit]
  rw [lintegral_finsetSum _ hmeas,
    sum_congr rfl hterm, sum_const, card_powersetCard, card_range, nsmul_eq_mul, mul_assoc]

/-- Summing over the time of the last rest gives a negative binomial generating function. -/
lemma tsum_restAt (c : I) (s : ℝ) (j : ℕ) :
    ∑' n : ℕ, (n.choose j : ℝ≥0∞) * ENNReal.ofReal c ^ (j + 1) *
        ENNReal.ofReal ((1 - c) * s) ^ (n - j) = genFun (j + 1 : ℕ) c s := by
  have hc0 := c.2.1
  have hc1 := sub_nonneg.2 c.2.2
  rw [← Summable.sum_add_tsum_nat_add' (k := j) ENNReal.summable, sum_eq_zero fun n hn ↦ by
    simp [Nat.choose_eq_zero_of_lt (mem_range.1 hn)], zero_add, genFun]
  refine tsum_congr fun m ↦ ?_
  have h : ((j + 1 : ℕ) : ℝ) + m - 1 = ((m + j : ℕ) : ℝ) := by push_cast; ring
  have hpmf : nbPMF (j + 1 : ℕ) c m = ((m + j).choose j : ℝ) * (c : ℝ) ^ (j + 1) * (1 - c) ^ m := by
    rw [nbPMF, h, Ring.choose_natCast, Real.rpow_natCast, Nat.choose_symm_add]
  have hch : (0 : ℝ) ≤ ((m + j).choose j : ℝ) := Nat.cast_nonneg _
  rw [hpmf, ENNReal.ofReal_mul (mul_nonneg hch (pow_nonneg hc0 _)), ENNReal.ofReal_mul hch,
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow hc0, ENNReal.ofReal_pow hc1, Nat.add_sub_cancel,
    ENNReal.ofReal_mul hc1, mul_pow, mul_assoc _ (ENNReal.ofReal (1 - (c : ℝ)) ^ m)]

/-! ### The displacement -/

open Classical in
/-- Whether the `(j + 1)`-th rest is at time `n` is an event. -/
lemma measurableSet_restAt (hξm : ∀ i, Measurable (ξ i)) (j n : ℕ) :
    MeasurableSet {ω | RestAt (fun i ↦ ξ i ω) j n} := by
  have h0 : ∀ i, MeasurableSet {ω | ξ i ω = 0} := fun i ↦ hξm i (measurableSet_singleton 0)
  have hcount : Measurable fun ω ↦ Nat.count (fun i ↦ ξ i ω = 0) n := by
    simp only [Nat.count_eq_card_filter_range, card_filter]
    exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite (h0 i) measurable_const measurable_const
  exact (hcount (measurableSet_singleton j)).inter (h0 n)

/-- The displacement is a random variable. -/
lemma measurable_displacement (hξm : ∀ i, Measurable (ξ i)) (j : ℕ) :
    Measurable fun ω ↦ displacement (fun i ↦ ξ i ω) (j + 1) := by
  have hT : Measurable fun ω ↦ restTime (fun i ↦ ξ i ω) (j + 1) := by
    refine measurable_to_countable' fun n ↦ ?_
    have e : (fun ω ↦ restTime (fun i ↦ ξ i ω) (j + 1)) ⁻¹' {n} =
        {ω | RestAt (fun i ↦ ξ i ω) j n} ∪
          ((⋃ m, {ω | RestAt (fun i ↦ ξ i ω) j m})ᶜ ∩ {_ω | n = 0}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
      constructor
      · rintro rfl
        by_cases h : ∃ m, RestAt (fun i ↦ ξ i ω) j m
        · obtain ⟨m, hm⟩ := h
          exact .inl (hm.restTime_eq.symm ▸ hm)
        · push Not at h
          exact .inr ⟨h, restTime_eq_zero h⟩
      · rintro (h | ⟨h, rfl⟩)
        · exact h.restTime_eq
        · exact restTime_eq_zero h
    rw [e]
    exact (measurableSet_restAt hξm j n).union
      ((MeasurableSet.iUnion fun m ↦ measurableSet_restAt hξm j m).compl.inter (.const _))
  refine measurable_to_countable' fun k ↦ ?_
  have e : (fun ω ↦ displacement (fun i ↦ ξ i ω) (j + 1)) ⁻¹' {k} =
      ⋃ n, (fun ω ↦ restTime (fun i ↦ ξ i ω) (j + 1)) ⁻¹' {n} ∩
        (fun ω ↦ ∑ i ∈ range n, ξ i ω) ⁻¹' {k} := by ext; simp [displacement]
  rw [e]
  exact .iUnion fun n ↦ (hT (measurableSet_singleton n)).inter
    ((Finset.measurable_sum _ fun i _ ↦ hξm i) (measurableSet_singleton k))

/-- With probability one, there is a `(j + 1)`-th rest. -/
lemma ae_exists_restAt {c : I} (hc0 : 0 < c) (hc : (c : ℝ) = 1 - a - b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hξ : ∀ i, HasLaw (ξ i) (lazyLaw a b) P') (hξm : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ P') (j : ℕ) : ∀ᵐ ω ∂P', ∃ n, RestAt (fun i ↦ ξ i ω) j n := by
  classical
  have := hind.isProbabilityMeasure
  have hc0' : (0 : ℝ) < c := hc0
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ {ω | RestAt (fun i ↦ ξ i ω) j n}) :=
    fun m n hmn ↦ Set.disjoint_left.2 fun ω hm hn ↦
      hmn (RestAt.restTime_eq hm ▸ RestAt.restTime_eq hn)
  have hG : ENNReal.ofReal b * 1 + ENNReal.ofReal a * 1 = ENNReal.ofReal ((1 - c) * 1) := by
    rw [mul_one, mul_one, ← ENNReal.ofReal_add hb ha]; congr 1; rw [hc]; ring
  have hone : P' (⋃ n, {ω | RestAt (fun i ↦ ξ i ω) j n}) = 1 := by
    rw [measure_iUnion hdisj fun n ↦ measurableSet_restAt hξm j n]
    calc ∑' n, P' {ω | RestAt (fun i ↦ ξ i ω) j n}
        = ∑' n : ℕ, (n.choose j : ℝ≥0∞) * ENNReal.ofReal c ^ (j + 1) *
            ENNReal.ofReal ((1 - c) * 1) ^ (n - j) := tsum_congr fun n ↦ by
          have h := lintegral_restAt hξ hξm hind (g := fun _ ↦ 1) rfl j n
          rw [hG, ← hc] at h
          rw [← h, ← lintegral_indicator_one (measurableSet_restAt hξm j n)]
          refine lintegral_congr fun ω ↦ ?_
          simp [Set.indicator_apply]
      _ = 1 := by
          rw [tsum_restAt, genFun_of_lt (by positivity) hc0 zero_le_one (by linarith),
            mul_one, sub_sub_cancel, div_self hc0'.ne', Real.one_rpow, ENNReal.ofReal_one]
  have := (prob_compl_eq_zero_iff (.iUnion fun n ↦ measurableSet_restAt hξm j n)).2 hone
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with ω hω
  simpa using hω

/-- The generating function of the displacement. With `s = exp t` it is
`(c / (1 - a s⁻¹ - b s))ʳ` where that is finite, for `r = j + 1`. -/
lemma lintegral_exp_displacement {c u : I} (hc0 : 0 < c) (hc : (c : ℝ) = 1 - a - b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hu : (1 - c) * (u : ℝ) = b) (hξ : ∀ i, HasLaw (ξ i) (lazyLaw a b) P')
    (hξm : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P') (j : ℕ) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (displacement (fun i ↦ ξ i ω) (j + 1) : ℝ))) ∂P' =
      genFun (j + 1 : ℕ) c (u * Real.exp t + (1 - u) * Real.exp (-t)) := by
  classical
  set g : ℤ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (t * (x : ℝ))) with hg
  have hg0 : g 0 = 1 := by simp [hg]
  have hgm : Measurable g := .of_discrete
  have hprod : ∀ n ω, g (∑ i ∈ range n, ξ i ω) = ∏ i ∈ range n, g (ξ i ω) := by
    intro n ω
    simp only [hg]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _, ← Real.exp_sum, ← mul_sum]
    push_cast
    rfl
  have hsplit : ∀ᵐ ω ∂P', g (displacement (fun i ↦ ξ i ω) (j + 1)) =
      ∑' n, if RestAt (fun i ↦ ξ i ω) j n then ∏ i ∈ range n, g (ξ i ω) else 0 := by
    filter_upwards [ae_exists_restAt hc0 hc ha hb hξ hξm hind j] with ω ⟨n, hn⟩
    rw [tsum_eq_single n fun m hm ↦ if_neg fun h : RestAt (fun i ↦ ξ i ω) j m ↦
      hm (h.restTime_eq.symm.trans hn.restTime_eq),
      if_pos hn, displacement, hn.restTime_eq, hprod]
  have hG : ENNReal.ofReal b * g 1 + ENNReal.ofReal a * g (-1) =
      ENNReal.ofReal ((1 - c) * (u * Real.exp t + (1 - u) * Real.exp (-t))) := by
    have e : (1 - (c : ℝ)) * (u * Real.exp t + (1 - u) * Real.exp (-t)) =
        b * Real.exp t + a * Real.exp (-t) := by
      rw [← hu]; linear_combination (-Real.exp (-t)) * hc - Real.exp (-t) * hu
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hb,
      ENNReal.ofReal_mul ha]
    simp [hg]
  have hmeas : ∀ n, AEMeasurable
      (fun ω ↦ if RestAt (fun i ↦ ξ i ω) j n then ∏ i ∈ range n, g (ξ i ω) else 0) P' := fun n ↦
    (Measurable.ite (measurableSet_restAt hξm j n)
      (Finset.measurable_prod _ fun i _ ↦ hgm.comp (hξm i)) measurable_const).aemeasurable
  change ∫⁻ ω, g (displacement (fun i ↦ ξ i ω) (j + 1)) ∂P' = _
  rw [lintegral_congr_ae hsplit, lintegral_tsum hmeas, ← tsum_restAt]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_restAt hξ hξm hind hg0, hG, hc]

/-! ### The results -/

/-- **The NB-difference with equal integer `r` as a stopped lazy walk**: from `p₁, p₂` to the walk.

Let `a = q₂ / (1 + q₁ q₂)` and `b = q₁ / (1 + q₁ q₂)`. Then `Y - Z` has the law of the displacement
of the lazy walk at its `r`-th rest. -/
theorem map_sub_eq_map_displacement {r : ℕ} (hr : 0 < r) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₁' : p₁ < 1) (hY : HasLaw Y (negBinomial r p₁) P)
    (hZ : HasLaw Z (negBinomial r p₂) P) (h : Y ⟂ᵢ[P] Z)
    (ha : a = (1 - p₂) / (1 + (1 - p₁) * (1 - p₂))) (hb : b = (1 - p₁) / (1 + (1 - p₁) * (1 - p₂)))
    (hξ : ∀ i, HasLaw (ξ i) (lazyLaw a b) P') (hξm : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ P') :
    P.map (fun ω ↦ (Y ω : ℤ) - Z ω) = P'.map (fun ω ↦ displacement (fun i ↦ ξ i ω) r) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  have hr' : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have := isProbabilityMeasure_negBinomial hr' hp₁
  have := hY.isProbabilityMeasure
  have := hind.isProbabilityMeasure
  have h1 : (0 : ℝ) < p₁ := hp₁
  have h2 : (0 : ℝ) < p₂ := hp₂
  have hq₁ : (0 : ℝ) < 1 - p₁ := sub_pos.2 hp₁'
  have hq₂ : (0 : ℝ) ≤ 1 - p₂ := sub_nonneg.2 p₂.2.2
  have hD : 0 < 1 + (1 - (p₁ : ℝ)) * (1 - p₂) := by positivity
  have hc : (p₁ : ℝ) * p₂ / (1 + (1 - p₁) * (1 - p₂)) = 1 - a - b := by
    rw [ha, hb]; field_simp; ring
  have ha0 : 0 ≤ a := ha ▸ by positivity
  have hb0 : 0 ≤ b := hb ▸ by positivity
  let c : I := ⟨p₁ * p₂ / (1 + (1 - p₁) * (1 - p₂)), by positivity, by rw [hc]; linarith⟩
  let u : I := ⟨(1 - p₁) / ((1 - p₁) + (1 - p₂)), by positivity,
    div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hc0 : 0 < c := show (0 : ℝ) < _ from by positivity
  have hu : (u : ℝ) * ((1 - p₁) + (1 - p₂)) = 1 - p₁ := div_mul_cancel₀ _ (by positivity)
  have hu' : (1 - (c : ℝ)) * u = b := by
    have : 1 - (c : ℝ) = ((1 - p₁) + (1 - p₂)) / (1 + (1 - p₁) * (1 - p₂)) := by
      change 1 - (p₁ : ℝ) * p₂ / (1 + (1 - p₁) * (1 - p₂)) = _
      rw [hc, ha, hb]; ring
    rw [this, hb, div_mul_eq_mul_div, mul_comm _ (u : ℝ), hu]
  have hcast : Measurable (Nat.cast : ℕ → ℤ) := .of_discrete
  refine map_eq_of_lintegral_exp ((hcast.comp_aemeasurable hY.aemeasurable).sub
    (hcast.comp_aemeasurable hZ.aemeasurable)) (measurable_displacement hξm j).aemeasurable
    (fun t ↦ ?_) (eventually_lintegral_exp_sub_ne_top hr' hp₁ hp₂ hY hZ h)
  rw [lintegral_exp_displacement hc0 hc ha0 hb0 hu' hξ hξm hind,
    ← genFun_mul hr' hp₁ hp₂ rfl hu]
  exact lintegral_exp_sub hY hZ h t

/-- The formula for `p₁` in terms of the walk gives a probability strictly between 0 and 1.
Exchanging `a` and `b` gives the same for `p₂`. -/
lemma walkProb_mem (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    1 - (1 - √(1 - 4 * a * b)) / (2 * a) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hD : 0 < 1 - 4 * a * b := by nlinarith [sq_nonneg (a - b)]
  have hs := Real.sqrt_pos.2 hD
  have hs2 := Real.sq_sqrt hD.le
  set s := √(1 - 4 * a * b)
  have hs1 : s < 1 := by nlinarith [mul_pos ha hb]
  have h2 : 1 - s < 2 * a := by
    by_contra hcon
    push Not at hcon
    nlinarith
  exact ⟨by rw [sub_pos, div_lt_one (by positivity)]; exact h2,
    by linarith [div_pos (sub_pos.2 hs1) (show 0 < 2 * a by positivity)]⟩

/-- **The stopped lazy walk has an NB-difference distribution**: from the walk to `p₁, p₂`.

For `a, b > 0` with `a + b < 1`, the displacement of the lazy walk at its `r`-th rest has the law of
`Y - Z`, where `p₁ = 1 - (1 - √(1 - 4ab)) / (2a)` and `p₂ = 1 - (1 - √(1 - 4ab)) / (2b)`. -/
theorem map_displacement_eq_map_sub {r : ℕ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1)
    (hp₁ : (p₁ : ℝ) = 1 - (1 - √(1 - 4 * a * b)) / (2 * a))
    (hp₂ : (p₂ : ℝ) = 1 - (1 - √(1 - 4 * a * b)) / (2 * b))
    (hξ : ∀ i, HasLaw (ξ i) (lazyLaw a b) P') (hξm : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P')
    (hY : HasLaw Y (negBinomial r p₁) P) (hZ : HasLaw Z (negBinomial r p₂) P) (h : Y ⟂ᵢ[P] Z) :
    P'.map (fun ω ↦ displacement (fun i ↦ ξ i ω) r) = P.map (fun ω ↦ (Y ω : ℤ) - Z ω) := by
  have hm₁ := walkProb_mem ha hb hab
  have hm₂ := walkProb_mem hb ha (by linarith)
  rw [show 1 - 4 * b * a = 1 - 4 * a * b by ring] at hm₂
  rw [← hp₁] at hm₁
  rw [← hp₂] at hm₂
  have hD : 0 < 1 - 4 * a * b := by nlinarith [sq_nonneg (a - b)]
  have hs := Real.sqrt_pos.2 hD
  have hs2 := Real.sq_sqrt hD.le
  set s := √(1 - 4 * a * b)
  have hs1 : 1 - s ≠ 0 := fun h0 ↦ by
    have : s = 1 := by linarith
    rw [this] at hs2
    nlinarith [mul_pos ha hb]
  have key : 2 * a * (2 * b) = (1 - s) * (1 + s) := by linear_combination hs2
  have hq₁ : 1 - (p₁ : ℝ) = (1 - s) / (2 * a) := by rw [hp₁]; ring
  have hq₂ : 1 - (p₂ : ℝ) = (1 - s) / (2 * b) := by rw [hp₂]; ring
  have hq : 1 + (1 - (p₁ : ℝ)) * (1 - p₂) = 2 / (1 + s) := by
    rw [hq₁, hq₂, div_mul_div_comm, key, mul_div_mul_left _ _ hs1]
    field_simp
    ring
  refine (map_sub_eq_map_displacement hr hm₁.1 hm₂.1 hm₁.2 hY hZ h ?_ ?_ hξ hξm hind).symm
  · rw [hq, hq₂, div_div_eq_mul_div, eq_div_iff two_ne_zero, div_mul_eq_mul_div,
      eq_div_iff (by positivity)]
    linear_combination key
  · rw [hq, hq₁, div_div_eq_mul_div, eq_div_iff two_ne_zero, div_mul_eq_mul_div,
      eq_div_iff (by positivity)]
    linear_combination key

end NBDifference
