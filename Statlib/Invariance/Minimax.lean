/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.PitmanEstimator

/-!
# The Pitman estimator is minimax

In a location model `X = θ +ᵥ X₀`, the Pitman estimator has constant risk equal to the minimum
risk among equivariant estimators. We show that **no estimator whatsoever has smaller maximum
risk**: for every measurable `δ`,

  `R(θ, pitman) ≤ sup_θ' R(θ', δ)`.

This is the estimation counterpart of the Hunt–Stein theorem for the translation group
(Girshick and Savage 1951; Lehmann and Casella, *Theory of Point Estimation*, §5.4).

## Proof

Average the risk of `δ` over `θ ∈ [-k, k]`: the average is at most `sup R(·, δ)`. Writing the
risk along orbits, `x = h +ᵥ s y`, and changing variables twice, the average is at least
`(k - m) / k` times `∫ r_m(y) dτ(y)`, where `r_m(y)` is the minimum over `b` of the conditional
risk `∫_{-m}^{m} (b + v)² f(v +ᵥ s y) dv` *restricted to the window* `[-m, m]`: for `|h| ≤ k - m`,
the window `θ ∈ [-k, k]` covers `v = h - θ ∈ [-m, m]`. These are the intervals `[-k, k]` of the
Følner sequence of `ℝ`. Letting `k → ∞` gives `∫ r_m dτ ≤ sup R(·, δ)` for every `m`. The minimizer
of the window risk is the window centre `-m_m(y)`, which converges to the Pitman centre `-m(y)`
as `m → ∞`; by Fatou's lemma, twice, the Pitman risk `∫ r(y) dτ(y)` is at most `sup R(·, δ)`.

## Main definitions

* `AddCrossSectionEquiv.orbitWeight`: the conditional weight along the orbit of a point of the
  cross-section.
* `AddCrossSectionEquiv.windowRisk`: the conditional risk on the window `[-m, m]` at the window
  centre.

## Main statements

* `lintegral_indicator_risk_ge`: the window inequality for one orbit.
* `tendsto_weightedMean_indicator`, `lintegral_window_le`, `lintegral_sq_le_liminf_window`: the
  window centres minimize the window risks and converge to the centre; Fatou's lemma.
* `AddCrossSectionEquiv.lintegral_windowRisk_le_iSup_risk`: the integrated window risk is at most
  the maximum risk of any estimator.
* `AddCrossSectionEquiv.risk_pitman_le_iSup_risk`: **the Pitman estimator is minimax**.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### The window inequality on one orbit -/

/-- **The window inequality.** For `D : ℝ → ℝ` (the estimator along an orbit) and a weight `w`
(the density along the orbit), suppose `r` is at most the window risk
`∫_{-m}^{m} (b + v)² w(v) dv` for every action `b`. Then the risk averaged over `θ ∈ [-k, k]`,
`∫_{-k}^{k} ∫ (D(θ + g) - θ)² w(g) dg dθ`, is at least `2 (k - m) r`. -/
theorem lintegral_indicator_risk_ge {D : ℝ → ℝ} (hD : Measurable D) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) {k m : ℝ} {r : ℝ≥0∞}
    (hr : ∀ b : ℝ,
      r ≤ ∫⁻ v, (Icc (-m) m).indicator (fun v ↦ ENNReal.ofReal ((b + v) ^ 2) * w v) v) :
    ENNReal.ofReal (2 * (k - m)) * r ≤
      ∫⁻ θ, (Icc (-k) k).indicator
        (fun θ ↦ ∫⁻ g, ENNReal.ofReal ((D (θ + g) - θ) ^ 2) * w g) θ := by
  set I : ℝ → ℝ≥0∞ := (Icc (-k) k).indicator 1
  have hI : Measurable I := measurable_one.indicator measurableSet_Icc
  have hind (θ : ℝ) (F : ℝ → ℝ≥0∞) : (Icc (-k) k).indicator F θ = I θ * F θ := by
    by_cases hθ : θ ∈ Icc (-k) k <;> simp [I, hθ]
  -- substitute `h = θ + g`
  have step1 (θ : ℝ) : ∫⁻ g, ENNReal.ofReal ((D (θ + g) - θ) ^ 2) * w g =
      ∫⁻ h, ENNReal.ofReal ((D h - θ) ^ 2) * w (h - θ) := by
    rw [← lintegral_add_right_eq_self (fun h ↦ ENNReal.ofReal ((D h - θ) ^ 2) * w (h - θ)) θ]
    congr 1
    funext g
    rw [add_sub_cancel_right, add_comm g θ]
  have hG : Measurable fun p : ℝ × ℝ ↦
      I p.1 * (ENNReal.ofReal ((D p.2 - p.1) ^ 2) * w (p.2 - p.1)) :=
    (hI.comp measurable_fst).mul (((hD.comp measurable_snd).sub measurable_fst).pow_const 2
      |>.ennreal_ofReal.mul (hw.comp (measurable_snd.sub measurable_fst)))
  calc ENNReal.ofReal (2 * (k - m)) * r
      = ∫⁻ h, (Icc (-(k - m)) (k - m)).indicator (fun _ ↦ r) h := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, mul_comm]
        congr 2; ring
    _ ≤ ∫⁻ h, ∫⁻ θ, I θ * (ENNReal.ofReal ((D h - θ) ^ 2) * w (h - θ)) := by
        refine lintegral_mono fun h ↦ ?_
        by_cases hh : h ∈ Icc (-(k - m)) (k - m)
        · rw [indicator_of_mem hh]
          -- substitute `θ = h - v`
          rw [← lintegral_sub_left_eq_self _ h]
          refine (hr (D h - h)).trans (lintegral_mono fun v ↦ ?_)
          simp only [sub_sub_cancel]
          by_cases hv : v ∈ Icc (-m) m
          · rw [indicator_of_mem hv]
            have hv' : h - v ∈ Icc (-k) k := by
              obtain ⟨h1, h2⟩ := hh; obtain ⟨v1, v2⟩ := hv
              constructor <;> linarith
            simp only [I, indicator_of_mem hv', Pi.one_apply, one_mul]
            rw [show D h - (h - v) = D h - h + v by ring]
          · rw [indicator_of_notMem hv]; exact bot_le
        · rw [indicator_of_notMem hh]; exact bot_le
    _ = ∫⁻ θ, ∫⁻ h, I θ * (ENNReal.ofReal ((D h - θ) ^ 2) * w (h - θ)) :=
        lintegral_lintegral_swap (hG.comp measurable_swap).aemeasurable
    _ = _ := by
        refine lintegral_congr fun θ ↦ ?_
        have hm : Measurable fun h ↦ ENNReal.ofReal ((D h - θ) ^ 2) * w (h - θ) :=
          ((hD.sub measurable_const).pow_const 2).ennreal_ofReal.mul
            (hw.comp (measurable_id.sub measurable_const))
        rw [hind, step1, lintegral_const_mul _ hm]

/-! ### Windows of a weight -/

section Window

variable {w : ℝ → ℝ≥0∞}

/-- A finite second moment about some point gives a finite second moment about `0`. -/
theorem lintegral_sq_mul_ne_top (hw : Measurable w) (h1 : ∫⁻ v, w v ≠ ∞) {b₀ : ℝ}
    (h2 : ∫⁻ v, ENNReal.ofReal ((b₀ + v) ^ 2) * w v ≠ ∞) :
    ∫⁻ v, ENNReal.ofReal (v ^ 2) * w v ≠ ∞ := by
  have hle (v : ℝ) : ENNReal.ofReal (v ^ 2) * w v ≤
      2 * (ENNReal.ofReal ((b₀ + v) ^ 2) * w v) + ENNReal.ofReal (2 * b₀ ^ 2) * w v := by
    rw [← mul_assoc, ← add_mul]
    gcongr
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (2 * b₀ + v)])
  have hA : Measurable fun v : ℝ ↦ ENNReal.ofReal ((b₀ + v) ^ 2) * w v := by fun_prop
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_add_left (hA.const_mul 2), lintegral_const_mul _ hA, lintegral_const_mul _ hw]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top h2,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1⟩

/-- With a finite first moment, `v ↦ v w(v)` is integrable. -/
theorem integrable_mul_toReal (hw : Measurable w) (h1 : ∫⁻ v, w v ≠ ∞)
    (h2 : ∫⁻ v, ENNReal.ofReal (v ^ 2) * w v ≠ ∞) :
    Integrable fun v : ℝ ↦ v * (w v).toReal := by
  have hle (v : ℝ) : ENNReal.ofReal |v| * w v ≤ w v + ENNReal.ofReal (v ^ 2) * w v := by
    rw [← one_add_mul _ (w v)]
    gcongr
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total |v| 1 with h | h
    · nlinarith [sq_nonneg v, abs_nonneg v]
    · nlinarith [sq_abs v, abs_nonneg v]
  have hfin : ∫⁻ v, ENNReal.ofReal |v| * w v ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_add_left hw]
    exact ENNReal.add_ne_top.2 ⟨h1, h2⟩
  have hint := integrable_toReal_of_lintegral_ne_top
    (by fun_prop : Measurable fun v : ℝ ↦ ENNReal.ofReal |v| * w v).aemeasurable hfin
  refine hint.mono' (by fun_prop) (Eventually.of_forall fun v ↦ ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg v), norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]

/-- Every point lies in the windows `[-m, m]` for `m` large. -/
theorem eventually_mem_Icc (v : ℝ) : ∀ᶠ m : ℕ in atTop, v ∈ Icc (-(m : ℝ)) m := by
  filter_upwards [eventually_ge_atTop ⌈|v|⌉₊] with m hm
  exact abs_le.1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hm))

/-- The window of half-width `m` converges pointwise to the whole weight. -/
theorem eventually_indicator_Icc_eq {β : Type*} [Zero β] (F : ℝ → β) (v : ℝ) :
    ∀ᶠ m : ℕ in atTop, (Icc (-(m : ℝ)) m).indicator F v = F v := by
  filter_upwards [eventually_mem_Icc v] with m hm
  rw [indicator_of_mem hm]

/-- **The window centres converge to the centre.** -/
theorem tendsto_weightedMean_indicator (hw : Measurable w) (h1 : ∫⁻ v, w v ≠ ∞)
    (h2 : ∫⁻ v, ENNReal.ofReal (v ^ 2) * w v ≠ ∞) :
    Tendsto (fun m : ℕ ↦ weightedMean ((Icc (-(m : ℝ)) m).indicator w)) atTop
      (𝓝 (weightedMean w)) := by
  have hwi : Integrable fun v ↦ (w v).toReal := integrable_toReal_of_lintegral_ne_top
    hw.aemeasurable h1
  have hvi := integrable_mul_toReal hw h1 h2
  have hind (m : ℕ) (v : ℝ) : ((Icc (-(m : ℝ)) m).indicator w v).toReal =
      (Icc (-(m : ℝ)) m).indicator (fun v ↦ (w v).toReal) v := by
    by_cases hv : v ∈ Icc (-(m : ℝ)) m <;> simp [hv]
  -- numerators and denominators converge by dominated convergence
  have hnum : Tendsto (fun m : ℕ ↦ ∫ v, v * ((Icc (-(m : ℝ)) m).indicator w v).toReal) atTop
      (𝓝 (∫ v, v * (w v).toReal)) := by
    refine tendsto_integral_of_dominated_convergence (fun v ↦ ‖v * (w v).toReal‖)
      (fun m ↦ ?_) hvi.norm (fun m ↦ Eventually.of_forall fun v ↦ ?_)
      (Eventually.of_forall fun v ↦ ?_)
    · exact (measurable_id.mul (hw.indicator measurableSet_Icc).ennreal_toReal).aestronglyMeasurable
    · rw [hind, norm_mul, norm_mul]
      gcongr
      by_cases hv : v ∈ Icc (-(m : ℝ)) m
      · simp [hv]
      · simp [hv]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_indicator_Icc_eq w v] with m hm
      rw [hm]
  have hden : Tendsto (fun m : ℕ ↦ ∫ v, ((Icc (-(m : ℝ)) m).indicator w v).toReal) atTop
      (𝓝 (∫ v, (w v).toReal)) := by
    refine tendsto_integral_of_dominated_convergence (fun v ↦ (w v).toReal)
      (fun m ↦ ?_) hwi (fun m ↦ Eventually.of_forall fun v ↦ ?_)
      (Eventually.of_forall fun v ↦ ?_)
    · exact (hw.indicator measurableSet_Icc).ennreal_toReal.aestronglyMeasurable
    · rw [hind, Real.norm_eq_abs,
        abs_of_nonneg (indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _)]
      exact indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) v
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_indicator_Icc_eq w v] with m hm
      rw [hm]
  by_cases h0 : ∫ v, (w v).toReal = 0
  · -- a null weight: every window is null, and all centres are `0`
    have hm0 (m : ℕ) : ∫ v, ((Icc (-(m : ℝ)) m).indicator w v).toReal = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      rw [← h0]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hwi
        (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [hind]
      exact indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) v
    simp only [weightedMean, hm0, h0, div_zero, tendsto_const_nhds]
  · exact hnum.div hden h0

/-- **Fatou's lemma for the window risks.** The risk of the centre is at most the lower limit of
the window risks of the window centres. -/
theorem lintegral_sq_le_liminf_window (hw : Measurable w) (h1 : ∫⁻ v, w v ≠ ∞)
    (h2 : ∫⁻ v, ENNReal.ofReal (v ^ 2) * w v ≠ ∞) :
    ∫⁻ v, ENNReal.ofReal ((-weightedMean w + v) ^ 2) * w v ≤
      liminf (fun m : ℕ ↦ ∫⁻ v, (Icc (-(m : ℝ)) m).indicator (fun v ↦ ENNReal.ofReal
        ((-weightedMean ((Icc (-(m : ℝ)) m).indicator w) + v) ^ 2) * w v) v) atTop := by
  have hM := tendsto_weightedMean_indicator hw h1 h2
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le fun m ↦ ?_)
  · filter_upwards [ae_lt_top hw h1] with v hv
    refine le_of_eq (Tendsto.liminf_eq ?_).symm
    have hc : Tendsto (fun m : ℕ ↦ ENNReal.ofReal
        ((-weightedMean ((Icc (-(m : ℝ)) m).indicator w) + v) ^ 2) * w v) atTop
        (𝓝 (ENNReal.ofReal ((-weightedMean w + v) ^ 2) * w v)) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp
        (((hM.neg).add_const v).pow 2)) (Or.inr hv.ne)
    refine hc.congr' ?_
    filter_upwards [eventually_mem_Icc v] with m hm
    rw [indicator_of_mem hm]
  · exact (((measurable_const.add measurable_id).pow_const 2).ennreal_ofReal.mul hw).indicator
      measurableSet_Icc

/-- **The window centre minimizes the window risk.** -/
theorem lintegral_window_le (hw : Measurable w) (h1 : ∫⁻ v, w v ≠ ∞)
    (h2 : ∫⁻ v, ENNReal.ofReal (v ^ 2) * w v ≠ ∞) (m : ℝ) (b : ℝ) :
    ∫⁻ v, (Icc (-m) m).indicator (fun v ↦ ENNReal.ofReal
        ((-weightedMean ((Icc (-m) m).indicator w) + v) ^ 2) * w v) v ≤
      ∫⁻ v, (Icc (-m) m).indicator (fun v ↦ ENNReal.ofReal ((b + v) ^ 2) * w v) v := by
  have hwm : Measurable ((Icc (-m) m).indicator w) := hw.indicator measurableSet_Icc
  have hcomm (c : ℝ) (v : ℝ) : (Icc (-m) m).indicator (fun v ↦ ENNReal.ofReal ((c + v) ^ 2) * w v) v
      = ENNReal.ofReal ((c + v) ^ 2) * (Icc (-m) m).indicator w v :=
    indicator_mul_right _ _ _
  simp_rw [hcomm]
  refine lintegral_sq_neg_weightedMean_add_le hwm ?_ (b₀ := 0) ?_ b
  · exact ne_top_of_le_ne_top h1 (lintegral_mono fun v ↦ indicator_le_self _ _ v)
  · refine ne_top_of_le_ne_top h2 (lintegral_mono fun v ↦ ?_)
    rw [zero_add]
    gcongr
    exact indicator_le_self _ _ v

end Window

/-! ### The Pitman estimator is minimax -/

/-- A function of `(p.1, v)` restricted to `v ∈ [a, b]` is jointly measurable. -/
theorem measurable_indicator_Icc_snd {Y : Type*} [MeasurableSpace Y] {G : Y × ℝ → ℝ≥0∞}
    (hG : Measurable G) (a b : ℝ) :
    Measurable fun p : Y × ℝ ↦ (Icc a b).indicator (fun v ↦ G (p.1, v)) p.2 := by
  have : (fun p : Y × ℝ ↦ (Icc a b).indicator (fun v ↦ G (p.1, v)) p.2) =
      (Prod.snd ⁻¹' Icc a b).indicator G := by
    funext p
    by_cases hp : p.2 ∈ Icc a b
    · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ Prod.snd ⁻¹' Icc a b from hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Icc a b from hp)]
  rw [this]
  exact hG.indicator (measurableSet_Icc.preimage measurable_snd)

namespace AddCrossSectionEquiv

variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [AddAction ℝ Ω]
  {e : AddCrossSectionEquiv ℝ Y Ω} {f : Ω → ℝ≥0∞}

/-- The risk of an arbitrary estimator, written along the orbits. -/
theorem risk_eq_lintegral_orbit [MeasurableConstVAdd ℝ Ω] {μ : Measure Ω} {τ : Measure Y}
    (h : HasAddOrbitIntegral (volume : Measure ℝ) (fun _ ↦ 1) μ τ e.sec e.basePart)
    (hf : Measurable f) {δ : Ω → ℝ} (hδ : Measurable δ) (θ : ℝ) :
    risk squaredErrorLoss (addGroupFamily (μ.withDensity f)) δ θ =
      ∫⁻ y, (∫⁻ g, ENNReal.ofReal ((δ ((θ + g) +ᵥ e.sec y) - θ) ^ 2) * f (g +ᵥ e.sec y)) ∂τ := by
  have hm : Measurable fun x ↦ squaredErrorLoss θ (δ (θ +ᵥ x)) :=
    (measurable_squaredErrorLoss θ).comp (hδ.comp (measurable_const_vadd θ))
  have hm0 : Measurable fun x ↦ squaredErrorLoss θ (δ x) := (measurable_squaredErrorLoss θ).comp hδ
  rw [risk, addGroupFamily_apply, lintegral_map hm0
    (measurable_const_vadd θ), lintegral_withDensity_eq_lintegral_mul _ hf hm,
    h.lintegral_eq _ (hf.mul hm)]
  refine lintegral_congr fun y ↦ lintegral_congr fun g ↦ ?_
  simp only [Pi.mul_apply, mul_one, squaredErrorLoss, vadd_vadd]
  ring

/-- The conditional weight `g ↦ f (g +ᵥ s y)` along the orbit of the point `y` of the
cross-section. -/
def orbitWeight (e : AddCrossSectionEquiv ℝ Y Ω) (f : Ω → ℝ≥0∞) (y : Y) (g : ℝ) : ℝ≥0∞ :=
  f (g +ᵥ e.sec y)

/-- The *window risk*: the conditional risk on the window `[-m, m]` of the orbit of `y`, at the
window centre. -/
def windowRisk (e : AddCrossSectionEquiv ℝ Y Ω) (f : Ω → ℝ≥0∞) (m : ℕ) (y : Y) : ℝ≥0∞ :=
  ∫⁻ v, (Icc (-(m : ℝ)) m).indicator (fun v ↦ ENNReal.ofReal
    ((-weightedMean ((Icc (-(m : ℝ)) m).indicator (orbitWeight e f y)) + v) ^ 2) *
      orbitWeight e f y v) v

theorem measurable_orbitWeight (hf : Measurable f) :
    Measurable fun p : Y × ℝ ↦ orbitWeight e f p.1 p.2 :=
  hf.comp measurable_vadd_sec

theorem measurable_windowRisk (hf : Measurable f) (m : ℕ) : Measurable (windowRisk e f m) := by
  have hWj := measurable_orbitWeight (e := e) hf
  have hM : Measurable fun y ↦ weightedMean ((Icc (-(m : ℝ)) m).indicator (orbitWeight e f y)) := by
    have hj : Measurable fun p : Y × ℝ ↦
        ((Icc (-(m : ℝ)) m).indicator (orbitWeight e f p.1) p.2).toReal :=
      (measurable_indicator_Icc_snd hWj _ _).ennreal_toReal
    have hS : Measurable fun y : Y ↦
        ∫ g, g * ((Icc (-(m : ℝ)) m).indicator (orbitWeight e f y) g).toReal :=
      (measurable_snd.mul hj).stronglyMeasurable.integral_prod_right'.measurable
    have hD : Measurable fun y : Y ↦
        ∫ g, ((Icc (-(m : ℝ)) m).indicator (orbitWeight e f y) g).toReal :=
      hj.stronglyMeasurable.integral_prod_right'.measurable
    exact hS.div hD
  refine Measurable.lintegral_prod_right' (f := fun p : Y × ℝ ↦ (Icc (-(m : ℝ)) m).indicator
    (fun v ↦ ENNReal.ofReal ((-weightedMean ((Icc (-(m : ℝ)) m).indicator
      (orbitWeight e f p.1)) + v) ^ 2) * orbitWeight e f p.1 v) p.2) ?_
  exact measurable_indicator_Icc_snd (G := fun p : Y × ℝ ↦ ENNReal.ofReal ((-weightedMean
    ((Icc (-(m : ℝ)) m).indicator (orbitWeight e f p.1)) + p.2) ^ 2) * orbitWeight e f p.1 p.2)
    (((hM.comp measurable_fst).neg.add measurable_snd).pow_const 2 |>.ennreal_ofReal.mul hWj) _ _

/-- **Averaging the risk over `θ ∈ [-k, k]`.** For every measurable estimator `δ`, the integrated
window risk is at most the maximum risk of `δ`. -/
theorem lintegral_windowRisk_le_iSup_risk [MeasurableConstVAdd ℝ Ω] {μ : Measure Ω}
    {τ : Measure Y} [SFinite τ]
    (h : HasAddOrbitIntegral (volume : Measure ℝ) (fun _ ↦ 1) μ τ e.sec e.basePart)
    (hf : Measurable f)
    (hw : ∀ᵐ y ∂τ, ∫⁻ v, orbitWeight e f y v ≠ ∞ ∧
      ∫⁻ v, ENNReal.ofReal (v ^ 2) * orbitWeight e f y v ≠ ∞)
    {δ : Ω → ℝ} (hδ : Measurable δ) (m : ℕ) :
    ∫⁻ y, windowRisk e f m y ∂τ ≤
      ⨆ θ, risk squaredErrorLoss (addGroupFamily (μ.withDensity f)) δ θ := by
  have hWj := measurable_orbitWeight (e := e) hf
  have hW (y : Y) : Measurable (orbitWeight e f y) := hWj.comp measurable_prodMk_left
  -- the risk along orbits, as a jointly measurable function of `(θ, y)`
  have hΦ : Measurable fun p : ℝ × Y ↦ ∫⁻ g, ENNReal.ofReal
      ((δ ((p.1 + g) +ᵥ e.sec p.2) - p.1) ^ 2) * orbitWeight e f p.2 g := by
    refine Measurable.lintegral_prod_right' (f := fun q : (ℝ × Y) × ℝ ↦
      ENNReal.ofReal ((δ ((q.1.1 + q.2) +ᵥ e.sec q.1.2) - q.1.1) ^ 2) *
        orbitWeight e f q.1.2 q.2) ?_
    have h1 : Measurable fun q : (ℝ × Y) × ℝ ↦ (q.1.1 + q.2) +ᵥ e.sec q.1.2 :=
      measurable_vadd_sec.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).add measurable_snd))
    have h2 : Measurable fun q : (ℝ × Y) × ℝ ↦ orbitWeight e f q.1.2 q.2 :=
      hWj.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (((hδ.comp h1).sub (measurable_fst.comp measurable_fst)).pow_const 2).ennreal_ofReal.mul
      h2
  have hstep (k : ℕ) :
      ENNReal.ofReal (2 * ((k : ℝ) - m)) * ∫⁻ y, windowRisk e f m y ∂τ ≤
        ENNReal.ofReal (2 * k) *
          ⨆ θ, risk squaredErrorLoss (addGroupFamily (μ.withDensity f)) δ θ := by
    set I : ℝ → ℝ≥0∞ := (Icc (-(k : ℝ)) k).indicator 1
    have hI : Measurable I := measurable_one.indicator measurableSet_Icc
    calc ENNReal.ofReal (2 * ((k : ℝ) - m)) * ∫⁻ y, windowRisk e f m y ∂τ
        = ∫⁻ y, ENNReal.ofReal (2 * ((k : ℝ) - m)) * windowRisk e f m y ∂τ :=
          (lintegral_const_mul _ (measurable_windowRisk hf m)).symm
      _ ≤ ∫⁻ y, (∫⁻ t, I t * ∫⁻ g, ENNReal.ofReal
            ((δ ((t + g) +ᵥ e.sec y) - t) ^ 2) * orbitWeight e f y g) ∂τ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hw] with y ⟨h1, h2⟩
          refine (lintegral_indicator_risk_ge (D := fun h ↦ δ (h +ᵥ e.sec y))
            (hδ.comp (measurable_vadd_sec.comp (measurable_const.prodMk measurable_id)))
            (hW y) (lintegral_window_le (hW y) h1 h2 m)).trans (le_of_eq ?_)
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ Icc (-(k : ℝ)) k
          · simp only [I, indicator_of_mem ht, Pi.one_apply, one_mul]
          · simp only [I, indicator_of_notMem ht, zero_mul]
      _ = ∫⁻ t, ∫⁻ y, I t * (∫⁻ g, ENNReal.ofReal
            ((δ ((t + g) +ᵥ e.sec y) - t) ^ 2) * orbitWeight e f y g) ∂τ :=
          lintegral_lintegral_swap ((hI.comp measurable_snd).mul
            (hΦ.comp measurable_swap)).aemeasurable
      _ = ∫⁻ t, I t * risk squaredErrorLoss (addGroupFamily (μ.withDensity f)) δ t := by
          refine lintegral_congr fun t ↦ ?_
          have hΦt : Measurable fun y ↦ ∫⁻ g, ENNReal.ofReal
              ((δ ((t + g) +ᵥ e.sec y) - t) ^ 2) * orbitWeight e f y g := by
            refine Measurable.lintegral_prod_right' (f := fun q : Y × ℝ ↦
              ENNReal.ofReal ((δ ((t + q.2) +ᵥ e.sec q.1) - t) ^ 2) * orbitWeight e f q.1 q.2) ?_
            have h1 : Measurable fun q : Y × ℝ ↦ (t + q.2) +ᵥ e.sec q.1 :=
              measurable_vadd_sec.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
            exact (((hδ.comp h1).sub measurable_const).pow_const 2).ennreal_ofReal.mul hWj
          rw [lintegral_const_mul _ hΦt, risk_eq_lintegral_orbit h hf hδ]
          rfl
      _ ≤ ∫⁻ t, I t * ⨆ θ, risk squaredErrorLoss (addGroupFamily (μ.withDensity f)) δ θ :=
          lintegral_mono fun t ↦ mul_le_mul' le_rfl
            (le_iSup (f := fun θ ↦ risk squaredErrorLoss (addGroupFamily (μ.withDensity f)) δ θ) t)
      _ = ENNReal.ofReal (2 * k) *
            ⨆ θ, risk squaredErrorLoss (addGroupFamily (μ.withDensity f)) δ θ := by
          rw [lintegral_mul_const _ hI, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
          congr 2
          ring
  -- letting `k → ∞`
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) - m) / k)) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ ↦ (1 : ℝ) - (m : ℝ) * (k : ℝ)⁻¹) atTop (𝓝 1) := by
      have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (m : ℝ))
      rw [mul_zero, sub_zero] at h0
      exact h0
    have h' := (ENNReal.continuous_ofReal.tendsto 1).comp this
    rw [ENNReal.ofReal_one] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [Function.comp_apply]
    congr 1
    field_simp
  have hmul := ENNReal.Tendsto.mul_const hlim (a := 1) (b := ∫⁻ y, windowRisk e f m y ∂τ)
    (Or.inl one_ne_zero)
  rw [one_mul] at hmul
  refine le_of_tendsto hmul ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h2k : ENNReal.ofReal (2 * k) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hsplit : ENNReal.ofReal (2 * ((k : ℝ) - m)) =
      ENNReal.ofReal (2 * k) * ENNReal.ofReal (((k : ℝ) - m) / k) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have := hstep k
  rw [hsplit, mul_assoc] at this
  exact (ENNReal.mul_le_mul_iff_right h2k ENNReal.ofReal_ne_top).1 this

/-- **The Pitman estimator is minimax** (Girshick and Savage; Lehmann and Casella, §5.4). In the
location model `X = θ +ᵥ X₀`, `X₀ ∼ f μ`, where `μ` integrates along orbits with Lebesgue measure,
if for almost every point of the cross-section the conditional weight has finite mass and a finite
second moment, then the constant risk of the Pitman estimator is at most the maximum risk of any
measurable estimator under squared error loss. -/
theorem risk_pitman_le_iSup_risk [MeasurableConstVAdd ℝ Ω] {μ : Measure Ω} {τ : Measure Y}
    [SFinite τ] (h : HasAddOrbitIntegral (volume : Measure ℝ) (fun _ ↦ 1) μ τ e.sec e.basePart)
    (hf : Measurable f)
    (hw : ∀ᵐ y ∂τ, ∫⁻ g : ℝ, f (g +ᵥ e.sec y) ≠ ∞ ∧
      ∃ b₀ : ℝ, ∫⁻ g, ENNReal.ofReal ((b₀ + g) ^ 2) * f (g +ᵥ e.sec y) ≠ ∞)
    {δ : Ω → ℝ} (hδ : Measurable δ) (θ : ℝ) :
    risk squaredErrorLoss (addGroupFamily (μ.withDensity f)) (e.pitman f) θ ≤
      ⨆ θ', risk squaredErrorLoss (addGroupFamily (μ.withDensity f)) δ θ' := by
  have hW (y : Y) : Measurable (orbitWeight e f y) :=
    (measurable_orbitWeight hf).comp measurable_prodMk_left
  have hw' : ∀ᵐ y ∂τ, ∫⁻ v, orbitWeight e f y v ≠ ∞ ∧
      ∫⁻ v, ENNReal.ofReal (v ^ 2) * orbitWeight e f y v ≠ ∞ := by
    filter_upwards [hw] with y ⟨h1, b₀, h2⟩
    exact ⟨h1, lintegral_sq_mul_ne_top (hW y) h1 h2⟩
  rw [risk_eq_lintegral_addCondRisk h hf isAddInvariantLoss_squaredErrorLoss
    (measurable_squaredErrorLoss 0) (measurable_pitman hf) isAddEquivariantMap_pitman θ]
  simp_rw [addCondRisk_squaredErrorLoss, pitman_sec]
  calc ∫⁻ y, (∫⁻ g, ENNReal.ofReal ((-weightedMean (fun g ↦ f (g +ᵥ e.sec y)) + g) ^ 2) *
          f (g +ᵥ e.sec y)) ∂τ
      ≤ ∫⁻ y, liminf (fun m ↦ windowRisk e f m y) atTop ∂τ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hw'] with y ⟨h1, h2⟩
        exact lintegral_sq_le_liminf_window (hW y) h1 h2
    _ ≤ liminf (fun m ↦ ∫⁻ y, windowRisk e f m y ∂τ) atTop :=
        lintegral_liminf_le (measurable_windowRisk hf)
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb ↦
        let ⟨m, hm⟩ := hb.exists
        hm.trans (lintegral_windowRisk_le_iSup_risk h hf hw' hδ m)

end AddCrossSectionEquiv

end ProbabilityTheory
