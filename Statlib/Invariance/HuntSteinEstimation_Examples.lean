/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.HuntSteinEstimation
public import Statlib.Invariance.Amenability_Examples
public import Statlib.Invariance.MinimumRiskEquivariant_Examples

/-!
# Examples: the location–scale Pitman estimator is minimax

From `m + 2` observations with density `σ^(-(m+2)) f (σ⁻¹ (x - μ))`, the location–scale Pitman
estimator of `μ` is minimum risk equivariant under the loss `(a - μ)² / σ²`
(`LocationScalePitman.isMRE_lsPitman`). The location–scale group is not unimodular and not
compact, so neither the compact minimax theorem nor the translation argument applies. With the
general window bound of `Statlib.Invariance.HuntSteinEstimation`:

* the windows `C_j = {|a| ≤ j, |log b| ≤ j}` satisfy the strong Følner condition with the Følner
  boxes of `AmenabilityExamples.isFoelner_lsBox`
  (`AmenabilityExamples.tendsto_rightHaar_lsInner_div`);
* on each window the minimal conditional risk is a weighted least squares problem, solved by a
  window offset; the window offsets converge to the Pitman offset, and by Fatou's lemma the risk
  of the Pitman estimator is at most the limit of the integrated window risks
  (`lintegral_sq_le_liminf_restrict`).

Hence **the location–scale Pitman estimator is minimax** (`risk_lsPitman_le_iSup_risk`):
no measurable estimator has a smaller maximum risk.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory.HuntSteinEstimationExamples

/-! ### Windowed least squares -/

section LeastSquares

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {u v : α → ℝ}

/-- The least squares coefficient `-∫ u v / ∫ u²`. -/
def lsqCoeff (ν : Measure α) (u v : α → ℝ) : ℝ := -(∫ x, u x * v x ∂ν) / ∫ x, u x ^ 2 ∂ν

theorem integrable_mul_of_sq (hu : Measurable u) (hv : Measurable v)
    (hu2 : Integrable (fun x ↦ u x ^ 2) ν) (hv2 : Integrable (fun x ↦ v x ^ 2) ν) :
    Integrable (fun x ↦ u x * v x) ν := by
  refine ((hu2.add hv2).div_const 2).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]

/-- **The window coefficients converge.** If the windows `C j` eventually contain every point,
the least squares coefficients on the windows converge to the global one. -/
theorem tendsto_lsqCoeff_restrict (hu : Measurable u) (hv : Measurable v)
    (hu2 : Integrable (fun x ↦ u x ^ 2) ν) (hv2 : Integrable (fun x ↦ v x ^ 2) ν)
    {C : ℕ → Set α} (hC : ∀ j, MeasurableSet (C j)) (hev : ∀ x, ∀ᶠ j in atTop, x ∈ C j) :
    Tendsto (fun j ↦ lsqCoeff (ν.restrict (C j)) u v) atTop (𝓝 (lsqCoeff ν u v)) := by
  have huv := integrable_mul_of_sq hu hv hu2 hv2
  -- dominated convergence for the integrals over the windows
  have hlim {w : α → ℝ} (hw : Integrable w ν) :
      Tendsto (fun j ↦ ∫ x in C j, w x ∂ν) atTop (𝓝 (∫ x, w x ∂ν)) := by
    simp_rw [← integral_indicator (hC _)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖w x‖)
      (fun j ↦ (hw.indicator (hC j)).aestronglyMeasurable) hw.norm
      (fun j ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ _)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [hev x] with j hj
    rw [indicator_of_mem hj]
  by_cases h0 : ∫ x, u x ^ 2 ∂ν = 0
  · -- a null weight: all the denominators vanish and all the coefficients are `0`
    have hj0 (j : ℕ) : ∫ x in C j, u x ^ 2 ∂ν = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [← h0]
      exact setIntegral_le_integral hu2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
    simp only [lsqCoeff, hj0, h0, div_zero, tendsto_const_nhds]
  · exact (hlim huv).neg.div (hlim hu2) h0

/-- **Fatou's lemma for windowed least squares.** The global least squares risk is at most the
lower limit of the least squares risks on the windows. -/
theorem lintegral_sq_le_liminf_restrict (hu : Measurable u) (hv : Measurable v)
    (hu2 : Integrable (fun x ↦ u x ^ 2) ν) (hv2 : Integrable (fun x ↦ v x ^ 2) ν)
    {C : ℕ → Set α} (hC : ∀ j, MeasurableSet (C j)) (hev : ∀ x, ∀ᶠ j in atTop, x ∈ C j) :
    ∫⁻ x, ENNReal.ofReal ((lsqCoeff ν u v * u x + v x) ^ 2) ∂ν ≤
      liminf (fun j ↦ ∫⁻ x, ENNReal.ofReal
        ((lsqCoeff (ν.restrict (C j)) u v * u x + v x) ^ 2) ∂(ν.restrict (C j))) atTop := by
  have hb := tendsto_lsqCoeff_restrict hu hv hu2 hv2 hC hev
  simp_rw [← lintegral_indicator (hC _)]
  refine le_trans (lintegral_mono fun x ↦ le_of_eq ?_) (lintegral_liminf_le fun j ↦ ?_)
  · refine (Tendsto.liminf_eq ?_).symm
    have hc : Tendsto (fun j ↦ ENNReal.ofReal
        ((lsqCoeff (ν.restrict (C j)) u v * u x + v x) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((lsqCoeff ν u v * u x + v x) ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (((hb.mul_const (u x)).add_const (v x)).pow 2)
    refine hc.congr' ?_
    filter_upwards [hev x] with j hj
    rw [indicator_of_mem hj]
  · exact (((measurable_const.mul hu).add hv).pow_const 2).ennreal_ofReal.indicator (hC j)

end LeastSquares

/-! ### The location–scale Pitman estimator is minimax -/

section LocationScale

open LocScale LocationScalePitman AmenabilityExamples EquivariantEstimationExamples

variable {m : ℕ}

instance : MeasurableSMul₂ LocScale (LSData m) :=
  ⟨by
    refine Measurable.subtype_mk ?_
    change Measurable fun p : LocScale × LSData m ↦ (p.1.loc + p.1.scale * (p.2 : Sample m).1,
      p.1.loc + p.1.scale * (p.2 : Sample m).2.1,
      fun k ↦ p.1.loc + p.1.scale * (p.2 : Sample m).2.2 k)
    have := measurable_loc
    have := measurable_scale
    fun_prop⟩

/-- The multiplier `σ^(m+2)` of Lebesgue measure on samples of size `m + 2`. -/
abbrev lsχ (m : ℕ) : LocScale → ℝ≥0∞ := fun g ↦ ENNReal.ofReal (g.scale ^ (m + 2))

theorem measurable_lsχ : Measurable (lsχ m) := by
  have := measurable_scale; unfold lsχ; fun_prop

/-- The weight along the orbit of `y`, as a measure: `ν_y = w_y · (left Haar measure)`. -/
abbrev lsν (f : LSData m → ℝ≥0∞) (y : ℤˣ × (Fin m → ℝ)) : Measure LocScale :=
  leftHaar.withDensity (lsWeight f y)

/-- The window conditional risk is a weighted least squares risk on the window. -/
theorem windowCondRisk_ls (f : LSData m → ℝ≥0∞) (hf : Measurable f) {C : Set LocScale}
    (hC : MeasurableSet C) (y : ℤˣ × (Fin m → ℝ)) (b : ℝ) :
    windowCondRisk lsCrossSection leftHaar (lsχ m) f standardizedSqLoss C y b =
      ∫⁻ g, ENNReal.ofReal ((b * g.scale + g.loc) ^ 2) ∂((lsν f y).restrict C) := by
  have hw : Measurable (lsWeight f y) :=
    (measurable_lsWeight_uncurry hf).comp measurable_prodMk_left
  rw [windowCondRisk, restrict_withDensity hC,
    lintegral_withDensity_eq_lintegral_mul _ hw
      (by have := measurable_scale; have := measurable_loc; fun_prop)]
  refine lintegral_congr fun g ↦ ?_
  have hg := g.scale_pos.ne'
  simp only [Pi.mul_apply, lsWeight, standardizedSqLoss, inv_loc, inv_scale, lsCrossSection_sec]
  have h : (b - -g.loc / g.scale) ^ 2 / g.scale⁻¹ ^ 2 = (b * g.scale + g.loc) ^ 2 := by
    field_simp
    ring
  rw [h]
  ring

/-- Where `σ²` is integrable against the orbit weight, the weight is finite almost everywhere. -/
theorem ae_lsWeight_lt_top {f : LSData m → ℝ≥0∞} (hf : Measurable f) {y : ℤˣ × (Fin m → ℝ)}
    (h1 : Integrable (fun g : LocScale ↦ g.scale ^ 2) (lsν f y)) :
    ∀ᵐ g ∂leftHaar, lsWeight f y g < ∞ := by
  have hW : Measurable (lsWeight f y) :=
    (measurable_lsWeight_uncurry hf).comp measurable_prodMk_left
  have h := h1.2
  rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul _ hW
    (by have := measurable_scale; fun_prop)] at h
  filter_upwards [ae_lt_top' (by have := measurable_scale; fun_prop) h.ne] with g hg
  have hpos : 0 < ‖g.scale ^ 2‖ₑ := by
    rw [eNorm_pos]; exact pow_ne_zero 2 g.scale_pos.ne'
  simp only [Pi.mul_apply] at hg
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_mul hpos.ne'] at hg
  exact lt_irrefl _ hg

/-- The window offset `-∫_C σ μ w / ∫_C σ² w`, written with real integrals against left Haar
measure, so that it is measurable in `y`. -/
def lsWindowOffset (f : LSData m → ℝ≥0∞) (j : ℕ) (y : ℤˣ × (Fin m → ℝ)) : ℝ :=
  -(∫ g, (lsWindow j).indicator (fun g ↦ (lsWeight f y g).toReal * (g.scale * g.loc)) g
      ∂leftHaar) /
    ∫ g, (lsWindow j).indicator (fun g ↦ (lsWeight f y g).toReal * g.scale ^ 2) g ∂leftHaar

theorem measurable_lsWindowOffset {f : LSData m → ℝ≥0∞} (hf : Measurable f) (j : ℕ) :
    Measurable (lsWindowOffset f j) := by
  have hw := (measurable_lsWeight_uncurry hf).ennreal_toReal
  have hsc : Measurable fun p : (ℤˣ × (Fin m → ℝ)) × LocScale ↦ p.2.scale :=
    measurable_scale.comp measurable_snd
  have hlo : Measurable fun p : (ℤˣ × (Fin m → ℝ)) × LocScale ↦ p.2.loc :=
    measurable_loc.comp measurable_snd
  have hC : MeasurableSet (Prod.snd ⁻¹' lsWindow j :
      Set ((ℤˣ × (Fin m → ℝ)) × LocScale)) := (measurableSet_lsWindow j).preimage measurable_snd
  have h1 : Measurable fun y : ℤˣ × (Fin m → ℝ) ↦
      ∫ g, (lsWindow j).indicator (fun g ↦ (lsWeight f y g).toReal * (g.scale * g.loc)) g
        ∂leftHaar := by
    have : Measurable fun p : (ℤˣ × (Fin m → ℝ)) × LocScale ↦
        (lsWindow j).indicator (fun g ↦ (lsWeight f p.1 g).toReal * (g.scale * g.loc)) p.2 := by
      have e : (fun p : (ℤˣ × (Fin m → ℝ)) × LocScale ↦
          (lsWindow j).indicator (fun g ↦ (lsWeight f p.1 g).toReal * (g.scale * g.loc)) p.2) =
          (Prod.snd ⁻¹' lsWindow j).indicator
            (fun p ↦ (lsWeight f p.1 p.2).toReal * (p.2.scale * p.2.loc)) := by
        funext p; rfl
      rw [e]; exact (hw.mul (hsc.mul hlo)).indicator hC
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have h2 : Measurable fun y : ℤˣ × (Fin m → ℝ) ↦
      ∫ g, (lsWindow j).indicator (fun g ↦ (lsWeight f y g).toReal * g.scale ^ 2) g
        ∂leftHaar := by
    have : Measurable fun p : (ℤˣ × (Fin m → ℝ)) × LocScale ↦
        (lsWindow j).indicator (fun g ↦ (lsWeight f p.1 g).toReal * g.scale ^ 2) p.2 := by
      have e : (fun p : (ℤˣ × (Fin m → ℝ)) × LocScale ↦
          (lsWindow j).indicator (fun g ↦ (lsWeight f p.1 g).toReal * g.scale ^ 2) p.2) =
          (Prod.snd ⁻¹' lsWindow j).indicator
            (fun p ↦ (lsWeight f p.1 p.2).toReal * p.2.scale ^ 2) := by
        funext p; rfl
      rw [e]; exact (hw.mul (hsc.pow_const 2)).indicator hC
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  exact h1.neg.div h2

/-- Against the weight, integrals become real integrals of the weight times the integrand. -/
theorem integral_lsν_restrict {f : LSData m → ℝ≥0∞} (hf : Measurable f)
    {y : ℤˣ × (Fin m → ℝ)} (hfin : ∀ᵐ g ∂leftHaar, lsWeight f y g < ∞) {C : Set LocScale}
    (hC : MeasurableSet C) (φ : LocScale → ℝ) :
    ∫ g, φ g ∂((lsν f y).restrict C) =
      ∫ g, C.indicator (fun g ↦ (lsWeight f y g).toReal * φ g) g ∂leftHaar := by
  have hW : Measurable (lsWeight f y) :=
    (measurable_lsWeight_uncurry hf).comp measurable_prodMk_left
  rw [restrict_withDensity hC, integral_withDensity_eq_integral_toReal_smul hW
    (ae_restrict_of_ae hfin), integral_indicator hC]
  simp only [smul_eq_mul]

theorem lsWindowOffset_eq {f : LSData m → ℝ≥0∞} (hf : Measurable f) {y : ℤˣ × (Fin m → ℝ)}
    (hfin : ∀ᵐ g ∂leftHaar, lsWeight f y g < ∞) (j : ℕ) :
    lsWindowOffset f j y =
      lsqCoeff ((lsν f y).restrict (lsWindow j)) (fun g ↦ g.scale) (fun g ↦ g.loc) := by
  rw [lsWindowOffset, lsqCoeff, integral_lsν_restrict hf hfin (measurableSet_lsWindow j),
    integral_lsν_restrict hf hfin (measurableSet_lsWindow j)]

theorem lsOffset_eq {f : LSData m → ℝ≥0∞} (hf : Measurable f) {y : ℤˣ × (Fin m → ℝ)}
    (hfin : ∀ᵐ g ∂leftHaar, lsWeight f y g < ∞) :
    lsOffset f y = lsqCoeff (lsν f y) (fun g ↦ g.scale) (fun g ↦ g.loc) := by
  have hW : Measurable (lsWeight f y) :=
    (measurable_lsWeight_uncurry hf).comp measurable_prodMk_left
  rw [lsOffset, lsqCoeff, integral_withDensity_eq_integral_toReal_smul hW hfin,
    integral_withDensity_eq_integral_toReal_smul hW hfin]
  simp only [smul_eq_mul, mul_comm (LocScale.loc _)]

/-- The window risk at the window offset, which is the minimal window risk. -/
def lsWindowRisk (f : LSData m → ℝ≥0∞) (j : ℕ) (y : ℤˣ × (Fin m → ℝ)) : ℝ≥0∞ :=
  ∫⁻ g, (lsWindow j).indicator (fun g ↦ lsWeight f y g *
    ENNReal.ofReal ((lsWindowOffset f j y * g.scale + g.loc) ^ 2)) g ∂leftHaar

theorem measurable_lsWindowRisk {f : LSData m → ℝ≥0∞} (hf : Measurable f) (j : ℕ) :
    Measurable (lsWindowRisk f j) := by
  have hC : MeasurableSet (Prod.snd ⁻¹' lsWindow j :
      Set ((ℤˣ × (Fin m → ℝ)) × LocScale)) := (measurableSet_lsWindow j).preimage measurable_snd
  have hG : Measurable fun p : (ℤˣ × (Fin m → ℝ)) × LocScale ↦ lsWeight f p.1 p.2 *
      ENNReal.ofReal ((lsWindowOffset f j p.1 * p.2.scale + p.2.loc) ^ 2) :=
    (measurable_lsWeight_uncurry hf).mul ((((measurable_lsWindowOffset hf j).comp
      measurable_fst).mul (measurable_scale.comp measurable_snd)).add
        (measurable_loc.comp measurable_snd) |>.pow_const 2).ennreal_ofReal
  have e : (fun p : (ℤˣ × (Fin m → ℝ)) × LocScale ↦ (lsWindow j).indicator (fun g ↦
      lsWeight f p.1 g * ENNReal.ofReal ((lsWindowOffset f j p.1 * g.scale + g.loc) ^ 2)) p.2) =
      (Prod.snd ⁻¹' lsWindow j).indicator fun p ↦ lsWeight f p.1 p.2 *
        ENNReal.ofReal ((lsWindowOffset f j p.1 * p.2.scale + p.2.loc) ^ 2) := by
    funext p; rfl
  exact Measurable.lintegral_prod_right' (f := fun p : (ℤˣ × (Fin m → ℝ)) × LocScale ↦
    (lsWindow j).indicator (fun g ↦ lsWeight f p.1 g *
      ENNReal.ofReal ((lsWindowOffset f j p.1 * g.scale + g.loc) ^ 2)) p.2) (e ▸ hG.indicator hC)

theorem lsWindowRisk_eq {f : LSData m → ℝ≥0∞} (hf : Measurable f) (j : ℕ)
    (y : ℤˣ × (Fin m → ℝ)) :
    lsWindowRisk f j y = ∫⁻ g, ENNReal.ofReal ((lsWindowOffset f j y * g.scale + g.loc) ^ 2)
      ∂((lsν f y).restrict (lsWindow j)) := by
  have hW : Measurable (lsWeight f y) :=
    (measurable_lsWeight_uncurry hf).comp measurable_prodMk_left
  rw [lsWindowRisk, lintegral_indicator (measurableSet_lsWindow j),
    restrict_withDensity (measurableSet_lsWindow j),
    lintegral_withDensity_eq_lintegral_mul _ hW (by
      have := measurable_scale; have := measurable_loc; fun_prop)]
  rfl

/-- **The location–scale Pitman estimator is minimax** for estimating `μ` under the loss
`(a - μ)² / σ²`: provided the orbit weights have finite second moments, its constant risk is at
most the maximum risk of any measurable estimator. -/
theorem risk_lsPitman_le_iSup_risk {f : LSData m → ℝ≥0∞} (hf : Measurable f)
    (hw : ∀ᵐ y ∂(Measure.count.prod volume),
      Integrable (fun g : LocScale ↦ g.scale ^ 2) (leftHaar.withDensity (lsWeight f y)) ∧
      Integrable (fun g : LocScale ↦ g.loc ^ 2) (leftHaar.withDensity (lsWeight f y)))
    {δ : LSData m → ℝ} (hδ : Measurable δ) (θ : LocScale) :
    risk standardizedSqLoss
        (groupFamily ((volume.comap Subtype.val : Measure (LSData m)).withDensity f))
        (lsPitman f) θ ≤
      ⨆ θ', risk standardizedSqLoss
        (groupFamily ((volume.comap Subtype.val : Measure (LSData m)).withDensity f)) δ θ' := by
  have hsc : Measurable fun g : LocScale ↦ g.scale := measurable_scale
  have hlo : Measurable fun g : LocScale ↦ g.loc := measurable_loc
  refine risk_le_iSup_risk_of_windows hasOrbitIntegral_ls hf measurable_lsχ
    isInvariantLoss_standardizedSqLoss (measurable_standardizedSqLoss 1) (ρR := rightHaar)
    measurableSet_lsBox rightHaar_lsBox_ne_zero rightHaar_lsBox_ne_top (C := lsWindow)
    (S := lsInner) measurableSet_lsWindow measurableSet_lsInner
    (fun j k h hh c hc ↦ mul_inv_mem_lsBox hh hc) tendsto_rightHaar_lsInner_div
    (measurable_lsPitman hf) (isEquivariantMap_lsPitman f) ?_ hδ θ
  -- the window risks approach the conditional risk of the Pitman estimator
  have hpt : ∀ᵐ y ∂(Measure.count.prod volume),
      condRisk lsCrossSection leftHaar (lsχ m) f standardizedSqLoss y
          (lsPitman f (lsCrossSection.sec y)) ≤
        liminf (fun j ↦ lsWindowRisk f j y) atTop := by
    filter_upwards [hw] with y ⟨h1, h2⟩
    have hfin := ae_lsWeight_lt_top hf h1
    rw [lsPitman_sec, condRisk_ls f hf, lsOffset_eq hf hfin]
    simp_rw [lsWindowRisk_eq hf _ y, lsWindowOffset_eq hf hfin]
    exact lintegral_sq_le_liminf_restrict hsc hlo h1 h2 measurableSet_lsWindow
      eventually_mem_lsWindow
  have hmin : ∀ᵐ y ∂(Measure.count.prod volume), ∀ j,
      lsWindowRisk f j y ≤ ⨅ b, windowCondRisk lsCrossSection leftHaar (lsχ m) f standardizedSqLoss
        (lsWindow j) y b := by
    filter_upwards [hw] with y ⟨h1, h2⟩ j
    have hfin := ae_lsWeight_lt_top hf h1
    refine le_iInf fun b ↦ ?_
    rw [lsWindowRisk_eq hf, windowCondRisk_ls f hf (measurableSet_lsWindow j),
      lsWindowOffset_eq hf hfin]
    exact lintegral_mul_add_sq_le hsc hlo h1.restrict h2.restrict b
  calc ∫⁻ y, condRisk lsCrossSection leftHaar (lsχ m) f standardizedSqLoss y
          (lsPitman f (lsCrossSection.sec y)) ∂(Measure.count.prod volume)
      ≤ ∫⁻ y, liminf (fun j ↦ lsWindowRisk f j y) atTop ∂(Measure.count.prod volume) :=
        lintegral_mono_ae hpt
    _ ≤ liminf (fun j ↦ ∫⁻ y, lsWindowRisk f j y ∂(Measure.count.prod volume)) atTop :=
        lintegral_liminf_le (measurable_lsWindowRisk hf)
    _ ≤ ⨆ j, ∫⁻ y, lsWindowRisk f j y ∂(Measure.count.prod volume) :=
        liminf_le_of_le (by isBoundedDefault) fun b hb ↦
          let ⟨j, hj⟩ := hb.exists
          hj.trans (le_iSup (fun j ↦ ∫⁻ y, lsWindowRisk f j y ∂(Measure.count.prod volume)) j)
    _ ≤ _ := iSup_mono fun j ↦ lintegral_mono_ae (hmin.mono fun y hy ↦ hy j)

end LocationScale

end ProbabilityTheory.HuntSteinEstimationExamples
