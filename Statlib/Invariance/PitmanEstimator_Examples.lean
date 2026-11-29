/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.PitmanEstimator
public import Statlib.Invariance.CrossSection_Examples
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Example: the sample mean is the Pitman estimator of a normal mean

Let `X₀, …, Xₙ` be independent `N(θ, 1)`. The sample is `X = θ +ᵥ Z` with `Z` of density
`∏ᵢ φ(zᵢ)` with respect to Lebesgue measure on `ℝⁿ⁺¹`. We show:

* Lebesgue measure on `ℝⁿ⁺¹` integrates along translation orbits, through the cross-section of
  residuals `x - x₀ 𝟙` (`hasAddOrbitIntegral_volume`): this is a shear, which preserves volume;
* along the orbit of a point `s`, the weight `g ↦ ∏ᵢ φ(g + sᵢ)` is a constant multiple of the
  `N(-s̄, 1/(n+1))` density, by completing the square
  `∑ᵢ (g + sᵢ)² = (n + 1)(g + s̄)² + ∑ᵢ (sᵢ - s̄)²`; so its centre is `-s̄`;
* hence **the Pitman estimator is the sample mean** `x̄` (`pitman_stdNormalDensity`), and
  **`x̄` is minimum risk equivariant** under squared error loss (`isAddMRE_sampleMean`).
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory.PitmanEstimatorExamples

open CrossSectionExamples

variable {n : ℕ}

/-! ### Lebesgue measure integrates along translation orbits -/

/-- The cross-section map `(g, y) ↦ g + (0, y)` preserves Lebesgue measure. -/
theorem map_firstResidualsEquiv_volume :
    ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).map firstResidualsEquiv =
      volume := by
  refine ext_of_lintegral _ fun F hF ↦ ?_
  have hvol : (volume : Measure (Fin (n + 1) → ℝ)) =
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).map
        (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm :=
    ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0).symm
      _).map_eq.symm
  rw [hvol, lintegral_map_equiv, lintegral_map_equiv,
    lintegral_prod (fun p ↦ F (firstResidualsEquiv p))
      (hF.comp firstResidualsEquiv.measurable).aemeasurable,
    lintegral_prod (fun p ↦ F ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p))
      (hF.comp (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm.measurable).aemeasurable]
  refine lintegral_congr fun g ↦ ?_
  have h1 (y : Fin n → ℝ) : firstResidualsEquiv (g, y) = Fin.cons g ((fun _ ↦ g) + y) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [firstResidualsEquiv, ofFirstAndResiduals]
  have h2 (z : Fin n → ℝ) :
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm (g, z) = Fin.cons g z := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]
  simp_rw [h1, h2]
  exact lintegral_add_left_eq_self (fun z ↦ F (Fin.cons g z)) (fun _ ↦ g)

/-- **Lebesgue measure on `ℝⁿ⁺¹` integrates along translation orbits**, with Lebesgue measure on
the group and on the cross-section of residuals. -/
theorem hasAddOrbitIntegral_volume :
    HasAddOrbitIntegral (volume : Measure ℝ) (fun _ ↦ 1) (volume : Measure (Fin (n + 1) → ℝ))
      volume translationCrossSection.sec translationCrossSection.basePart := by
  have h := translationCrossSection.hasAddOrbitIntegral (ρ := volume) (χ := fun _ ↦ 1)
    measurable_const (τ := (volume : Measure (Fin n → ℝ)))
  rwa [show (volume : Measure ℝ).withDensity (fun _ ↦ 1) = volume from withDensity_one,
    show translationCrossSection.equiv = firstResidualsEquiv from rfl,
    map_firstResidualsEquiv_volume] at h

/-! ### Completing the square -/

/-- The density `∏ᵢ φ(xᵢ)` of `n + 1` independent standard normal observations. -/
def stdNormalDensity (x : Fin (n + 1) → ℝ) : ℝ≥0∞ := ∏ i, gaussianPDF 0 1 (x i)

theorem measurable_stdNormalDensity : Measurable (stdNormalDensity (n := n)) :=
  Finset.measurable_prod _ fun i _ ↦ (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)

/-- The mean `s̄` of a vector `s ∈ ℝⁿ⁺¹`. -/
def mean (s : Fin (n + 1) → ℝ) : ℝ := (∑ i, s i) / (n + 1)

/-- The constant in `∏ᵢ φ(g + sᵢ) = c(s) φ_{1/(n+1)}(g + s̄)`. -/
def normalizer (s : Fin (n + 1) → ℝ) : ℝ :=
  (√(2 * π))⁻¹ ^ (n + 1) * exp (-(∑ i, (s i - mean s) ^ 2) / 2) *
    √(2 * π * ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0))

theorem normalizer_pos (s : Fin (n + 1) → ℝ) : 0 < normalizer s := by
  unfold normalizer
  have : (0 : ℝ) < ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) := by positivity
  positivity

/-- **Completing the square**: `∑ᵢ (g + sᵢ)² = ∑ᵢ (sᵢ - s̄)² + (n + 1)(g + s̄)²`. -/
theorem sum_add_sq (s : Fin (n + 1) → ℝ) (g : ℝ) :
    ∑ i, (g + s i) ^ 2 = ∑ i, (s i - mean s) ^ 2 + (n + 1) * (g + mean s) ^ 2 := by
  have hm : ∑ i, s i = (n + 1) * mean s := by
    rw [mean]
    field_simp
  have e1 : ∑ i, (g + s i) ^ 2 = (n + 1) * g ^ 2 + 2 * g * ∑ i, s i + ∑ i, s i ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  have e2 : ∑ i, (s i - mean s) ^ 2 =
      ∑ i, s i ^ 2 - 2 * mean s * ∑ i, s i + (n + 1) * mean s ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    push_cast
    ring
  rw [e1, e2, hm]
  ring

/-- Along the orbit of `s`, the weight `∏ᵢ φ(g + sᵢ)` is `c(s)` times the `N(-s̄, 1/(n+1))`
density at `g`. -/
theorem prod_gaussianPDFReal_add (s : Fin (n + 1) → ℝ) (g : ℝ) :
    ∏ i, gaussianPDFReal 0 1 (g + s i) =
      normalizer s * gaussianPDFReal (-mean s) (n + 1 : ℝ≥0)⁻¹ g := by
  have hv : (0 : ℝ) < ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) := by positivity
  have hsq : √(2 * π * ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0)) ≠ 0 := by positivity
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, sub_neg_eq_add,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, normalizer]
  rw [mul_assoc (_ * _), mul_inv_cancel_left₀ hsq, mul_assoc, ← Real.exp_add]
  congr 2
  have hcoe : (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = ((n : ℝ) + 1)⁻¹ := by push_cast; ring
  rw [hcoe, ← Finset.sum_div, Finset.sum_neg_distrib, sum_add_sq]
  field_simp
  ring

/-- The weight along the orbit of `s`, as a multiple of a normal density. -/
theorem stdNormalDensity_vadd (s : Fin (n + 1) → ℝ) (g : ℝ) :
    stdNormalDensity (g +ᵥ s) =
      ENNReal.ofReal (normalizer s) * gaussianPDF (-mean s) (n + 1 : ℝ≥0)⁻¹ g := by
  simp only [stdNormalDensity, Pi.vadd_apply, vadd_eq_add, gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ _),
    prod_gaussianPDFReal_add, ENNReal.ofReal_mul (normalizer_pos s).le]

/-! ### The centre of the weight -/

theorem weightedMean_const_mul {C : ℝ} (hC : 0 < C) (w : ℝ → ℝ≥0∞) :
    weightedMean (fun g ↦ ENNReal.ofReal C * w g) = weightedMean w := by
  simp only [weightedMean, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le]
  simp_rw [mul_left_comm _ C]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hC.ne']

/-- The centre of the `N(m, v)` density is `m`. -/
theorem weightedMean_gaussianPDF (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    weightedMean (gaussianPDF m v) = m := by
  have h := integral_id_gaussianReal (μ := m) (v := v)
  rw [gaussianReal_of_var_ne_zero m hv, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF m v) (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
  simp only [weightedMean, toReal_gaussianPDF, integral_gaussianPDFReal_eq_one m hv, div_one]
  simpa [toReal_gaussianPDF, smul_eq_mul, mul_comm] using h

/-- The centre of the weight along the orbit of `s` is `-s̄`. -/
theorem weightedMean_stdNormalDensity (s : Fin (n + 1) → ℝ) :
    weightedMean (fun g ↦ stdNormalDensity (g +ᵥ s)) = -mean s := by
  simp_rw [stdNormalDensity_vadd]
  rw [weightedMean_const_mul (normalizer_pos s), weightedMean_gaussianPDF _ (by positivity)]

/-! ### The sample mean is the MRE estimator -/

/-- **The Pitman estimator of a normal mean is the sample mean.** -/
theorem pitman_stdNormalDensity (x : Fin (n + 1) → ℝ) :
    translationCrossSection.pitman stdNormalDensity x = mean x := by
  rw [AddCrossSectionEquiv.pitman, weightedMean_stdNormalDensity,
    translationCrossSection_groupPart, translationCrossSection_sec_basePart]
  simp only [mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The sample mean is minimum risk equivariant** for estimating the mean of `N(θ, 1)` from
`n + 1` observations under squared error loss. -/
theorem isAddMRE_sampleMean :
    IsAddMRE ℝ squaredErrorLoss
      (addGroupFamily ((volume : Measure (Fin (n + 1) → ℝ)).withDensity stdNormalDensity))
      mean := by
  have hp : (translationCrossSection (n := n)).pitman stdNormalDensity = mean :=
    funext pitman_stdNormalDensity
  rw [← hp]
  have hv : ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) ≠ 0 := by positivity
  refine translationCrossSection.isAddMRE_pitman_of_ae hasAddOrbitIntegral_volume
    measurable_stdNormalDensity (Filter.Eventually.of_forall fun y ↦ ⟨?_, 0, ?_⟩)
  · simp_rw [stdNormalDensity_vadd]
    rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ hv,
      mul_one]
    exact ENNReal.ofReal_ne_top
  · simp_rw [zero_add, stdNormalDensity_vadd]
    set c := normalizer (translationCrossSection.sec y)
    set q := gaussianPDF (-mean (translationCrossSection.sec y)) (n + 1 : ℝ≥0)⁻¹
    have e (g : ℝ) : ENNReal.ofReal (g ^ 2) * (ENNReal.ofReal c * q g) =
        ENNReal.ofReal c * (ENNReal.ofReal (g ^ 2) * q g) := mul_left_comm _ _ _
    simp_rw [e]
    rw [lintegral_const_mul _ (by fun_prop)]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have hint : Integrable (fun g : ℝ ↦ g ^ 2) (gaussianReal (-mean (translationCrossSection.sec y))
        (n + 1 : ℝ≥0)⁻¹) := (memLp_id_gaussianReal 2).integrable_sq
    rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall fun g ↦ sq_nonneg g), gaussianReal_of_var_ne_zero _ hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)] at hint
    simpa only [Pi.mul_apply, mul_comm] using hint

end ProbabilityTheory.PitmanEstimatorExamples
