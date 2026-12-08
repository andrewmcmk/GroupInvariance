/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.PitmanEstimator
public import Statlib.Invariance.CrossSection_Examples
public import Statlib.Invariance.TransformationFamilies_Examples
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Examples: minimum risk equivariant estimation of a normal mean and a normal variance

## The normal mean

Let `X₀, …, Xₙ` be independent `N(θ, 1)`. The sample is `X = θ • Z` with `Z` of density
`∏ᵢ φ(zᵢ)` with respect to Lebesgue measure on `ℝⁿ⁺¹`, where `θ` ranges over the translation
group `Multiplicative ℝ` (`ofAdd c • z = z + c 𝟙`). We show:

* Lebesgue measure on `ℝⁿ⁺¹` integrates along translation orbits, through the cross-section of
  residuals `x - x₀ 𝟙`, with group measure `translationHaar` (`hasOrbitIntegral_volume`): this
  is a shear, which preserves volume;
* along the orbit of a point `s`, the weight `g ↦ ∏ᵢ φ(g + sᵢ)` is a constant multiple of the
  `N(-s̄, 1/(n+1))` density, by completing the square
  `∑ᵢ (g + sᵢ)² = (n + 1)(g + s̄)² + ∑ᵢ (sᵢ - s̄)²`; so its centre is `-s̄`;
* hence **the Pitman estimator is the sample mean** `x̄` (`pitman_stdNormalDensity`), and
  **`x̄` is minimum risk equivariant** under squared error loss (`isMRE_sampleMean`).

## The normal variance

Let `X ∼ N(0, σ² I)` on `ℝⁿ` (so `X ≠ 0` almost surely), and estimate `σ²` under the scale
invariant loss `(a / σ² - 1)²`. The scale group `(0, ∞)` acts freely on `ℝⁿ ∖ {0}`, and polar
coordinates `x = r u` are a global cross-section, in which Lebesgue measure is
`r^(n-1) dr dσ(u)` (Mathlib's `measurePreserving_homeomorphUnitSphereProd`). We show:

* the conditional risk of the action `b` is `∫ (b r² - 1)² r^(n-1) e^(-r²/2) dr` (up to a
  constant), the same at every point of the sphere; by least squares it is minimized at
  `b = E‖X‖² / E‖X‖⁴ = 1 / (n + 2)`, computed with the Gamma function. Hence
  **`‖x‖² / (n + 2)` is minimum risk equivariant** (`isMRE_normSq_div`);
* **`σ̂ = ‖x‖ / √n` is the unique maximum likelihood estimator** (`isMLE_scaleMLE`), so it is
  equivariant by the general theorem (`isEquivariantMap_scaleMLE`), and the plug-in estimator of
  `σ²` is `‖x‖² / n`;
* the risk of `c ‖x‖²` is `n (n + 2) c² - 2 n c + 1` (`risk_mul_normSq_eq`), so the MRE estimator
  has risk `2 / (n + 2)` and **strictly dominates the MLE**, whose risk is `2 / n`
  (`risk_normSq_div_add_two_lt_risk_scaleMLE`).
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real
open scoped ENNReal NNReal Pointwise

namespace ProbabilityTheory.PitmanEstimatorExamples

open CrossSectionExamples TransformationFamiliesExamples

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

/-- The translation cross-section `(g, y) ↦ toAdd g + (0, y)` maps `translationHaar ⊗ volume` to
Lebesgue measure. -/
theorem map_translationCrossSection_equiv :
    (translationHaar.prod (volume : Measure (Fin n → ℝ))).map translationCrossSection.equiv =
      volume := by
  have h : translationHaar.prod (volume : Measure (Fin n → ℝ)) =
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).map
        (Prod.map Multiplicative.ofAdd id) := by
    rw [← map_prod_map _ _ measurable_ofAdd measurable_id, map_id]
    rfl
  rw [h, map_map translationCrossSection.equiv.measurable (measurable_ofAdd.prodMap measurable_id)]
  exact map_firstResidualsEquiv_volume

/-- **Lebesgue measure on `ℝⁿ⁺¹` integrates along translation orbits**, with Lebesgue measure
`translationHaar` on the group and Lebesgue measure on the cross-section of residuals. -/
theorem hasOrbitIntegral_volume :
    HasOrbitIntegral translationHaar (fun _ ↦ 1) (volume : Measure (Fin (n + 1) → ℝ))
      volume translationCrossSection.sec translationCrossSection.basePart := by
  have h := translationCrossSection.hasOrbitIntegral (ρ := translationHaar) (χ := fun _ ↦ 1)
    measurable_const (τ := (volume : Measure (Fin n → ℝ)))
  rwa [show translationHaar.withDensity (fun _ ↦ 1) = translationHaar from withDensity_one,
    map_translationCrossSection_equiv] at h

/-! ### Completing the square -/

/-- The density `∏ᵢ φ(xᵢ)` of `n + 1` independent standard normal observations. -/
def stdNormalDensity (x : Fin (n + 1) → ℝ) : ℝ≥0∞ := ∏ i, gaussianPDF 0 1 (x i)

theorem measurable_stdNormalDensity : Measurable (stdNormalDensity (n := n)) :=
  Finset.measurable_prod _ fun i _ ↦ (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)

/-- The constant in `∏ᵢ φ(g + sᵢ) = c(s) φ_{1/(n+1)}(g + s̄)`. -/
def normalizer (s : Fin (n + 1) → ℝ) : ℝ :=
  (√(2 * π))⁻¹ ^ (n + 1) * exp (-(∑ i, (s i - sampleMean s) ^ 2) / 2) *
    √(2 * π * ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0))

theorem normalizer_pos (s : Fin (n + 1) → ℝ) : 0 < normalizer s := by
  unfold normalizer
  have : (0 : ℝ) < ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) := by positivity
  positivity

/-- **Completing the square**: `∑ᵢ (g + sᵢ)² = ∑ᵢ (sᵢ - s̄)² + (n + 1)(g + s̄)²`. -/
theorem sum_add_sq (s : Fin (n + 1) → ℝ) (g : ℝ) :
    ∑ i, (g + s i) ^ 2 =
      ∑ i, (s i - sampleMean s) ^ 2 + (n + 1) * (g + sampleMean s) ^ 2 := by
  have hm : ∑ i, s i = (n + 1) * sampleMean s := by
    rw [sampleMean]
    field_simp
  simp only [add_sq, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hm]
  push_cast
  ring

/-- Along the orbit of `s`, the weight `∏ᵢ φ(g + sᵢ)` is `c(s)` times the `N(-s̄, 1/(n+1))`
density at `g`. -/
theorem prod_gaussianPDFReal_add (s : Fin (n + 1) → ℝ) (g : ℝ) :
    ∏ i, gaussianPDFReal 0 1 (g + s i) =
      normalizer s * gaussianPDFReal (-sampleMean s) (n + 1 : ℝ≥0)⁻¹ g := by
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
theorem stdNormalDensity_ofAdd_smul (s : Fin (n + 1) → ℝ) (g : ℝ) :
    stdNormalDensity (Multiplicative.ofAdd g • s) =
      ENNReal.ofReal (normalizer s) * gaussianPDF (-sampleMean s) (n + 1 : ℝ≥0)⁻¹ g := by
  simp only [stdNormalDensity, ofAdd_smul, Pi.vadd_apply, vadd_eq_add, gaussianPDF]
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
    weightedMean (fun g ↦ stdNormalDensity (Multiplicative.ofAdd g • s)) = -sampleMean s := by
  simp_rw [stdNormalDensity_ofAdd_smul]
  rw [weightedMean_const_mul (normalizer_pos s), weightedMean_gaussianPDF _ (by positivity)]

/-! ### The sample mean is the MRE estimator -/

/-- **The Pitman estimator of a normal mean is the sample mean.** -/
theorem pitman_stdNormalDensity :
    (translationCrossSection (n := n)).pitman stdNormalDensity = sampleMean := funext fun x ↦ by
  rw [CrossSectionEquiv.pitman, weightedMean_stdNormalDensity,
    translationCrossSection_groupPart, toAdd_ofAdd, translationCrossSection_sec_basePart]
  simp only [sampleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- Along every translation orbit, the normal density has finite mass and finite second moment. -/
theorem stdNormalDensity_orbit_ne_top (y : Fin n → ℝ) :
    ∫⁻ g : ℝ, stdNormalDensity (Multiplicative.ofAdd g • translationCrossSection.sec y) ≠ ∞ ∧
      ∃ b₀ : ℝ, ∫⁻ g, ENNReal.ofReal ((b₀ + g) ^ 2) *
        stdNormalDensity (Multiplicative.ofAdd g • translationCrossSection.sec y) ≠ ∞ := by
  have hv : ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) ≠ 0 := by positivity
  refine ⟨?_, 0, ?_⟩
  · simp_rw [stdNormalDensity_ofAdd_smul]
    rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ hv,
      mul_one]
    exact ENNReal.ofReal_ne_top
  · simp_rw [zero_add, stdNormalDensity_ofAdd_smul, mul_left_comm (ENNReal.ofReal (_ ^ 2))]
    rw [lintegral_const_mul _ (by fun_prop)]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have hint : Integrable (fun g : ℝ ↦ g ^ 2)
        (gaussianReal (-sampleMean (translationCrossSection.sec y)) (n + 1 : ℝ≥0)⁻¹) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall fun g ↦ sq_nonneg g), gaussianReal_of_var_ne_zero _ hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)] at hint
    simpa only [Pi.mul_apply, mul_comm] using hint

/-- **The sample mean is minimum risk equivariant** for estimating the mean of `N(θ, 1)` from
`n + 1` observations under squared error loss. -/
theorem isMRE_sampleMean :
    IsMRE (Multiplicative ℝ) (squaredErrorLoss ∘ Multiplicative.toAdd)
      (groupFamily ((volume : Measure (Fin (n + 1) → ℝ)).withDensity stdNormalDensity))
      sampleMean := by
  rw [← pitman_stdNormalDensity]
  exact translationCrossSection.isMRE_pitman_of_ae hasOrbitIntegral_volume
    measurable_stdNormalDensity (Filter.Eventually.of_forall stdNormalDensity_orbit_ne_top)

/-! ## The normal variance -/

section NormalVariance

open Metric Set

/-- The positive reals form a group under multiplication: the scale group. -/
instance instCommGroupIoi : CommGroup (Ioi (0 : ℝ)) :=
  inferInstanceAs (CommGroup {x : ℝ // 0 < x})

@[simp] theorem coe_mul_Ioi (a b : Ioi (0 : ℝ)) : ((a * b : Ioi (0 : ℝ)) : ℝ) = a * b := rfl
@[simp] theorem coe_inv_Ioi (a : Ioi (0 : ℝ)) : ((a⁻¹ : Ioi (0 : ℝ)) : ℝ) = (a : ℝ)⁻¹ := rfl

theorem coe_Ioi_pos (a : Ioi (0 : ℝ)) : (0 : ℝ) < a := a.property

instance : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace

instance : IsFiniteMeasureOnCompacts (volume.comap Subtype.val : Measure (Ioi (0 : ℝ))) :=
  .comap' _ continuous_subtypeVal (MeasurableEmbedding.subtypeVal measurableSet_Ioi)

instance : SigmaFinite (volume.comap Subtype.val : Measure (Ioi (0 : ℝ))) :=
  sigmaFinite_of_locallyFinite

/-- The nonzero vectors of `ℝⁿ`, on which the scale group acts freely. -/
abbrev NonzeroVec (n : ℕ) := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))

instance : MulAction (Ioi (0 : ℝ)) (NonzeroVec n) where
  smul r x := ⟨(r : ℝ) • (x : EuclideanSpace ℝ (Fin n)),
    smul_ne_zero (coe_Ioi_pos r).ne' (Set.mem_compl_singleton_iff.1 x.property)⟩
  one_smul x := Subtype.ext (one_smul ℝ (x : EuclideanSpace ℝ (Fin n)))
  mul_smul r s x := Subtype.ext (mul_smul (r : ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)))

@[simp] theorem coe_smul_nonzeroVec (r : Ioi (0 : ℝ)) (x : NonzeroVec n) :
    ((r • x : NonzeroVec n) : EuclideanSpace ℝ (Fin n)) =
      (r : ℝ) • (x : EuclideanSpace ℝ (Fin n)) :=
  rfl

private theorem norm_smul_nonzeroVec (r : Ioi (0 : ℝ)) (x : NonzeroVec n) :
    ‖((r • x : NonzeroVec n) : EuclideanSpace ℝ (Fin n))‖ =
      r * ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [coe_smul_nonzeroVec, norm_smul, Real.norm_eq_abs, abs_of_pos (coe_Ioi_pos r)]

instance : MeasurableConstSMul (Ioi (0 : ℝ)) (NonzeroVec n) :=
  ⟨fun r ↦ (measurable_subtypeVal.const_smul (r : ℝ)).subtype_mk⟩

/-- **Polar coordinates as a cross-section**: `(r, u) ↦ r u`, for `r > 0` and `u` on the unit
sphere. -/
def polarCrossSection :
    CrossSectionEquiv (Ioi (0 : ℝ)) (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (NonzeroVec n) where
  equiv := MeasurableEquiv.prodComm.trans
    (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm.toMeasurableEquiv
  equiv_mul g h u := Subtype.ext (by
    simp [MeasurableEquiv.prodComm, mul_smul])

theorem coe_polarCrossSection_sec (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (polarCrossSection.sec u : EuclideanSpace ℝ (Fin n)) = u := by
  simp [CrossSectionEquiv.sec, polarCrossSection, MeasurableEquiv.prodComm]

theorem norm_polarCrossSection_sec (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖(polarCrossSection.sec u : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [coe_polarCrossSection_sec]; exact norm_eq_of_mem_sphere u

/-- **Lebesgue measure in polar coordinates** integrates along the orbits of the scale group, with
weight `r ^ (n - 1)` and the surface measure on the sphere. -/
theorem hasOrbitIntegral_polar :
    HasOrbitIntegral (volume.comap Subtype.val : Measure (Ioi (0 : ℝ)))
      (fun r ↦ ENNReal.ofReal ((r : ℝ) ^ (n - 1)))
      (volume.comap Subtype.val : Measure (NonzeroVec n))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      polarCrossSection.sec polarCrossSection.basePart := by
  have h := polarCrossSection.hasOrbitIntegral (ρ := volume.comap Subtype.val)
    (χ := fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ (n - 1))) (by fun_prop)
    (τ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
  convert h using 1
  have hmp := measurePreserving_homeomorphUnitSphereProd
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
  rw [finrank_euclideanSpace_fin] at hmp
  have h1 : (volume.comap Subtype.val : Measure (Ioi (0 : ℝ))).withDensity
      (fun r ↦ ENNReal.ofReal ((r : ℝ) ^ (n - 1))) = volumeIoiPow (n - 1) := rfl
  rw [h1, ← Measure.prod_swap, Measure.map_map (by fun_prop) measurable_swap]
  exact (hmp.symm
    (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).toMeasurableEquiv).map_eq.symm

/-! ### Radial moments of the normal distribution -/

theorem integrableOn_pow_mul_exp (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * exp (-(1 / 2) * x ^ 2)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := k)
    (neg_one_lt_zero.trans_le k.cast_nonneg)
  simpa [Real.rpow_natCast] using this

theorem integral_pow_mul_exp (k : ℕ) :
    ∫ x in Ioi 0, x ^ k * exp (-(1 / 2) * x ^ 2) =
      (1 / 2) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) * Gamma (((k : ℝ) + 1) / 2) := by
  have := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := k) (b := 1 / 2) two_pos
    (neg_one_lt_zero.trans_le k.cast_nonneg) (by norm_num)
  simpa [Real.rpow_natCast] using this

theorem integral_pow_mul_exp_pos (k : ℕ) : 0 < ∫ x in Ioi 0, x ^ k * exp (-(1 / 2) * x ^ 2) := by
  rw [integral_pow_mul_exp]
  have : 0 < Gamma (((k : ℝ) + 1) / 2) := Gamma_pos_of_pos (by positivity)
  positivity

/-- Raising the power by two multiplies the radial moment by `k + 1`:
`∫ x^(k+2) e^{-x²/2} = (k + 1) ∫ x^k e^{-x²/2}`. -/
theorem integral_pow_add_two_mul_exp (k : ℕ) :
    ∫ x in Ioi 0, x ^ (k + 2) * exp (-(1 / 2) * x ^ 2) =
      (k + 1) * ∫ x in Ioi 0, x ^ k * exp (-(1 / 2) * x ^ 2) := by
  rw [integral_pow_mul_exp, integral_pow_mul_exp]
  have h1 : ((k + 2 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 2 := by push_cast; ring
  have h2 : (((k : ℝ) + 1) + 2) / 2 = ((k : ℝ) + 1) / 2 + 1 := by ring
  have h3 : -(((k : ℝ) + 1) + 2) / 2 = -((k : ℝ) + 1) / 2 + (-1) := by ring
  rw [h1, h2, h3, Real.Gamma_add_one (by positivity), Real.rpow_add (by norm_num),
    Real.rpow_neg_one]
  ring

/-! ### The normal scale model -/

/-- The scale group acts on variances by `σ • v = σ² v`. -/
@[instance_reducible]
def varianceAction : MulAction (Ioi (0 : ℝ)) ℝ where
  smul r a := (r : ℝ) ^ 2 * a
  one_smul a := by change ((1 : Ioi (0 : ℝ)) : ℝ) ^ 2 * a = a; simp
  mul_smul r s a := by
    change ((r : ℝ) * s) ^ 2 * a = (r : ℝ) ^ 2 * ((s : ℝ) ^ 2 * a)
    ring

attribute [local instance] varianceAction

theorem smul_variance (r : Ioi (0 : ℝ)) (a : ℝ) : r • a = (r : ℝ) ^ 2 * a := rfl

/-- The loss `(a / σ² - 1)²` for estimating the variance `σ²` by `a`. -/
def varianceLoss (σ : Ioi (0 : ℝ)) (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((a / (σ : ℝ) ^ 2 - 1) ^ 2)

theorem isInvariantLoss_varianceLoss : IsInvariantLoss (Ioi (0 : ℝ)) varianceLoss :=
  fun g σ a ↦ by
    have hg := (coe_Ioi_pos g).ne'
    have hσ := (coe_Ioi_pos σ).ne'
    simp only [varianceLoss, smul_variance, smul_eq_mul, coe_mul_Ioi]
    congr 2
    field_simp

theorem measurable_varianceLoss_one : Measurable (varianceLoss 1) := by
  unfold varianceLoss; fun_prop

/-- The `N(0, I)` density on the nonzero vectors of `ℝⁿ`. -/
def gaussianDensity (x : NonzeroVec n) : ℝ≥0∞ :=
  ENNReal.ofReal ((√(2 * π))⁻¹ ^ n * exp (-(1 / 2) * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2))

theorem measurable_gaussianDensity : Measurable (gaussianDensity (n := n)) := by
  unfold gaussianDensity; fun_prop

/-- The radial weight `(2π)^(-n/2) r^(n-1) e^(-r²/2)` of the `N(0, I)` density in polar
coordinates. -/
def radialWeight (n : ℕ) (x : ℝ) : ℝ := (√(2 * π))⁻¹ ^ n * (x ^ (n - 1) * exp (-(1 / 2) * x ^ 2))

/-- The law of the radius `‖X‖` up to the area of the sphere: the radial weight on `(0, ∞)`. -/
def radialMeasure (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (radialWeight n x)

/-- **The conditional risk** of the action `b` at a point `u` of the sphere is
`∫ (b r² - 1)² dν(r)`, where `ν` is the radial weight; it does not depend on `u`. -/
theorem condRisk_polar (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (b : ℝ) :
    condRisk polarCrossSection (volume.comap Subtype.val)
        (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ (n - 1))) gaussianDensity varianceLoss
        u b =
      ∫⁻ x, ENNReal.ofReal ((b * x ^ 2 - 1) ^ 2) ∂radialMeasure n := by
  rw [condRisk, radialMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by unfold radialWeight; fun_prop) (by fun_prop),
    ← lintegral_subtype_comap measurableSet_Ioi]
  refine lintegral_congr fun r ↦ ?_
  have hr := coe_Ioi_pos r
  have hb : b / ((r : ℝ)⁻¹) ^ 2 = b * (r : ℝ) ^ 2 := by field_simp
  simp only [Pi.mul_apply, varianceLoss, gaussianDensity, coe_inv_Ioi, norm_smul_nonzeroVec,
    norm_polarCrossSection_sec, mul_one, hb, radialWeight]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem radialWeight_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ radialWeight n x := by
  unfold radialWeight; positivity

theorem lintegral_ofReal_radialWeight_mul_ne_top (k : ℕ) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (radialWeight n x * x ^ k) ≠ ∞ := by
  refine (Integrable.lintegral_lt_top (IntegrableOn.congr_fun
    ((integrableOn_pow_mul_exp (n - 1 + k)).const_mul ((√(2 * π))⁻¹ ^ n)) (fun x _ ↦ ?_)
    measurableSet_Ioi)).ne
  simp only [radialWeight, pow_add]
  ring

instance : IsFiniteMeasure (radialMeasure n) :=
  isFiniteMeasure_withDensity (by simpa using lintegral_ofReal_radialWeight_mul_ne_top (n := n) 0)

theorem integrable_pow_radialMeasure (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2 * k)) (radialMeasure n) := by
  have hev (x : ℝ) : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
  rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Filter.Eventually.of_forall hev), radialMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by unfold radialWeight; fun_prop) (by fun_prop)]
  refine ne_of_eq_of_ne (lintegral_congr fun x ↦ ?_)
    (lintegral_ofReal_radialWeight_mul_ne_top (n := n) (2 * k))
  exact (ENNReal.ofReal_mul' (hev x)).symm

private theorem integrable_sq_sq_radialMeasure :
    Integrable (fun x : ℝ ↦ (x ^ 2) ^ 2) (radialMeasure n) := by
  simpa only [← pow_mul] using integrable_pow_radialMeasure (n := n) 2

/-- The moments of the radial weight. -/
theorem integral_pow_radialMeasure (k : ℕ) :
    ∫ x, x ^ k ∂radialMeasure n =
      (√(2 * π))⁻¹ ^ n * ∫ x in Ioi 0, x ^ (n - 1 + k) * exp (-(1 / 2) * x ^ 2) := by
  rw [radialMeasure, integral_withDensity_eq_integral_toReal_smul (by unfold radialWeight; fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (radialWeight_nonneg hx), smul_eq_mul]
  simp only [radialWeight, pow_add]
  ring

/-! ### Moments of the radial weight -/

private theorem radialMeasure_real_univ :
    (radialMeasure n).real univ =
      (√(2 * π))⁻¹ ^ n * ∫ x in Ioi 0, x ^ (n - 1) * exp (-(1 / 2) * x ^ 2) := by
  simpa using integral_pow_radialMeasure (n := n) 0

/-- The second and fourth radial moments relative to the total mass `ν(ℝ)`: `E‖X‖² = n` and
`E‖X‖⁴ = n (n + 2)`. -/
theorem integral_sq_radialMeasure [NeZero n] :
    ∫ x, x ^ 2 ∂radialMeasure n = n * (radialMeasure n).real univ := by
  rw [radialMeasure_real_univ, integral_pow_radialMeasure, integral_pow_add_two_mul_exp]
  push_cast [Nat.cast_sub (NeZero.one_le (n := n))]
  ring

theorem integral_sq_sq_radialMeasure [NeZero n] :
    ∫ x, (x ^ 2) ^ 2 ∂radialMeasure n = n * (n + 2) * (radialMeasure n).real univ := by
  simp_rw [← pow_mul]
  rw [radialMeasure_real_univ, integral_pow_radialMeasure,
    show n - 1 + 2 * 2 = (n - 1 + 2) + 2 by omega, integral_pow_add_two_mul_exp,
    integral_pow_add_two_mul_exp]
  push_cast [Nat.cast_sub (NeZero.one_le (n := n))]
  ring

theorem radialMeasure_real_univ_pos : 0 < (radialMeasure n).real univ := by
  rw [radialMeasure_real_univ]
  have := integral_pow_mul_exp_pos (n - 1)
  positivity

/-- The optimal multiple of `‖x‖²`: `∫ r² dν / ∫ r⁴ dν = E‖X‖² / E‖X‖⁴ = 1 / (n + 2)`. -/
theorem integral_sq_div_integral_sq_sq [NeZero n] :
    (∫ x, x ^ 2 ∂radialMeasure n) / (∫ x, (x ^ 2) ^ 2 ∂radialMeasure n) = 1 / (n + 2) := by
  rw [integral_sq_radialMeasure, integral_sq_sq_radialMeasure]
  have := radialMeasure_real_univ_pos (n := n)
  have : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  field_simp

/-- **`‖x‖² / (n + 2)` is the minimum risk equivariant estimator of a normal variance** under the
loss `(a / σ² - 1)²`, from one observation `X ∼ N(0, σ² I)` of `ℝⁿ` (`X ≠ 0` almost surely). -/
theorem isMRE_normSq_div [NeZero n] :
    IsMRE (Ioi (0 : ℝ)) varianceLoss
      (groupFamily ((volume.comap Subtype.val : Measure (NonzeroVec n)).withDensity
        gaussianDensity))
      (fun x ↦ ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (n + 2)) := by
  refine isMRE_of_ae_condRisk_le hasOrbitIntegral_polar measurable_gaussianDensity
    isInvariantLoss_varianceLoss measurable_varianceLoss_one (by fun_prop) (fun g x ↦ ?_)
    (Filter.Eventually.of_forall fun u b ↦ ?_)
  · rw [smul_variance, norm_smul_nonzeroVec]
    ring
  · rw [condRisk_polar, condRisk_polar, norm_polarCrossSection_sec]
    have := lintegral_mul_sub_one_sq_le (ν := radialMeasure n) (h := fun x ↦ x ^ 2)
      (by fun_prop) integrable_sq_sq_radialMeasure b
    rw [integral_sq_div_integral_sq_sq] at this
    simpa only [one_pow] using this

/-! ### Exact risks -/

/-- The risk of `x ↦ c ‖x‖²` is `ν(ℝ) τ(S) (n (n + 2) c² - 2 n c + 1)`. -/
theorem risk_mul_normSq [NeZero n] (c : ℝ) (θ : Ioi (0 : ℝ)) :
    risk varianceLoss
        (groupFamily ((volume.comap Subtype.val : Measure (NonzeroVec n)).withDensity
          gaussianDensity))
        (fun x ↦ c * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) θ =
      ENNReal.ofReal ((radialMeasure n).real univ * (n * (n + 2) * c ^ 2 - 2 * n * c + 1)) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ := by
  rw [risk_eq_lintegral_condRisk hasOrbitIntegral_polar measurable_gaussianDensity
    isInvariantLoss_varianceLoss measurable_varianceLoss_one (by fun_prop) (fun g x ↦ ?_) θ]
  · simp_rw [condRisk_polar, norm_polarCrossSection_sec, one_pow, mul_one]
    rw [lintegral_const, lintegral_mul_sub_one_sq_eq (h := fun x ↦ x ^ 2) (by fun_prop)
      integrable_sq_sq_radialMeasure, integral_sq_radialMeasure, integral_sq_sq_radialMeasure]
    congr 2
    ring
  · rw [smul_variance, norm_smul_nonzeroVec]
    ring

/-- `N(0, I)` is a probability distribution: the radial weight times the area of the sphere is
`1`. -/
theorem ofReal_radialMeasure_mul_toSphere [NeZero n] :
    ENNReal.ofReal ((radialMeasure n).real univ) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ = 1 := by
  -- the total mass of the density, computed in polar coordinates
  have h1 : ∫⁻ x, gaussianDensity x ∂(volume.comap Subtype.val : Measure (NonzeroVec n)) =
      ENNReal.ofReal ((radialMeasure n).real univ) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ := by
    rw [hasOrbitIntegral_polar.lintegral_eq _ measurable_gaussianDensity]
    -- the conditional risk of the action `0` is the total mass of the radial weight
    have hin (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        ∫⁻ g : Ioi (0 : ℝ), gaussianDensity (g • polarCrossSection.sec u) *
          ENNReal.ofReal ((g : ℝ) ^ (n - 1)) ∂(volume.comap Subtype.val) =
          ENNReal.ofReal ((radialMeasure n).real univ) := by
      simpa [condRisk, varianceLoss, ofReal_measureReal] using condRisk_polar u 0
    simp_rw [hin]
    rw [lintegral_const]
  -- the total mass of the density is `1`, by the Gaussian integral on `ℝⁿ`
  have h2 : ∫⁻ x, gaussianDensity x ∂(volume.comap Subtype.val : Measure (NonzeroVec n)) = 1 := by
    have hF : ∫⁻ x, gaussianDensity x ∂(volume.comap Subtype.val : Measure (NonzeroVec n)) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal ((√(2 * π))⁻¹ ^ n * exp (-(1 / 2) * ‖y‖ ^ 2)) := by
      conv_rhs => rw [← MeasureTheory.restrict_compl_singleton
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 0]
      exact lintegral_subtype_comap (measurableSet_singleton 0).compl
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal ((√(2 * π))⁻¹ ^ n * exp (-(1 / 2) * ‖y‖ ^ 2)))
    have hint : ∫ y : EuclideanSpace ℝ (Fin n), (√(2 * π))⁻¹ ^ n * exp (-(1 / 2) * ‖y‖ ^ 2) =
        1 := by
      rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num),
        finrank_euclideanSpace_fin, show π / (1 / 2) = 2 * π by ring, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
      convert Real.rpow_zero (2 * π) using 2
      ring
    rw [hF, ← ofReal_integral_eq_lintegral_ofReal
      (.of_integral_ne_zero (by rw [hint]; exact one_ne_zero))
      (Filter.Eventually.of_forall fun y ↦ by positivity), hint, ENNReal.ofReal_one]
  rw [← h1, h2]

/-- **The risk of `x ↦ c ‖x‖²`** for estimating `σ²` under the loss `(a / σ² - 1)²` is
`n (n + 2) c² - 2 n c + 1`, at every `σ`. -/
theorem risk_mul_normSq_eq [NeZero n] (c : ℝ) (θ : Ioi (0 : ℝ)) :
    risk varianceLoss
        (groupFamily ((volume.comap Subtype.val : Measure (NonzeroVec n)).withDensity
          gaussianDensity))
        (fun x ↦ c * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) θ =
      ENNReal.ofReal (n * (n + 2) * c ^ 2 - 2 * n * c + 1) := by
  rw [risk_mul_normSq, ENNReal.ofReal_mul measureReal_nonneg, mul_comm (ENNReal.ofReal _),
    mul_assoc, ofReal_radialMeasure_mul_toSphere, mul_one]

/-! ### The maximum likelihood estimator -/

/-- Lebesgue measure on the nonzero vectors of `ℝⁿ` is relatively invariant under scaling, with
multiplier `r ↦ rⁿ`. -/
theorem isRelInvariant_volume_nonzeroVec :
    IsRelInvariant (volume.comap Subtype.val : Measure (NonzeroVec n))
      (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ n)) := fun r A ↦ by
  have hemb : MeasurableEmbedding (Subtype.val : NonzeroVec n → EuclideanSpace ℝ (Fin n)) :=
    MeasurableEmbedding.subtypeVal (measurableSet_singleton 0).compl
  have himg : Subtype.val '' (r • A) = (r : ℝ) • (Subtype.val '' A) := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    rfl
  rw [hemb.comap_apply, hemb.comap_apply, himg, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos (coe_Ioi_pos r) n)]

/-- The likelihood: the density of `N(0, σ² I)` with respect to Lebesgue measure. -/
def likelihood (σ : Ioi (0 : ℝ)) (x : NonzeroVec n) : ℝ≥0∞ :=
  ENNReal.ofReal (((σ : ℝ)⁻¹) ^ n) * gaussianDensity (σ⁻¹ • x)

/-- The model `σ X`, `X ∼ N(0, I)`, has the density `likelihood σ`. -/
theorem groupFamily_eq_withDensity (σ : Ioi (0 : ℝ)) :
    groupFamily ((volume.comap Subtype.val : Measure (NonzeroVec n)).withDensity
      gaussianDensity) σ =
      (volume.comap Subtype.val : Measure (NonzeroVec n)).withDensity (likelihood σ) :=
  isRelInvariant_volume_nonzeroVec.map_smul_withDensity measurable_gaussianDensity σ

/-- The maximum likelihood estimator `σ̂(x) = ‖x‖ / √n` of the scale. -/
def scaleMLE [NeZero n] (x : NonzeroVec n) : Ioi (0 : ℝ) :=
  ⟨‖(x : EuclideanSpace ℝ (Fin n))‖ / √n, by
    have : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := Set.mem_compl_singleton_iff.1 x.property
    have : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    exact Set.mem_Ioi.2 (by positivity)⟩

theorem coe_scaleMLE [NeZero n] (x : NonzeroVec n) :
    (scaleMLE x : ℝ) = ‖(x : EuclideanSpace ℝ (Fin n))‖ / √n := rfl

private theorem mul_exp_one_sub_sq_div_two_eq {s : ℝ} (hs : 0 < s) :
    s * exp ((1 - s ^ 2) / 2) = exp (log s + (1 - s ^ 2) / 2) := by
  rw [Real.exp_add, Real.exp_log hs]

/-- `s e^((1 - s²)/2) ≤ 1` for `s > 0`, from `log t ≤ t - 1` at `t = s²`. -/
theorem mul_exp_one_sub_sq_div_two_le {s : ℝ} (hs : 0 < s) :
    s * exp ((1 - s ^ 2) / 2) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (pow_pos hs 2)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  rw [mul_exp_one_sub_sq_div_two_eq hs, Real.exp_le_one_iff]
  linarith

/-- `s e^((1 - s²)/2) < 1` for `s > 0`, `s ≠ 1`: equality holds only at `s = 1`. -/
theorem mul_exp_one_sub_sq_div_two_lt {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    s * exp ((1 - s ^ 2) / 2) < 1 := by
  have h := Real.log_lt_sub_one_of_pos (pow_pos hs 2)
    (mt (pow_eq_one_iff_of_nonneg hs.le two_ne_zero).1 hs1)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  rw [mul_exp_one_sub_sq_div_two_eq hs, Real.exp_lt_one_iff]
  linarith

/-- The likelihood relative to its value at `σ̂`:
`L(σ) = L(σ̂) (s e^((1 - s²)/2))ⁿ` with `s = σ̂ / σ`. -/
theorem likelihood_eq [NeZero n] (σ : Ioi (0 : ℝ)) (x : NonzeroVec n) :
    likelihood σ x = likelihood (scaleMLE x) x *
      ENNReal.ofReal (((scaleMLE x : ℝ) / σ * exp ((1 - ((scaleMLE x : ℝ) / σ) ^ 2) / 2)) ^ n) := by
  have hσ := coe_Ioi_pos σ
  have hm := coe_Ioi_pos (scaleMLE x)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have ha : ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = n * (scaleMLE x : ℝ) ^ 2 := by
    rw [coe_scaleMLE, div_pow, Real.sq_sqrt hn.le]
    field_simp
  have hnorm (r : Ioi (0 : ℝ)) : ‖((r⁻¹ • x : NonzeroVec n) : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (r : ℝ) ^ 2 := by
    rw [norm_smul_nonzeroVec, coe_inv_Ioi]
    field_simp
  simp only [likelihood, gaussianDensity, hnorm, ha]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, ← Real.exp_natCast_mul]
  set m : ℝ := (scaleMLE x : ℝ)
  set t : ℝ := (σ : ℝ)
  have : (t⁻¹) ^ n = (m⁻¹) ^ n * (m / t) ^ n := by
    rw [← mul_pow]; congr 1; field_simp
  rw [this]
  have hexp : exp (-(1 / 2) * (n * m ^ 2 / t ^ 2)) =
      exp (-(1 / 2) * (n * m ^ 2 / m ^ 2)) * exp ((n : ℕ) * ((1 - (m / t) ^ 2) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hexp]
  ring

/-- **`σ̂ = ‖x‖ / √n` is the unique maximum likelihood estimator of `σ`.** -/
theorem isMLE_scaleMLE [NeZero n] : IsMLE likelihood (scaleMLE (n := n)) := fun x ↦ by
  have hs (σ : Ioi (0 : ℝ)) : 0 < (scaleMLE x : ℝ) / σ := div_pos (coe_Ioi_pos _) (coe_Ioi_pos σ)
  refine ⟨fun σ ↦ ?_, fun σ hσ ↦ ?_⟩
  · rw [likelihood_eq σ x]
    refine mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (pow_le_one₀ ?_
      (mul_exp_one_sub_sq_div_two_le (hs σ))))
    have := hs σ
    positivity
  · by_contra hne
    have hs1 : (scaleMLE x : ℝ) / σ ≠ 1 := fun h ↦
      hne (Subtype.ext ((div_eq_one_iff_eq (coe_Ioi_pos σ).ne').1 h).symm)
    have hlt : ENNReal.ofReal (((scaleMLE x : ℝ) / σ *
        exp ((1 - ((scaleMLE x : ℝ) / σ) ^ 2) / 2)) ^ n) < 1 := by
      have := hs σ
      exact ENNReal.ofReal_lt_one.2 (pow_lt_one₀ (by positivity)
        (mul_exp_one_sub_sq_div_two_lt (hs σ) hs1) (NeZero.ne n))
    have hpos : likelihood (scaleMLE x) x ≠ 0 := by
      have := coe_Ioi_pos (scaleMLE x)
      simp only [likelihood, gaussianDensity, ne_eq, mul_eq_zero, ENNReal.ofReal_eq_zero, not_or,
        not_le]
      constructor <;> positivity
    have hfin : likelihood (scaleMLE x) x ≠ ∞ := by
      simp [likelihood, gaussianDensity, ENNReal.mul_eq_top]
    have hle := hσ (scaleMLE x)
    rw [likelihood_eq σ x] at hle
    exact hle.not_gt ((ENNReal.mul_lt_mul_right hpos hfin hlt).trans_eq (mul_one _))

/-- **The MLE is equivariant**, by the general theorem `isEquivariantMap_of_isMLE` (the likelihood
transforms with the multiplier `r ↦ rⁿ`): `σ̂(r x) = r σ̂(x)`. -/
theorem isEquivariantMap_scaleMLE [NeZero n] :
    IsEquivariantMap (Ioi (0 : ℝ)) (scaleMLE (n := n)) := by
  refine isEquivariantMap_of_isMLE (χ := fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ n))
    (fun g ↦ (ENNReal.ofReal_pos.2 (pow_pos (coe_Ioi_pos g) n)).ne')
    (fun g ↦ ENNReal.ofReal_ne_top) (fun g θ x ↦ ?_) isMLE_scaleMLE
  have hg := coe_Ioi_pos g
  have hθ := coe_Ioi_pos θ
  have h1 : (g • θ)⁻¹ • g • x = θ⁻¹ • x := by
    rw [smul_smul, smul_eq_mul, mul_inv_rev, inv_mul_cancel_right]
  simp only [likelihood, h1]
  rw [mul_right_comm, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 (coe_Ioi_pos _).le) n)]
  congr 2
  simp only [smul_eq_mul, coe_mul_Ioi]
  rw [← mul_pow]
  congr 1
  field_simp

/-- The plug-in maximum likelihood estimator of the variance is `σ̂² = ‖x‖² / n`. -/
theorem scaleMLE_smul_one [NeZero n] (x : NonzeroVec n) :
    scaleMLE x • (1 : ℝ) = 1 / n * ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [smul_variance, coe_scaleMLE, div_pow, Real.sq_sqrt hn.le]
  ring

/-- The MRE estimator `‖x‖² / (n + 2)` has constant risk `2 / (n + 2)`. -/
theorem risk_normSq_div_add_two [NeZero n] (θ : Ioi (0 : ℝ)) :
    risk varianceLoss
        (groupFamily ((volume.comap Subtype.val : Measure (NonzeroVec n)).withDensity
          gaussianDensity))
        (fun x ↦ ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (n + 2)) θ =
      ENNReal.ofReal (2 / (n + 2)) := by
  simp_rw [div_eq_inv_mul, risk_mul_normSq_eq]
  congr 1
  field_simp
  ring

/-- The maximum likelihood estimator `‖x‖² / n` has constant risk `2 / n`. -/
theorem risk_scaleMLE [NeZero n] (θ : Ioi (0 : ℝ)) :
    risk varianceLoss
        (groupFamily ((volume.comap Subtype.val : Measure (NonzeroVec n)).withDensity
          gaussianDensity))
        (fun x ↦ scaleMLE x • (1 : ℝ)) θ = ENNReal.ofReal (2 / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  simp_rw [scaleMLE_smul_one]
  rw [risk_mul_normSq_eq]
  congr 1
  field_simp
  ring

/-- **The MRE estimator strictly dominates the maximum likelihood estimator**: for every `σ`,
the risk `2 / (n + 2)` of `‖x‖² / (n + 2)` is smaller than the risk `2 / n` of the MLE
`‖x‖² / n`. -/
theorem risk_normSq_div_add_two_lt_risk_scaleMLE [NeZero n] (θ : Ioi (0 : ℝ)) :
    risk varianceLoss
        (groupFamily ((volume.comap Subtype.val : Measure (NonzeroVec n)).withDensity
          gaussianDensity))
        (fun x ↦ ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (n + 2)) θ <
      risk varianceLoss
        (groupFamily ((volume.comap Subtype.val : Measure (NonzeroVec n)).withDensity
          gaussianDensity))
        (fun x ↦ scaleMLE x • (1 : ℝ)) θ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [risk_normSq_div_add_two, risk_scaleMLE, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  exact div_lt_div_of_pos_left two_pos hn (by linarith)

end NormalVariance

end ProbabilityTheory.PitmanEstimatorExamples
