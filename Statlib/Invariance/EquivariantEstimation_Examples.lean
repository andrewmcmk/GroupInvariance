/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.EquivariantEstimation
public import Statlib.Invariance.LocationScale_Examples

/-!
# Examples of invariant decision problems

* **Normal mean, squared error.** Estimating `μ` from `X ∼ N(μ, v)` under `(a - μ)²` is invariant
  under the translation group `Multiplicative ℝ`, so the risk of every translation-equivariant
  estimator (for example `X` itself) is constant in `μ`.
* **Location–scale, standardized squared error.** Estimating `μ` from an i.i.d. sample of
  `N(μ, σ²)` under `(a - μ)² / σ²` is invariant under the location–scale group, which acts on the
  action space `ℝ` by `a ↦ b a + c`. The sample mean is equivariant, so its risk is constant in
  `(μ, σ)`.
* **The maximum likelihood estimator is equivariant.** For the normal location family the
  likelihood `μ ↦ φ_μ(x)` has the unique maximizer `μ = x`; Eaton's density rule then gives the
  equivariance of the MLE abstractly.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.EquivariantEstimationExamples

open TransformationFamiliesExamples

/-! ### Normal mean under squared error -/

/-- Estimating a normal mean under squared error is an invariant decision problem for the
translation group `Multiplicative ℝ`. -/
theorem isInvariantDecisionProblem_normalMean (v : ℝ≥0) :
    IsInvariantDecisionProblem (Multiplicative ℝ) (fun μ : ℝ ↦ gaussianReal μ v)
      squaredErrorLoss :=
  ⟨isEquivariantFamily_gaussianReal v, isInvariantLoss_squaredErrorLoss⟩

/-- The risk of the estimator `X` of a normal mean does not depend on `μ`. -/
example (v : ℝ≥0) (μ μ' : ℝ) :
    risk squaredErrorLoss (fun μ : ℝ ↦ gaussianReal μ v) id μ =
      risk squaredErrorLoss (fun μ : ℝ ↦ gaussianReal μ v) id μ' :=
  (isInvariantDecisionProblem_normalMean v).risk_eq_of_isPretransitive
    isEquivariantMap_id μ μ'

/-! ### Location–scale model under standardized squared error -/

open LocScale LocationScaleExamples

/-- The standardized squared error `(a - μ)² / σ²` for estimating `μ` with `θ = (μ, σ)`. -/
def standardizedSqLoss (θ : LocScale) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((a - θ.loc) ^ 2 / θ.scale ^ 2)

theorem isInvariantLoss_standardizedSqLoss :
    IsInvariantLoss LocScale standardizedSqLoss := fun g θ a ↦ by
  have hb := g.scale_pos.ne'
  simp only [standardizedSqLoss, smul_def, smul_eq_mul, mul_loc, mul_scale]
  congr 1
  field_simp
  ring

@[fun_prop]
theorem measurable_standardizedSqLoss (θ : LocScale) : Measurable (standardizedSqLoss θ) := by
  unfold standardizedSqLoss; fun_prop

/-- Estimating `μ` from an i.i.d. normal sample under standardized squared error is an invariant
decision problem for the location–scale group. -/
theorem isInvariantDecisionProblem_locScale (n : ℕ) :
    IsInvariantDecisionProblem LocScale
      (fun θ ↦ Measure.pi fun _ : Fin (n + 1) ↦ gaussianLocScale θ)
      standardizedSqLoss :=
  ⟨isEquivariantFamily_gaussianLocScale_pi (n + 1), isInvariantLoss_standardizedSqLoss⟩

/-- The sample mean is equivariant for the location–scale group. -/
theorem isEquivariantMap_sampleMean (n : ℕ) :
    IsEquivariantMap LocScale (sampleMean (n := n)) := fun g x ↦ by
  rw [sampleMean_smul, smul_def]

/-- **The risk of the sample mean is constant** in `(μ, σ)` under standardized squared error. -/
example (n : ℕ) (θ θ' : LocScale) :
    risk standardizedSqLoss (fun θ ↦ Measure.pi fun _ : Fin (n + 1) ↦ gaussianLocScale θ)
        sampleMean θ =
      risk standardizedSqLoss (fun θ ↦ Measure.pi fun _ : Fin (n + 1) ↦ gaussianLocScale θ)
        sampleMean θ' :=
  (isInvariantDecisionProblem_locScale n).risk_eq_of_isPretransitive
    (isEquivariantMap_sampleMean n) θ θ'

/-! ### The maximum likelihood estimator of a normal mean -/

theorem gaussianPDF_le_self (v : ℝ≥0) (μ x : ℝ) : gaussianPDF μ v x ≤ gaussianPDF x v x := by
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [gaussianPDFReal, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero, mul_one]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))

theorem eq_of_gaussianPDF_le {v : ℝ≥0} (hv : v ≠ 0) {μ x : ℝ}
    (h : gaussianPDF x v x ≤ gaussianPDF μ v x) : μ = x := by
  have hv' : (0 : ℝ) < v := by positivity
  rw [gaussianPDF, gaussianPDF, ENNReal.ofReal_le_ofReal_iff (gaussianPDFReal_nonneg _ _ _)] at h
  simp only [gaussianPDFReal, sub_self] at h
  have h' := Real.exp_le_exp.1 (le_of_mul_le_mul_left h (by positivity))
  rw [div_le_div_iff_of_pos_right (by positivity)] at h'
  nlinarith [sq_nonneg (x - μ)]

/-- **The MLE of a normal mean is equivariant**, by the general theorem: the likelihood transforms
by Eaton's rule with multiplier `1`, and `μ = x` is its unique maximizer. -/
example {v : ℝ≥0} (hv : v ≠ 0) : IsEquivariantMap (Multiplicative ℝ) (id : ℝ → ℝ) :=
  isEquivariantMap_of_isMLE (p := fun μ x ↦ gaussianPDF μ v x) (χ := fun _ ↦ 1)
    (fun _ ↦ one_ne_zero) (fun _ ↦ ENNReal.one_ne_top)
    (fun g μ x ↦ by rw [mul_one, ← toAdd_vadd, ← toAdd_vadd, vadd_eq_add, vadd_eq_add, gaussianPDF,
      gaussianPDF, add_comm g.toAdd x, gaussianPDFReal_add, add_sub_cancel_left])
    fun x ↦ ⟨fun μ ↦ gaussianPDF_le_self v μ x, fun _ hμ ↦ eq_of_gaussianPDF_le hv (hμ x)⟩

end ProbabilityTheory.EquivariantEstimationExamples
