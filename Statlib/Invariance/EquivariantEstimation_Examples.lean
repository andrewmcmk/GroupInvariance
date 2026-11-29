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
  under translation, so the risk of every translation-equivariant estimator (for example `X`
  itself) is constant in `μ`.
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

/-! ### Normal mean under squared error -/

/-- Squared error loss `(a - μ)²`. -/
def sqLoss (μ a : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((a - μ) ^ 2)

theorem isAddInvariantLoss_sqLoss : IsAddInvariantLoss ℝ sqLoss := fun g μ a ↦ by
  simp only [sqLoss, vadd_eq_add]
  ring_nf

theorem isAddEquivariantFamily_gaussianReal (v : ℝ≥0) :
    IsAddEquivariantFamily ℝ (fun μ : ℝ ↦ gaussianReal μ v) := fun g μ ↦ by
  simp only [vadd_eq_add, gaussianReal_map_const_add, add_comm μ g]

/-- Estimating a normal mean under squared error is a translation-invariant decision problem. -/
theorem isAddInvariantDecisionProblem_normalMean (v : ℝ≥0) :
    IsAddInvariantDecisionProblem ℝ (fun μ : ℝ ↦ gaussianReal μ v) sqLoss :=
  ⟨isAddEquivariantFamily_gaussianReal v, isAddInvariantLoss_sqLoss⟩

/-- The risk of the estimator `X` of a normal mean does not depend on `μ`. -/
example (v : ℝ≥0) (μ μ' : ℝ) :
    risk sqLoss (fun μ : ℝ ↦ gaussianReal μ v) id μ =
      risk sqLoss (fun μ : ℝ ↦ gaussianReal μ v) id μ' :=
  (isAddInvariantDecisionProblem_normalMean v).risk_eq_of_isPretransitive
    isAddEquivariantMap_id μ μ'

/-! ### Location–scale model under standardized squared error -/

open LocScale LocationScaleExamples

/-- The standardized squared error `(a - μ)² / σ²` for estimating `μ` with `θ = (μ, σ)`. -/
def standardizedSqLoss (θ : LocScale) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((a - θ.loc) ^ 2 / θ.scale ^ 2)

theorem isInvariantLoss_standardizedSqLoss :
    IsInvariantLoss LocScale standardizedSqLoss := fun g θ a ↦ by
  have hb := g.scale_pos.ne'
  have hs := θ.scale_pos.ne'
  simp only [standardizedSqLoss, smul_def, smul_eq_mul, mul_loc, mul_scale]
  congr 1
  field_simp
  ring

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
  simp only [gaussianPDFReal, sub_self]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have : 0 ≤ (x - μ) ^ 2 / (2 * v) := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div]
  linarith [neg_div (2 * (v : ℝ)) ((x - μ) ^ 2)]

theorem eq_of_gaussianPDF_le {v : ℝ≥0} (hv : v ≠ 0) {μ x : ℝ}
    (h : gaussianPDF x v x ≤ gaussianPDF μ v x) : μ = x := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.property (Ne.symm (by exact_mod_cast hv))
  have hc : 0 < (√(2 * Real.pi * v))⁻¹ := by positivity
  rw [gaussianPDF, gaussianPDF, ENNReal.ofReal_le_ofReal_iff (gaussianPDFReal_nonneg _ _ _)] at h
  simp only [gaussianPDFReal, sub_self] at h
  have h' := le_of_mul_le_mul_left h hc
  rw [Real.exp_le_exp] at h'
  have h0 : 0 ≤ -(x - μ) ^ 2 / (2 * v) := by simpa using h'
  rcases div_nonneg_iff.1 h0 with ⟨h1, -⟩ | ⟨-, h1⟩
  · have hsq : (x - μ) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have := (pow_eq_zero_iff two_ne_zero).1 hsq
    linarith
  · linarith

theorem gaussianPDF_vadd_vadd (v : ℝ≥0) (g μ x : ℝ) :
    gaussianPDF (g +ᵥ μ) v (g +ᵥ x) * 1 = gaussianPDF μ v x := by
  simp only [vadd_eq_add, mul_one, gaussianPDF, gaussianPDFReal]
  congr 3
  ring

/-- **The MLE of a normal mean is equivariant**, by the general theorem: the likelihood transforms
by Eaton's rule with multiplier `1`, and `μ = x` is its unique maximizer. -/
example {v : ℝ≥0} (hv : v ≠ 0) : IsAddEquivariantMap ℝ (id : ℝ → ℝ) :=
  isAddEquivariantMap_of_isMLE (p := fun μ x ↦ gaussianPDF μ v x) (χ := fun _ ↦ 1)
    (fun _ ↦ one_ne_zero) (fun _ ↦ ENNReal.one_ne_top) (gaussianPDF_vadd_vadd v)
    fun x ↦ ⟨fun μ ↦ gaussianPDF_le_self v μ x, fun _ hμ ↦ eq_of_gaussianPDF_le hv (hμ x)⟩

end ProbabilityTheory.EquivariantEstimationExamples
