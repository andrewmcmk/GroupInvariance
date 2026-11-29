/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.MinimumRiskEquivariant
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Example: minimum risk equivariant estimation of a location parameter

One observation `X` with density `f (x - θ)`, `θ ∈ ℝ`, and an invariant loss `ℓ θ a = L (a - θ)`.
Here `ℝ` acts on itself freely with the trivial cross-section `{0}`, Lebesgue measure integrates
along the single orbit, and the conditional risk of the action `b` is `∫ L (b + g) f g dg`, the risk
of the estimator `X + b` under `θ = 0`. Hence (Lehmann–Casella, Section 3.1):

**If `a` minimizes `b ↦ ∫ L (b + g) f g dg`, then `X + a` is minimum risk equivariant.**

For squared error the minimizer is `a = -E₀ X`, so the MRE estimator is `X - E₀ X`; the Pitman
estimator for samples of any size is treated in `Statlib.Invariance.PitmanEstimator`.

We also check that the generalized posterior risk for the Lebesgue (right Haar) prior is, up to the
factor `Δ = 1`, the conditional risk recentred at `x`.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.MinimumRiskEquivariantExamples

/-- The trivial cross-section of `ℝ` acting on itself by translation: `(g, ()) ↦ g`. -/
def realCrossSection : AddCrossSectionEquiv ℝ Unit ℝ where
  equiv := MeasurableEquiv.prodPUnit
  equiv_add _ _ _ := rfl

@[simp] theorem realCrossSection_sec (y : Unit) : realCrossSection.sec y = 0 := rfl

@[simp] theorem realCrossSection_groupPart (x : ℝ) : realCrossSection.groupPart x = x := rfl

/-- Lebesgue measure integrates along the single orbit of `ℝ` acting on itself. -/
theorem hasAddOrbitIntegral_realCrossSection :
    HasAddOrbitIntegral (volume : Measure ℝ) (fun _ ↦ 1) volume (dirac ())
      realCrossSection.sec realCrossSection.basePart where
  measurable_section := realCrossSection.measurable_sec
  measurable_base := realCrossSection.measurable_basePart
  base_vadd := realCrossSection.basePart_vadd
  base_section := realCrossSection.basePart_sec
  lintegral_eq F _ := by
    rw [lintegral_dirac]
    simp [vadd_eq_add]

/-- A loss of the form `L (a - θ)` is translation invariant. -/
theorem isAddInvariantLoss_sub (L : ℝ → ℝ≥0∞) :
    IsAddInvariantLoss ℝ (fun θ a : ℝ ↦ L (a - θ)) := fun g θ a ↦ by
  simp only [vadd_eq_add, add_sub_add_left_eq_sub]

/-- The conditional risk of the action `b` is `∫ L (b + g) f g dg`. -/
theorem addCondRisk_eq (L : ℝ → ℝ≥0∞) (f : ℝ → ℝ≥0∞) (b : ℝ) :
    addCondRisk realCrossSection volume (fun _ ↦ 1) f (fun θ a : ℝ ↦ L (a - θ)) () b =
      ∫⁻ g, L (b + g) * f g := by
  simp [addCondRisk, vadd_eq_add, sub_neg_eq_add]

/-- **MRE estimation of a location parameter from one observation** (Lehmann–Casella, Section
3.1). If `a` minimizes `b ↦ ∫ L (b + g) f g dg`, then `X + a` is minimum risk equivariant for the
location family with density `f (x - θ)` and loss `L (a - θ)`. -/
theorem isAddMRE_add_const {L : ℝ → ℝ≥0∞} (hL : Measurable L) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {a : ℝ} (ha : ∀ b, ∫⁻ g, L (a + g) * f g ≤ ∫⁻ g, L (b + g) * f g) :
    IsAddMRE ℝ (fun θ a : ℝ ↦ L (a - θ)) (addGroupFamily ((volume : Measure ℝ).withDensity f))
      (fun x ↦ x + a) := by
  refine isAddMRE_of_ae_addCondRisk_le hasAddOrbitIntegral_realCrossSection hf
    (isAddInvariantLoss_sub L) (by simpa using hL) (by fun_prop) (fun g x ↦ ?_)
    (Filter.Eventually.of_forall fun y b ↦ ?_)
  · simp only [vadd_eq_add]; ring
  · obtain rfl : y = () := rfl
    simpa [addCondRisk_eq] using ha b

/-- The generalized posterior risk for the Lebesgue prior is the conditional risk recentred at the
observation (here `Δ = 1` and `χ = 1`). -/
example {L : ℝ → ℝ≥0∞} {f : ℝ → ℝ≥0∞} (x b : ℝ) :
    addGenPosteriorRisk (volume : Measure ℝ) (fun _ ↦ 1) f (fun θ a : ℝ ↦ L (a - θ)) x b =
      addModularCharacterFun x * (1 * addCondRisk realCrossSection volume (fun _ ↦ 1) f
        (fun θ a : ℝ ↦ L (a - θ)) () (-x +ᵥ b)) := by
  simpa using addGenPosteriorRisk_eq (e := realCrossSection) (isAddInvariantLoss_sub L)
    (fun _ _ ↦ (one_mul 1).symm) (fun _ ↦ ENNReal.one_ne_top) x b

end ProbabilityTheory.MinimumRiskEquivariantExamples
