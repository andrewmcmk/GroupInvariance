/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.Minimax
public import Statlib.Invariance.PitmanEstimator_Examples

/-!
# Examples: minimaxity of the Pitman estimator

**The normal mean.** For `n + 1` independent observations from `N(θ, 1)` (with `θ` in the
translation group `Multiplicative ℝ`), the Pitman estimator is the sample mean `x̄`
(`PitmanEstimatorExamples.pitman_stdNormalDensity`), so `x̄` is minimax under squared error loss:
**no measurable estimator has a smaller maximum risk** (`risk_mean_le_iSup_risk`). Combined with
minimum risk equivariance (`PitmanEstimatorExamples.isMRE_sampleMean`), `x̄` is the best estimator
both among equivariant ones and in the minimax sense.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Multiplicative
open scoped ENNReal

namespace ProbabilityTheory.MinimaxExamples

open CrossSectionExamples PitmanEstimatorExamples TransformationFamiliesExamples

variable {n : ℕ}

/-- **The sample mean is minimax** for the mean of `N(θ, 1)` under squared error loss: its
(constant) risk is at most the maximum risk of every measurable estimator. -/
theorem risk_mean_le_iSup_risk {δ : (Fin (n + 1) → ℝ) → ℝ} (hδ : Measurable δ)
    (θ : Multiplicative ℝ) :
    risk (squaredErrorLoss ∘ toAdd)
        (groupFamily ((volume : Measure (Fin (n + 1) → ℝ)).withDensity stdNormalDensity))
        sampleMean θ ≤
      ⨆ θ', risk (squaredErrorLoss ∘ toAdd)
        (groupFamily ((volume : Measure (Fin (n + 1) → ℝ)).withDensity stdNormalDensity))
        δ θ' := by
  rw [← pitman_stdNormalDensity]
  exact translationCrossSection.risk_pitman_le_iSup_risk hasOrbitIntegral_volume
    measurable_stdNormalDensity (Eventually.of_forall stdNormalDensity_orbit_ne_top) hδ θ

/-- No estimator improves on the sample mean uniformly: if `δ` has risk at most `c` everywhere,
then so does `x̄`. -/
example {δ : (Fin (n + 1) → ℝ) → ℝ} (hδ : Measurable δ) {c : ℝ≥0∞}
    (hc : ∀ θ, risk (squaredErrorLoss ∘ toAdd)
      (groupFamily ((volume : Measure (Fin (n + 1) → ℝ)).withDensity stdNormalDensity)) δ θ ≤
        c)
    (θ : Multiplicative ℝ) :
    risk (squaredErrorLoss ∘ toAdd)
      (groupFamily ((volume : Measure (Fin (n + 1) → ℝ)).withDensity stdNormalDensity))
      sampleMean θ ≤ c :=
  (risk_mean_le_iSup_risk hδ θ).trans (iSup_le hc)

end ProbabilityTheory.MinimaxExamples
