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
compact, so the compact minimax theorem does not apply. With the general window bound of
`Statlib.Invariance.HuntSteinEstimation`:

* the windows `C_j = {|a| ≤ j, |log b| ≤ j}` satisfy the strong Følner condition with the Følner
  boxes of `AmenabilityExamples.isFoelner_lsBox`
  (`AmenabilityExamples.tendsto_rightHaar_lsInner_div`);
* on each window the conditional risk of the action `b` is the weighted least squares risk
  `∫_{C_j} (σ b + μ)² w(μ, σ)` (`LocationScalePitman.condRisk_ls`); the window minimizers converge
  to the Pitman offset, and by Fatou's lemma the risk of the Pitman estimator is at most the
  supremum of the integrated minimal window risks (`lintegral_lsq_le_iSup_lintegral_iInf`).

Hence **the location–scale Pitman estimator is minimax** (`risk_lsPitman_le_iSup_risk`):
no measurable estimator has a smaller maximum risk.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory.HuntSteinEstimationExamples

open LocScale LocationScalePitman AmenabilityExamples EquivariantEstimationExamples

variable {m : ℕ}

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
  refine risk_le_iSup_risk_of_windows hasOrbitIntegral_ls hf (by fun_prop)
    isInvariantLoss_standardizedSqLoss (measurable_standardizedSqLoss 1) (ρR := rightHaar)
    measurableSet_lsBox rightHaar_lsBox_ne_zero rightHaar_lsBox_ne_top (C := lsWindow)
    (S := lsInner) measurableSet_lsWindow measurableSet_lsInner
    (fun j k h hh c hc ↦ mul_inv_mem_lsBox hh hc) tendsto_rightHaar_lsInner_div
    (measurable_lsPitman hf) (isEquivariantMap_lsPitman f) ?_ hδ θ
  -- the window risks approach the conditional risk of the Pitman estimator: least squares with
  -- `u = σ` and `v = μ` against the orbit weights
  refine le_of_eq_of_le (lintegral_congr fun y ↦ ?_) ((lintegral_lsq_le_iSup_lintegral_iInf
    (measurable_lsWeight_uncurry hf) measurable_scale measurable_loc hw measurableSet_lsWindow
    eventually_mem_lsWindow).trans_eq ?_)
  · rw [lsPitman_sec, condRisk_ls f hf, lsOffset]
  · simp_rw [condRisk_ls f hf, restrict_withDensity (measurableSet_lsWindow _)]

end ProbabilityTheory.HuntSteinEstimationExamples
