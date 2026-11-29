/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.LocationScaleHaar

/-!
# Examples: the Haar measures of the location–scale group

* The box `{(a, b) : 0 ≤ a ≤ 1, 1 ≤ b ≤ 2}` has right Haar measure `∫₁² db / b = log 2`.
* Right translating by the scaling `x ↦ 2 x` doubles left Haar measure, so `Δ = 2` there.
* Inversion exchanges the left and right Haar measures.
* The right Haar measure is the prior `dμ dσ / σ` on the parameter `(μ, σ)` of a location–scale
  family, while the left Haar measure is `dμ dσ / σ²`.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace ProbabilityTheory.LocationScaleHaarExamples

open LocScale

/-- The box `{g : 0 ≤ g.loc ≤ 1, 1 ≤ g.scale ≤ 2}`. -/
def box : Set LocScale := {g | g.loc ∈ Icc 0 1 ∧ g.scale ∈ Icc 1 2}

theorem measurableSet_box : MeasurableSet box :=
  (measurable_loc measurableSet_Icc).inter (measurable_scale measurableSet_Icc)

/-- In logarithmic coordinates the box is the rectangle `[0, 1] × [0, log 2]`. -/
theorem logCoords_symm_preimage_box :
    logCoords.symm ⁻¹' box = Icc 0 1 ×ˢ Icc 0 (Real.log 2) := by
  ext p
  simp only [box, mem_preimage, mem_ofPred_eq, logCoords_symm_apply_loc,
    logCoords_symm_apply_scale, mem_prod, mem_Icc, Real.one_le_exp_iff]
  rw [← Real.le_log_iff_exp_le two_pos]

/-- **The right Haar measure of the box is `∫₁² db / b = log 2`.** -/
theorem rightHaar_box : rightHaar box = ENNReal.ofReal (Real.log 2) := by
  rw [rightHaar, map_apply logCoordsMeasurableEquiv.symm.measurable measurableSet_box,
    coe_logCoordsMeasurableEquiv_symm, logCoords_symm_preimage_box, volume_eq_prod,
    prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp

/-- **Right translation by `x ↦ 2 x` doubles left Haar measure**: the left Haar measure is not
right invariant. -/
theorem leftHaar_preimage_mul_ofScale {s : Set LocScale} (hs : MeasurableSet s) :
    leftHaar ((· * ofScale 2 two_pos) ⁻¹' s) = 2 * leftHaar s := by
  rw [← map_apply (measurable_mul_const _) hs, map_mul_right_leftHaar]
  simp [ofScale]

/-- The modular function at the scaling `x ↦ 2 x` is `2`. -/
example : (modularCharacterFun (ofScale 2 two_pos) : ℝ) = 2 := modularCharacterFun_eq _

/-- The modular function is trivial on translations: `Δ (a, 1) = 1`. -/
example (a : ℝ) : (modularCharacterFun (ofLoc a) : ℝ) = 1 := modularCharacterFun_eq _

/-- Inversion exchanges the two Haar measures. -/
example : leftHaar.inv = rightHaar := rightHaar.inv_inv

/-- The right Haar prior `dμ dσ / σ` on location–scale parameters. -/
example (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ θ, F θ.loc θ.scale ∂rightHaar = ∫⁻ σ in Ioi 0, (∫⁻ μ, F μ σ) * ENNReal.ofReal σ⁻¹ :=
  lintegral_rightHaar_eq F hF

/-- The left Haar prior `dμ dσ / σ²` on location–scale parameters. -/
example (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ θ, F θ.loc θ.scale ∂leftHaar =
      ∫⁻ σ in Ioi 0, (∫⁻ μ, F μ σ) * ENNReal.ofReal (σ ^ 2)⁻¹ :=
  lintegral_leftHaar_eq F hF

/-- The two priors differ. -/
example : leftHaar ≠ rightHaar := leftHaar_ne_rightHaar

end ProbabilityTheory.LocationScaleHaarExamples
