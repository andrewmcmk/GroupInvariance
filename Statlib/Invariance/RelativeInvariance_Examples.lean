/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.RelativeInvariance
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Examples of relatively invariant measures

* **Lebesgue measure under scaling.** On a finite-dimensional real vector space `E`, every
  additive Haar measure (for example Lebesgue measure) is relatively invariant under the scaling
  action of `ℝˣ`, with multiplier `|c|^(dim E)`.
* **Lebesgue measure under translation** is invariant, i.e. relatively invariant with
  multiplier `1`.
* **Eaton's density rule** recovers the normal location family: the densities
  `x ↦ φ((x - μ)/σ)/σ` transform correctly under translation, so `μ ↦ N(μ, v)` is a group
  transformation family.
* **Abelian groups are unimodular**, so for the location and scale groups left and right Haar
  measures coincide.
* **Orbit integrals.** Lebesgue measure on `ℝ` integrates along the single orbit of the
  translation action; the law of the (trivial) base point under a density is the total mass.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal Pointwise

namespace ProbabilityTheory.RelativeInvarianceExamples

/-! ### Lebesgue measure under scaling -/

/-- An additive Haar measure on a finite-dimensional real vector space is relatively invariant
under scaling by `ℝˣ`, with multiplier `c ↦ |c| ^ dim E`. -/
theorem isRelInvariant_addHaar_units {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    IsRelInvariant μ (fun c : ℝˣ ↦ ENNReal.ofReal |(c : ℝ) ^ Module.finrank ℝ E|) :=
  fun c s ↦ addHaar_smul μ (c : ℝ) s

/-! ### Lebesgue measure under translation, and the normal location family -/

/-- Lebesgue measure on `ℝ` is invariant under translation. -/
theorem isAddRelInvariant_volume_real : IsAddRelInvariant (volume : Measure ℝ) (1 : ℝ → ℝ≥0∞) :=
  isAddRelInvariant_one_iff.2 inferInstance

/-- The normal density is translation equivariant: `φ_{μ+g}(x+g) = φ_μ(x)`. -/
theorem gaussianPDF_add_add (μ g x : ℝ) (v : ℝ≥0) :
    gaussianPDF (g + μ) v (g + x) = gaussianPDF μ v x := by
  simp only [gaussianPDF, gaussianPDFReal]
  congr 3
  ring

/-- **Eaton's density rule** applied to the normal densities: `μ ↦ N(μ, v)` (for `v ≠ 0`) is a
location family. Compare `TransformationFamiliesExamples.isAddEquivariantFamily_gaussianReal`,
which proves the same fact directly from the pushforward formula. -/
example (v : ℝ≥0) :
    IsAddEquivariantFamily ℝ (fun μ : ℝ ↦ (volume : Measure ℝ).withDensity (gaussianPDF μ v)) :=
  isAddRelInvariant_volume_real.isAddEquivariantFamily_withDensity (fun _ ↦ by simp)
    (fun _ ↦ measurable_gaussianPDF _ _) fun g μ x ↦ by
      simp [gaussianPDF_add_add]

/-! ### Unimodularity -/

/-- The location group `ℝ` is unimodular. -/
example (x : ℝ) : addModularCharacterFun x = 1 := addModularCharacterFun_eq_one_of_addCommGroup x

/-! ### An orbit integral -/

/-- Lebesgue measure on `ℝ` integrates along the single orbit of the translation action, through
the section `() ↦ 0`, with group measure Lebesgue measure. -/
theorem hasAddOrbitIntegral_volume_real :
    HasAddOrbitIntegral (volume : Measure ℝ) (fun _ ↦ 1) (volume : Measure ℝ) (dirac ())
      (fun _ : Unit ↦ (0 : ℝ)) (fun _ ↦ ()) where
  measurable_section := measurable_const
  measurable_base := measurable_const
  base_vadd _ _ := rfl
  base_section _ := rfl
  lintegral_eq f hf := by
    rw [lintegral_dirac]
    simp [vadd_eq_add]

/-- The law of the trivial base point under a density is its total mass. -/
example {p : ℝ → ℝ≥0∞} (hp : Measurable p) :
    ((volume : Measure ℝ).withDensity p).map (fun _ ↦ ()) =
      (dirac ()).withDensity fun _ ↦ ∫⁻ g : ℝ, p (g +ᵥ (0 : ℝ)) * 1 :=
  hasAddOrbitIntegral_volume_real.map_withDensity hp

end ProbabilityTheory.RelativeInvarianceExamples
