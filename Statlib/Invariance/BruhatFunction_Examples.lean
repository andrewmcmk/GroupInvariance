/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.BruhatFunction
public import Statlib.Invariance.CrossSection_Examples

/-!
# Examples: Bruhat functions and conditional laws within orbits

**Translations of `ℝⁿ⁺¹`.** The real line acts on `ℝⁿ⁺¹` by `c +ᵥ x = x + c 𝟙`. The function
`x ↦ 1[0 ≤ x₀ ≤ 1]` is a Bruhat function for Lebesgue measure (`isAddBruhatFunction_Icc`): along
each orbit, exactly a unit length of translates has first coordinate in `[0, 1]`. Lebesgue
measure is translation invariant, so for **every** integrable density `f` (no invariance
assumed), the conditional distribution of `X ∼ f` given its orbit (equivalently, given the
residuals `xᵢ - x₀`) is `addOrbitLaw volume f x`: the law of `x + G 𝟙`, where `G` has density
proportional to `g ↦ f (x + g 𝟙)` (`condDistrib_ae_eq_translation`). This is the
"conditional distribution of the location given the configuration" behind the Pitman estimator,
whose value is the mean of `x₀ + G` (`AddCrossSectionEquiv.pitman_eq_posterior_mean`).

**Compact groups.** For an invariant density the conditional law within an orbit is the uniform
distribution on the orbit (`orbitLaw_haarProb_eq_orbitKernel`), so the general theory reduces to
the compact orbit decomposition.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Pointwise

namespace ProbabilityTheory.BruhatFunctionExamples

open CrossSectionExamples

/-! ### Translations of `ℝⁿ⁺¹` -/

section Translation

variable {n : ℕ}

instance : MeasurableVAdd₂ ℝ (Fin (n + 1) → ℝ) :=
  ⟨measurable_pi_iff.2 fun i ↦ by
    change Measurable fun q : ℝ × (Fin (n + 1) → ℝ) ↦ q.1 + q.2 i
    fun_prop⟩

/-- `x ↦ 1[0 ≤ x₀ ≤ 1]` is a Bruhat function for Lebesgue measure on the translation group. -/
theorem isAddBruhatFunction_Icc :
    IsAddBruhatFunction (volume : Measure ℝ)
      (fun x : Fin (n + 1) → ℝ ↦ (Icc (-1 : ℝ) 0).indicator 1 (-x 0)) := by
  have h := (translationCrossSection (n := n)).isAddBruhatFunction (ρ := (volume : Measure ℝ))
    (k := fun g ↦ (Icc (-1 : ℝ) 0).indicator 1 (-g))
    ((measurable_one.indicator measurableSet_Icc).comp measurable_neg) (by
      simp only [neg_neg]
      rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
      norm_num)
  simpa using h

/-- Lebesgue measure on `ℝⁿ⁺¹` is translation invariant. -/
theorem isAddRelInvariant_volume :
    IsAddRelInvariant (G := ℝ) (volume : Measure (Fin (n + 1) → ℝ)) (fun _ ↦ 1) := by
  intro c s
  have : c +ᵥ s = (fun x ↦ (fun _ ↦ -c) + x) ⁻¹' s := by
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, mem_preimage]
    rfl
  rw [this, measure_preimage_add, one_mul]

theorem isAddRightRelInvariant_volume :
    IsAddRightRelInvariant ((volume : Measure ℝ).withDensity fun _ ↦ 1) := by
  rw [show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
  exact isAddRightRelInvariant_of_isAddRightInvariant volume

/-- **The conditional distribution of a translation family given its orbit.** For any density
`f` on `ℝⁿ⁺¹` with finite integral, the conditional distribution of `X ∼ f` given the orbit
`X + ℝ 𝟙` is the law of `x + G 𝟙` with `G` of density proportional to `f (x + g 𝟙)`. -/
theorem condDistrib_ae_eq_translation {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hfin : ∫⁻ x, f x ≠ ∞) :
    have : IsFiniteMeasure (volume.withDensity f) := isFiniteMeasure_withDensity hfin
    condDistrib id (Quotient.mk'' : _ → AddAction.orbitRel.Quotient ℝ (Fin (n + 1) → ℝ))
        (volume.withDensity f)
      =ᵐ[(volume.withDensity f).map Quotient.mk'']
        addOrbitSpaceLaw ((volume : Measure ℝ).withDensity fun _ ↦ 1)
          isAddRightRelInvariant_volume hf :=
  isAddBruhatFunction_Icc.condDistrib_ae_eq_addOrbitSpaceLaw isAddRelInvariant_volume
    measurable_const isAddRightRelInvariant_volume hf hfin

end Translation

/-! ### Compact groups -/

section Compact

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]

/-- For a density that is invariant along the orbit of `x` and positive and finite there, the
conditional law within the orbit is the uniform distribution on the orbit. -/
theorem orbitLaw_haarProb_eq_orbitKernel {f : X → ℝ≥0∞} (hf : Measurable f) {x : X}
    (hinv : ∀ g : G, f (g • x) = f x) (h0 : f x ≠ 0) (htop : f x ≠ ∞) :
    orbitLaw (haarProb G) f x = orbitKernel G x := by
  refine ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [lintegral_orbitLaw _ hf x hφ, lintegral_orbitKernel G x hφ]
  simp only [orbitMass, hinv, lintegral_const, measure_univ, mul_one]
  have hφx : Measurable fun g : G ↦ φ (g • x) := hφ.comp (measurable_smul_const x)
  rw [lintegral_const_mul _ hφx, ← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]

end Compact

end ProbabilityTheory.BruhatFunctionExamples
