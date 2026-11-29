/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.CrossSection
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Examples of cross-sections

**Location.** `ℝ` acts freely on `ℝⁿ⁺¹` by translation, with global cross-section the vectors
whose first coordinate is `0`: every `x` is uniquely `x₀ + (0, x₁ - x₀, …, xₙ - x₀)`. Hence:
* the residuals `x - x₀ 𝟙` form a maximal invariant;
* (Lehmann–Casella, Section 3.1) every translation-equivariant estimator `d` satisfies
  `d x = x₀ + d (x - x₀ 𝟙)`, and conversely, for any function `a` of the residuals,
  `x ↦ x₀ + a (x - x₀ 𝟙)` is equivariant. Equivariant estimators are exactly `x₀` corrected by a
  function of the maximal invariant.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.CrossSectionExamples

variable {n : ℕ}

/-- The translation cross-section of `ℝⁿ⁺¹`: `(g, y) ↦ g + (0, y₁, …, yₙ)`. -/
def ofFirstAndResiduals (p : ℝ × (Fin n → ℝ)) : Fin (n + 1) → ℝ :=
  fun i ↦ p.1 + (Fin.cons (0 : ℝ) p.2 : Fin (n + 1) → ℝ) i

/-- The inverse of `ofFirstAndResiduals`: `x ↦ (x₀, (x₁ - x₀, …, xₙ - x₀))`. -/
def toFirstAndResiduals (x : Fin (n + 1) → ℝ) : ℝ × (Fin n → ℝ) := (x 0, fun i ↦ x i.succ - x 0)

theorem measurable_ofFirstAndResiduals : Measurable (ofFirstAndResiduals (n := n)) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [ofFirstAndResiduals, Fin.cons_zero, add_zero]; fun_prop
  · simp only [ofFirstAndResiduals, Fin.cons_succ]; fun_prop

theorem measurable_toFirstAndResiduals : Measurable (toFirstAndResiduals (n := n)) := by
  unfold toFirstAndResiduals; fun_prop

/-- The translation cross-section of `ℝⁿ⁺¹`, as a measurable equivalence. -/
def firstResidualsEquiv : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) where
  toFun := ofFirstAndResiduals
  invFun := toFirstAndResiduals
  left_inv p := by
    ext
    · simp [ofFirstAndResiduals, toFirstAndResiduals]
    · simp [ofFirstAndResiduals, toFirstAndResiduals]
  right_inv x := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [ofFirstAndResiduals, toFirstAndResiduals]
    · simp [ofFirstAndResiduals, toFirstAndResiduals]
  measurable_toFun := measurable_ofFirstAndResiduals
  measurable_invFun := measurable_toFirstAndResiduals

/-- **The location cross-section.** Translation of `ℝⁿ⁺¹` is free, with global cross-section
`{x : x₀ = 0}`. -/
def translationCrossSection : AddCrossSectionEquiv ℝ (Fin n → ℝ) (Fin (n + 1) → ℝ) where
  equiv := firstResidualsEquiv
  equiv_add g h y := by
    funext i
    simp only [firstResidualsEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, ofFirstAndResiduals,
      Pi.vadd_apply,
      vadd_eq_add]
    ring

@[simp] theorem translationCrossSection_groupPart (x : Fin (n + 1) → ℝ) :
    translationCrossSection.groupPart x = x 0 := rfl

/-- The point of the cross-section in the orbit of `x` is the vector of residuals `x - x₀ 𝟙`. -/
theorem translationCrossSection_sec_basePart (x : Fin (n + 1) → ℝ) :
    translationCrossSection.sec (translationCrossSection.basePart x) = fun i ↦ x i - x 0 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [AddCrossSectionEquiv.sec, AddCrossSectionEquiv.basePart, translationCrossSection,
      firstResidualsEquiv,
      ofFirstAndResiduals, toFirstAndResiduals]
  · simp [AddCrossSectionEquiv.sec, AddCrossSectionEquiv.basePart, translationCrossSection,
      firstResidualsEquiv,
      ofFirstAndResiduals, toFirstAndResiduals]

/-- The base coordinate `(x₁ - x₀, …, xₙ - x₀)` is a maximal invariant for translation. -/
example : IsAddMaximalInvariant ℝ (translationCrossSection (n := n)).basePart :=
  translationCrossSection.isAddMaximalInvariant_basePart

/-- **Lehmann–Casella, Section 3.1.** A translation-equivariant estimator `d` of a location
parameter satisfies `d x = x₀ + d (x - x₀ 𝟙)`: it is determined by its values on the residuals. -/
theorem eq_add_apply_sub_of_isAddEquivariantMap {d : (Fin (n + 1) → ℝ) → ℝ}
    (hd : IsAddEquivariantMap ℝ d)
    (x : Fin (n + 1) → ℝ) : d x = x 0 + d (fun i ↦ x i - x 0) := by
  have h := translationCrossSection.eq_groupPart_vadd hd x
  rwa [translationCrossSection_groupPart, translationCrossSection_sec_basePart, vadd_eq_add] at h

/-- Conversely, `x ↦ x₀ + a (x - x₀ 𝟙)` is translation equivariant for every function `a` of the
residuals. -/
example (a : (Fin n → ℝ) → ℝ) :
    IsAddEquivariantMap ℝ
      (fun x : Fin (n + 1) → ℝ ↦
        translationCrossSection.groupPart x +ᵥ a (translationCrossSection.basePart x)) :=
  translationCrossSection.isAddEquivariantMap_groupPart_vadd a

end ProbabilityTheory.CrossSectionExamples
