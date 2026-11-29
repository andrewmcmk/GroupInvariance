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
def locEquivFun (p : ℝ × (Fin n → ℝ)) : Fin (n + 1) → ℝ :=
  fun i ↦ p.1 + (Fin.cons (0 : ℝ) p.2 : Fin (n + 1) → ℝ) i

/-- The inverse of `locEquivFun`: `x ↦ (x₀, (x₁ - x₀, …, xₙ - x₀))`. -/
def locEquivInv (x : Fin (n + 1) → ℝ) : ℝ × (Fin n → ℝ) := (x 0, fun i ↦ x i.succ - x 0)

theorem measurable_locEquivFun : Measurable (locEquivFun (n := n)) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [locEquivFun, Fin.cons_zero, add_zero]; fun_prop
  · simp only [locEquivFun, Fin.cons_succ]; fun_prop

theorem measurable_locEquivInv : Measurable (locEquivInv (n := n)) := by
  unfold locEquivInv; fun_prop

/-- The translation cross-section of `ℝⁿ⁺¹`, as a measurable equivalence. -/
def locEquiv : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) where
  toFun := locEquivFun
  invFun := locEquivInv
  left_inv p := by
    ext
    · simp [locEquivFun, locEquivInv]
    · simp [locEquivFun, locEquivInv]
  right_inv x := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [locEquivFun, locEquivInv]
    · simp [locEquivFun, locEquivInv]
  measurable_toFun := measurable_locEquivFun
  measurable_invFun := measurable_locEquivInv

/-- **The location cross-section.** Translation of `ℝⁿ⁺¹` is free, with global cross-section
`{x : x₀ = 0}`. -/
def locCrossSection : AddCrossSectionEquiv ℝ (Fin n → ℝ) (Fin (n + 1) → ℝ) where
  equiv := locEquiv
  map_add g h y := by
    funext i
    simp only [locEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, locEquivFun, Pi.vadd_apply,
      vadd_eq_add]
    ring

@[simp] theorem locCrossSection_groupPart (x : Fin (n + 1) → ℝ) :
    locCrossSection.groupPart x = x 0 := rfl

/-- The point of the cross-section in the orbit of `x` is the vector of residuals `x - x₀ 𝟙`. -/
theorem locCrossSection_sec_basePart (x : Fin (n + 1) → ℝ) :
    locCrossSection.sec (locCrossSection.basePart x) = fun i ↦ x i - x 0 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [AddCrossSectionEquiv.sec, AddCrossSectionEquiv.basePart, locCrossSection, locEquiv,
      locEquivFun, locEquivInv]
  · simp [AddCrossSectionEquiv.sec, AddCrossSectionEquiv.basePart, locCrossSection, locEquiv,
      locEquivFun, locEquivInv]

/-- The base coordinate `(x₁ - x₀, …, xₙ - x₀)` is a maximal invariant for translation. -/
example : IsAddMaximalInvariant ℝ (locCrossSection (n := n)).basePart :=
  locCrossSection.isAddMaximalInvariant_basePart

/-- **Lehmann–Casella, Section 3.1.** A translation-equivariant estimator `d` of a location
parameter satisfies `d x = x₀ + d (x - x₀ 𝟙)`: it is determined by its values on the residuals. -/
theorem eq_of_isAddEquivariantMap {d : (Fin (n + 1) → ℝ) → ℝ} (hd : IsAddEquivariantMap ℝ d)
    (x : Fin (n + 1) → ℝ) : d x = x 0 + d (fun i ↦ x i - x 0) := by
  have h := locCrossSection.eq_groupPart_vadd hd x
  rwa [locCrossSection_groupPart, locCrossSection_sec_basePart, vadd_eq_add] at h

/-- Conversely, `x ↦ x₀ + a (x - x₀ 𝟙)` is translation equivariant for every function `a` of the
residuals. -/
example (a : (Fin n → ℝ) → ℝ) :
    IsAddEquivariantMap ℝ
      (fun x : Fin (n + 1) → ℝ ↦ locCrossSection.groupPart x +ᵥ a (locCrossSection.basePart x)) :=
  locCrossSection.isAddEquivariantMap_groupPart_vadd a

end ProbabilityTheory.CrossSectionExamples
