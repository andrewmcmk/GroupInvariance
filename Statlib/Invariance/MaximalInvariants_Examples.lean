/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.MaximalInvariants
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Order.Group.Units
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Examples of maximal invariants

* **Location.** For `ℝ` acting on `ℝⁿ⁺¹` by translation, the residuals `x - x₀ 𝟙` relative to
  the first observation form a maximal invariant. Every translation-invariant statistic is a
  function of them.
* **Scale.** For the positive reals acting on a normed space by scaling, the direction
  `x / ‖x‖` (with `0 / 0 = 0`) is a maximal invariant, so every scale-invariant statistic (for
  example the t-statistic without its location step) is a function of `x / ‖x‖`.
* **Sign flips.** For `ℤˣ = {±1}` acting on `ℝ`, `|x|` is a maximal invariant. In the normal
  location family the law of the invariant statistic `|X|` therefore depends on `μ` only through
  `|μ|`, the maximal invariant of the parameter (Lehmann–Romano, Section 6.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory.MaximalInvariantsExamples

/-! ### Location: residuals -/

/-- The residuals of `x : Fin (n + 1) → ℝ` relative to its first coordinate. -/
def residuals {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := fun i ↦ x i - x 0

/-- The residuals form a maximal invariant for translation. -/
theorem isAddMaximalInvariant_residuals (n : ℕ) :
    IsAddMaximalInvariant ℝ (residuals (n := n)) where
  invariant g x := by
    funext i
    simp [residuals, Pi.vadd_apply]
  exists_vadd_eq x y hxy := by
    refine ⟨y 0 - x 0, funext fun i ↦ ?_⟩
    have := congrFun hxy i
    simp only [residuals] at this
    simp only [Pi.vadd_apply, vadd_eq_add]
    linarith

/-- Every translation-invariant statistic is a function of the residuals. -/
example (n : ℕ) {S : (Fin (n + 1) → ℝ) → ℝ} (hS : IsAddInvariantStatistic ℝ S) :
    ∃ h : (Fin (n + 1) → ℝ) → ℝ, S = h ∘ residuals :=
  (isAddMaximalInvariant_residuals n).exists_eq_comp hS

/-! ### Scale: the direction `x / ‖x‖` -/

section Scale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The direction of a vector: `‖x‖⁻¹ • x`, which is `0` at `x = 0`. -/
noncomputable def direction (x : E) : E := ‖x‖⁻¹ • x

theorem posSubgroup_smul_def (c : Units.posSubgroup ℝ) (x : E) :
    c • x = ((c : ℝˣ) : ℝ) • x := rfl

theorem posSubgroup_pos (c : Units.posSubgroup ℝ) : (0 : ℝ) < ((c : ℝˣ) : ℝ) := c.property

/-- The direction `x / ‖x‖` is a maximal invariant for the action of the positive reals by
scaling. -/
theorem isMaximalInvariant_direction :
    IsMaximalInvariant (Units.posSubgroup ℝ) (direction (E := E)) where
  invariant c x := by
    have hc := posSubgroup_pos c
    simp only [direction, posSubgroup_smul_def, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      smul_smul, mul_inv_rev]
    rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  exists_smul_eq x y hxy := by
    simp only [direction] at hxy
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by
        by_contra hy
        have : ‖y‖⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hy)) hy
        exact this (by simpa using hxy.symm)
      exact ⟨1, by simp [hy]⟩
    · have hy : y ≠ 0 := by
        rintro rfl
        have : ‖x‖⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hx)) hx
        exact this (by simpa using hxy)
      have hpos : (0 : ℝ) < ‖y‖ / ‖x‖ := div_pos (norm_pos_iff.2 hy) (norm_pos_iff.2 hx)
      refine ⟨⟨Units.mk0 _ hpos.ne', hpos⟩, ?_⟩
      rw [posSubgroup_smul_def]
      simp only [Units.val_mk0]
      calc (‖y‖ / ‖x‖) • x = ‖y‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, div_eq_mul_inv]
        _ = ‖y‖ • (‖y‖⁻¹ • y) := by rw [hxy]
        _ = y := by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

theorem direction_direction (x : E) : direction (direction x) = direction x := by
  by_cases hx : x = 0
  · simp [direction, hx]
  · have h1 : ‖direction x‖ = 1 := by
      simp [direction, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    rw [direction, h1, inv_one, one_smul]

/-- Every scale-invariant statistic is a function of the direction: `S x = S (x / ‖x‖)`. -/
example {S : E → ℝ} (hS : IsInvariantStatistic (Units.posSubgroup ℝ) S) :
    S = S ∘ direction :=
  funext fun x ↦ isMaximalInvariant_direction.factorsThrough hS (direction_direction x).symm

end Scale

/-! ### Sign flips -/

theorem units_smul_real (u : ℤˣ) (x : ℝ) : u • x = ((u : ℤ) : ℝ) * x := by
  rw [Units.smul_def, zsmul_eq_mul]

/-- The absolute value is a maximal invariant for sign flips. -/
theorem isMaximalInvariant_abs : IsMaximalInvariant ℤˣ (fun x : ℝ ↦ |x|) where
  invariant u x := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  exists_smul_eq x y hxy := by
    rcases abs_eq_abs.1 hxy with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩

/-- The normal location family is a group transformation family for sign flips acting on both
the data and the mean. -/
theorem isEquivariantFamily_gaussianReal_units (v : ℝ≥0) :
    IsEquivariantFamily ℤˣ (fun μ : ℝ ↦ gaussianReal μ v) := fun u μ ↦ by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · have : (fun x : ℝ ↦ (-1 : ℤˣ) • x) = fun x ↦ -x := by
      funext x; simp
    rw [this, gaussianReal_map_neg]
    simp

/-- **The law of `|X|` depends on `μ` only through `|μ|`.** For `X ∼ N(μ, v)`, `|X|` is invariant
under sign flips, and `|μ|` is a maximal invariant of the sign group acting on the mean, so the
law of `|X|` under `N(μ, v)` and `N(μ', v)` agree whenever `|μ| = |μ'|`. -/
example (v : ℝ≥0) {μ μ' : ℝ} (h : |μ| = |μ'|) :
    (gaussianReal μ v).map (fun x ↦ |x|) = (gaussianReal μ' v).map (fun x ↦ |x|) :=
  (isEquivariantFamily_gaussianReal_units v).map_invariant_eq_of_isMaximalInvariant
    isMaximalInvariant_abs.invariant (by fun_prop) isMaximalInvariant_abs h

end ProbabilityTheory.MaximalInvariantsExamples
