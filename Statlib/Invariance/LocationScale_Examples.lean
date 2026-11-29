/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.LocationScale
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Examples: the normal location–scale family and the t-statistic

* **The normal distribution is a location–scale family.** `θ = (μ, σ) ↦ N(μ, σ²)` is a group
  transformation family for the location–scale group, and so is the law of an i.i.d. sample.
* **The t-statistic.** `t(x) = √n x̄ / s` is invariant under the scalings `x ↦ b x`, `b > 0`.
  The maximal invariant of the scalings acting on the parameter `(μ, σ)` is `μ / σ`, so the law
  of `t` under `N(μ, σ²)^⊗n` depends on `(μ, σ)` only through `μ / σ` (the noncentrality).
* **Standardized residuals.** `(x - x̄ 𝟙) / s` is invariant under the whole location–scale group,
  which acts transitively on the parameters, so its law does not depend on `(μ, σ)` at all.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory.LocationScaleExamples

open LocScale

/-! ### The normal location–scale family -/

/-- The square of a real number, as a nonnegative real (a variance). -/
def nnsq (x : ℝ) : ℝ≥0 := ⟨x ^ 2, sq_nonneg x⟩

@[simp] theorem coe_nnsq (x : ℝ) : (nnsq x : ℝ) = x ^ 2 := rfl

/-- The normal distribution `N(μ, σ²)` with parameter `θ = (μ, σ)`. -/
def gaussianLocScale (θ : LocScale) : Measure ℝ := gaussianReal θ.loc (nnsq θ.scale)

instance (θ : LocScale) : IsProbabilityMeasure (gaussianLocScale θ) :=
  instIsProbabilityMeasureGaussianReal _ _

/-- **The normal distribution is a location–scale family**: if `X ∼ N(μ, σ²)` then
`a + b X ∼ N(a + b μ, (b σ)²)`. -/
theorem isEquivariantFamily_gaussianLocScale :
    IsEquivariantFamily LocScale gaussianLocScale := fun g θ ↦ by
  have hmap : (fun x : ℝ ↦ g • x) = (fun x ↦ g.loc + x) ∘ (fun x ↦ g.scale * x) := by
    funext x; rfl
  simp only [gaussianLocScale]
  rw [hmap, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · change g.loc + g.scale * θ.loc = g.scale * θ.loc + g.loc
    ring
  · ext
    change (g.scale * θ.scale) ^ 2 = g.scale ^ 2 * θ.scale ^ 2
    ring

/-- An i.i.d. normal sample is a location–scale family on `ℝⁿ`. -/
theorem isEquivariantFamily_gaussianLocScale_pi (n : ℕ) :
    IsEquivariantFamily LocScale (fun θ ↦ Measure.pi fun _ : Fin n ↦ gaussianLocScale θ) :=
  isEquivariantFamily_gaussianLocScale.pi

/-! ### Sample mean, standard deviation and the t-statistic -/

variable {n : ℕ}

/-- The sample mean of `x : Fin (n + 1) → ℝ`. -/
def sampleMean (x : Fin (n + 1) → ℝ) : ℝ := (∑ i, x i) / (n + 1)

/-- The sum of squared deviations from the sample mean. -/
def sumSq (x : Fin (n + 1) → ℝ) : ℝ := ∑ i, (x i - sampleMean x) ^ 2

/-- The sample standard deviation `s = √(∑ (xᵢ - x̄)² / n)` of `x : Fin (n + 1) → ℝ`. -/
def sampleSD (x : Fin (n + 1) → ℝ) : ℝ := √(sumSq x / n)

/-- The one-sample t-statistic `√(n+1) x̄ / s` (with `t = 0` when `s = 0`). -/
def tStat (x : Fin (n + 1) → ℝ) : ℝ := √(n + 1) * sampleMean x / sampleSD x

/-- The standardized residuals `(xᵢ - x̄) / s`. -/
def stdResiduals (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ (x i - sampleMean x) / sampleSD x

theorem sampleMean_smul (g : LocScale) (x : Fin (n + 1) → ℝ) :
    sampleMean (g • x) = g.loc + g.scale * sampleMean x := by
  simp only [sampleMean, smul_pi_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem sumSq_smul (g : LocScale) (x : Fin (n + 1) → ℝ) :
    sumSq (g • x) = g.scale ^ 2 * sumSq x := by
  simp only [sumSq, sampleMean_smul, smul_pi_apply, Finset.mul_sum]
  congr 1
  funext i
  ring

theorem sampleSD_smul (g : LocScale) (x : Fin (n + 1) → ℝ) :
    sampleSD (g • x) = g.scale * sampleSD x := by
  rw [sampleSD, sumSq_smul, mul_div_assoc, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq g.scale_pos.le, sampleSD]

/-- The t-statistic is invariant under positive scalings. -/
theorem isInvariantStatistic_tStat : IsInvariantStatistic scaleSubgroup (tStat (n := n)) :=
  fun g x ↦ by
    have hloc : (g : LocScale).loc = 0 := g.property
    have hb : (g : LocScale).scale ≠ 0 := (g : LocScale).scale_pos.ne'
    change tStat ((g : LocScale) • x) = tStat x
    rw [tStat, sampleMean_smul, sampleSD_smul, hloc, zero_add,
      show √(n + 1) * ((g : LocScale).scale * sampleMean x) =
        (g : LocScale).scale * (√(n + 1) * sampleMean x) by ring,
      mul_div_mul_left _ _ hb, tStat]

/-- The standardized residuals are invariant under the whole location–scale group. -/
theorem isInvariantStatistic_stdResiduals :
    IsInvariantStatistic LocScale (stdResiduals (n := n)) := fun g x ↦ by
  have hb : g.scale ≠ 0 := g.scale_pos.ne'
  funext i
  simp only [stdResiduals, sampleMean_smul, sampleSD_smul, smul_pi_apply]
  rw [show g.loc + g.scale * x i - (g.loc + g.scale * sampleMean x) =
    g.scale * (x i - sampleMean x) by ring, mul_div_mul_left _ _ hb]

@[fun_prop]
theorem measurable_sampleMean : Measurable (sampleMean (n := n)) := by
  unfold sampleMean; fun_prop

@[fun_prop]
theorem measurable_sampleSD : Measurable (sampleSD (n := n)) := by
  unfold sampleSD sumSq; fun_prop

theorem measurable_tStat : Measurable (tStat (n := n)) := by
  unfold tStat; fun_prop

theorem measurable_stdResiduals : Measurable (stdResiduals (n := n)) := by
  unfold stdResiduals; fun_prop

/-! ### The law of the t-statistic depends only on `μ / σ` -/

instance : MeasurableConstSMul scaleSubgroup (Fin (n + 1) → ℝ) where
  measurable_const_smul g := measurable_const_smul (g : LocScale)

/-- `μ / σ` is a maximal invariant for the scalings acting on the parameter `θ = (μ, σ)`. -/
theorem isMaximalInvariant_loc_div_scale :
    IsMaximalInvariant scaleSubgroup (fun θ : LocScale ↦ θ.loc / θ.scale) where
  invariant g θ := by
    have hloc : (g : LocScale).loc = 0 := g.property
    have hb : (g : LocScale).scale ≠ 0 := (g : LocScale).scale_pos.ne'
    change ((g : LocScale) * θ).loc / ((g : LocScale) * θ).scale = θ.loc / θ.scale
    rw [mul_loc, mul_scale, hloc, zero_add, mul_div_mul_left _ _ hb]
  exists_smul_eq θ θ' h := by
    have h₁ := θ.scale_pos
    have h₂ := θ'.scale_pos
    refine ⟨⟨ofScale (θ'.scale / θ.scale) (div_pos h₂ h₁), rfl⟩, ?_⟩
    change ofScale (θ'.scale / θ.scale) (div_pos h₂ h₁) * θ = θ'
    ext
    · simp only [mul_loc, ofScale, zero_add]
      field_simp at h ⊢
      linarith
    · simp only [mul_scale, ofScale]
      field_simp

/-- **The law of the t-statistic depends on `(μ, σ)` only through `μ / σ`.** If
`μ / σ = μ' / σ'`, then `t` has the same law under `N(μ, σ²)^⊗(n+1)` and `N(μ', σ'²)^⊗(n+1)`. -/
theorem map_tStat_eq {θ θ' : LocScale} (h : θ.loc / θ.scale = θ'.loc / θ'.scale) :
    (Measure.pi fun _ : Fin (n + 1) ↦ gaussianLocScale θ).map tStat =
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianLocScale θ').map tStat :=
  ((isEquivariantFamily_gaussianLocScale_pi (n + 1)).subgroup
    scaleSubgroup).map_invariant_eq_of_isMaximalInvariant isInvariantStatistic_tStat
      measurable_tStat isMaximalInvariant_loc_div_scale h

/-- Under `μ = 0` the law of the t-statistic does not depend on `σ`: it is the (central)
t-distribution, whatever the variance. -/
example (σ σ' : LocScale) (h : σ.loc = 0) (h' : σ'.loc = 0) :
    (Measure.pi fun _ : Fin (n + 1) ↦ gaussianLocScale σ).map tStat =
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianLocScale σ').map tStat :=
  map_tStat_eq (by simp [h, h'])

/-- **The standardized residuals are ancillary**: their law does not depend on `(μ, σ)`. -/
example (θ θ' : LocScale) :
    (Measure.pi fun _ : Fin (n + 1) ↦ gaussianLocScale θ).map stdResiduals =
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianLocScale θ').map stdResiduals :=
  (isEquivariantFamily_gaussianLocScale_pi (n + 1)).map_invariant_eq_of_isPretransitive
    isInvariantStatistic_stdResiduals measurable_stdResiduals θ θ'

end ProbabilityTheory.LocationScaleExamples
