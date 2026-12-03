/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.HuntSteinEstimation
public import Statlib.Invariance.PitmanEstimator

/-!
# The Pitman estimator is minimax

In a location model `X = θ +ᵥ X₀`, the Pitman estimator has constant risk equal to the minimum
risk among equivariant estimators. We show that **no estimator whatsoever has smaller maximum
risk**: for every measurable `δ`,

  `R(θ, pitman) ≤ sup_θ' R(θ', δ)`.

This is the estimation counterpart of the Hunt–Stein theorem for the translation group
(Girshick and Savage 1951; Lehmann and Casella, *Theory of Point Estimation*, §5.4).

## Proof

This is the additive case of the window bound of `Statlib.Invariance.HuntSteinEstimation`
(`risk_le_iSup_risk_of_addWindows`), with the Følner intervals `F_k = [-(k + 1), k + 1]`, the
windows `C_m = [-m, m]` and the intervals `S_{m,k} = [-(k + 1 - m), k + 1 - m]`, which satisfy
`S_{m,k} - C_m ⊆ F_k` and fill out `F_k` as `k → ∞`. On the window `C_m` the conditional risk of
the action `b` is the least squares risk `∫_{-m}^{m} (b + v)² w(v) dv` of the orbit weight `w`;
its minimizers converge to the Pitman centre `-m(w)`, and by Fatou's lemma the Pitman risk is at
most the supremum of the integrated minimal window risks (`lintegral_lsq_le_iSup_lintegral_iInf`).

## Main statements

* `AddCrossSectionEquiv.risk_pitman_le_iSup_risk`: **the Pitman estimator is minimax**.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory.AddCrossSectionEquiv

variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [AddAction ℝ Ω]
  {e : AddCrossSectionEquiv ℝ Y Ω} {f : Ω → ℝ≥0∞}

/-- **The Pitman estimator is minimax** (Girshick and Savage; Lehmann and Casella, §5.4). In the
location model `X = θ +ᵥ X₀`, `X₀ ∼ f μ`, where `μ` integrates along orbits with Lebesgue measure,
if for almost every point of the cross-section the conditional weight has finite mass and a finite
second moment, then the constant risk of the Pitman estimator is at most the maximum risk of any
measurable estimator under squared error loss. -/
theorem risk_pitman_le_iSup_risk [MeasurableConstVAdd ℝ Ω] {μ : Measure Ω} {τ : Measure Y}
    [SFinite τ] (h : HasAddOrbitIntegral (volume : Measure ℝ) (fun _ ↦ 1) μ τ e.sec e.basePart)
    (hf : Measurable f)
    (hw : ∀ᵐ y ∂τ, ∫⁻ g : ℝ, f (g +ᵥ e.sec y) ≠ ∞ ∧
      ∃ b₀ : ℝ, ∫⁻ g, ENNReal.ofReal ((b₀ + g) ^ 2) * f (g +ᵥ e.sec y) ≠ ∞)
    {δ : Ω → ℝ} (hδ : Measurable δ) (θ : ℝ) :
    risk squaredErrorLoss (addGroupFamily (μ.withDensity f)) (e.pitman f) θ ≤
      ⨆ θ', risk squaredErrorLoss (addGroupFamily (μ.withDensity f)) δ θ' := by
  have hvol (r : ℝ) : volume (Icc (-r) r) = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_Icc]; ring_nf
  refine risk_le_iSup_risk_of_addWindows h hf measurable_const isAddInvariantLoss_squaredErrorLoss
    (measurable_squaredErrorLoss 0) (ρR := volume) (F := fun k : ℕ ↦ Icc (-((k : ℝ) + 1)) (k + 1))
    (fun _ ↦ measurableSet_Icc) (fun _ ↦ by rw [hvol]; positivity) (fun _ ↦ measure_Icc_lt_top.ne)
    (C := fun m : ℕ ↦ Icc (-(m : ℝ)) m) (S := fun m k ↦ Icc (-((k : ℝ) + 1 - m)) (k + 1 - m))
    (fun _ ↦ measurableSet_Icc) (fun _ _ ↦ measurableSet_Icc)
    (fun m k h hh c hc ↦ ⟨by linarith [hh.1, hc.2], by linarith [hh.2, hc.1]⟩) (fun m ↦ ?_)
    (measurable_pitman hf) isAddEquivariantMap_pitman ?_ hδ θ
  · -- `volume (S m k) / volume (F k) = 1 - m / (k + 1) → 1`
    have h0 := ENNReal.tendsto_ofReal
      ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (m : ℝ)).const_sub 1)
    rw [mul_zero, sub_zero, ENNReal.ofReal_one] at h0
    refine h0.congr fun k ↦ ?_
    rw [hvol, hvol, ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  -- the window risks: least squares with `u = 1` and `v = id` against the orbit weights
  have hW : Measurable fun p : Y × ℝ ↦ f (p.2 +ᵥ e.sec p.1) :=
    hf.comp (e.measurable_vadd_sec measurable_snd measurable_fst)
  have hWy (y : Y) : Measurable fun g ↦ f (g +ᵥ e.sec y) :=
    hf.comp (e.measurable_vadd_sec measurable_id measurable_const)
  have hcond (ρ : Measure ℝ) (y : Y) (b : ℝ) :
      addCondRisk e ρ (fun _ ↦ 1) f squaredErrorLoss y b = ∫⁻ g, ENNReal.ofReal
        ((b * 1 + id g) ^ 2) ∂ρ.withDensity fun g ↦ f (g +ᵥ e.sec y) := by
    rw [addCondRisk_squaredErrorLoss, lintegral_withDensity_eq_lintegral_mul _ (hWy y)
      (by fun_prop)]
    simp [mul_comm]
  have hint : ∀ᵐ y ∂τ, Integrable (fun _ : ℝ ↦ (1 : ℝ) ^ 2)
      (volume.withDensity fun g ↦ f (g +ᵥ e.sec y)) ∧
      Integrable (fun g : ℝ ↦ id g ^ 2) (volume.withDensity fun g ↦ f (g +ᵥ e.sec y)) := by
    filter_upwards [hw] with y ⟨h1, b₀, h2⟩
    have := isFiniteMeasure_withDensity h1
    exact ⟨integrable_const _, integrable_sq_withDensity (hWy y) h1 h2⟩
  have hev (x : ℝ) : ∀ᶠ m : ℕ in atTop, x ∈ Icc (-(m : ℝ)) m := by
    filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with m hm
    exact abs_le.1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hm))
  refine le_of_eq_of_le (lintegral_congr_ae ?_) ((lintegral_lsq_le_iSup_lintegral_iInf hW
    measurable_const measurable_id hint (fun _ ↦ measurableSet_Icc) hev).trans_eq ?_)
  · filter_upwards [hw] with y ⟨h1, _⟩
    rw [pitman_sec, hcond, neg_weightedMean_eq_lsqCoeff (hWy y) h1]
  · simp_rw [hcond, restrict_withDensity measurableSet_Icc]

end ProbabilityTheory.AddCrossSectionEquiv
