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

In a location model `X = θ • X₀`, with `θ` in the translation group `Multiplicative ℝ`, the
Pitman estimator has constant risk equal to the minimum risk among equivariant estimators. We
show that **no estimator whatsoever has smaller maximum risk**: for every measurable `δ`,

  `R(θ, pitman) ≤ sup_θ' R(θ', δ)`.

This is the estimation counterpart of the Hunt–Stein theorem for the translation group
(Girshick and Savage 1951; Lehmann and Casella, *Theory of Point Estimation*, §5.4).

## Proof

This is the window bound of `Statlib.Invariance.HuntSteinEstimation`
(`risk_le_iSup_risk_of_windows`) for the translation group `Multiplicative ℝ` with its Haar
measure `translationHaar`, with the Følner intervals `F_k = [-(k + 1), k + 1]`, the windows
`C_m = [-m, m]` and the intervals `S_{m,k} = [-(k + 1 - m), k + 1 - m]` (as subsets of the group,
through `toAdd`), which satisfy `S_{m,k} - C_m ⊆ F_k` and fill out `F_k` as `k → ∞`. On the
window `C_m` the conditional risk of the action `b` is the least squares risk
`∫_{-m}^{m} (b + v)² w(v) dv` of the orbit weight `w`; its minimizers converge to the Pitman
centre `-m(w)`, and by Fatou's lemma the Pitman risk is at most the supremum of the integrated
minimal window risks (`lintegral_lsq_le_iSup_lintegral_iInf`).

## Main statements

* `CrossSectionEquiv.risk_pitman_le_iSup_risk`: **the Pitman estimator is minimax**.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory.CrossSectionEquiv

open Multiplicative

variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [MulAction (Multiplicative ℝ) Ω]
  {e : CrossSectionEquiv (Multiplicative ℝ) Y Ω} {f : Ω → ℝ≥0∞}

/-- **The Pitman estimator is minimax** (Girshick and Savage; Lehmann and Casella, §5.4). In the
location model `X = θ • X₀`, `X₀ ∼ f μ`, where the translation group `Multiplicative ℝ` acts and
`μ` integrates along orbits with Lebesgue measure `translationHaar`, if for almost every point of
the cross-section the conditional weight has finite mass and a finite second moment, then the
constant risk of the Pitman estimator is at most the maximum risk of any measurable estimator under
squared error loss. -/
theorem risk_pitman_le_iSup_risk [MeasurableConstSMul (Multiplicative ℝ) Ω] {μ : Measure Ω}
    {τ : Measure Y} [SFinite τ]
    (h : HasOrbitIntegral translationHaar (fun _ ↦ 1) μ τ e.sec e.basePart) (hf : Measurable f)
    (hw : ∀ᵐ y ∂τ, ∫⁻ c : ℝ, f (ofAdd c • e.sec y) ≠ ∞ ∧
      ∃ b₀ : ℝ, ∫⁻ c, ENNReal.ofReal ((b₀ + c) ^ 2) * f (ofAdd c • e.sec y) ≠ ∞)
    {δ : Ω → ℝ} (hδ : Measurable δ) (θ : Multiplicative ℝ) :
    risk (squaredErrorLoss ∘ toAdd) (groupFamily (μ.withDensity f)) (e.pitman f) θ ≤
      ⨆ θ', risk (squaredErrorLoss ∘ toAdd) (groupFamily (μ.withDensity f)) δ θ' := by
  have hvol (r : ℝ) : translationHaar (toAdd ⁻¹' Icc (-r) r) = ENNReal.ofReal (2 * r) := by
    rw [translationHaar_preimage_toAdd, Real.volume_Icc]; ring_nf
  refine risk_le_iSup_risk_of_windows h hf measurable_const
    isInvariantLoss_squaredErrorLoss_comp_toAdd (measurable_squaredErrorLoss _)
    (ρR := translationHaar) (F := fun k : ℕ ↦ toAdd ⁻¹' Icc (-((k : ℝ) + 1)) (k + 1))
    (fun _ ↦ measurable_toAdd measurableSet_Icc) (fun _ ↦ by rw [hvol]; positivity)
    (fun _ ↦ by rw [translationHaar_preimage_toAdd]; exact measure_Icc_lt_top.ne)
    (C := fun m : ℕ ↦ toAdd ⁻¹' Icc (-(m : ℝ)) m)
    (S := fun m k ↦ toAdd ⁻¹' Icc (-((k : ℝ) + 1 - m)) (k + 1 - m))
    (fun _ ↦ measurable_toAdd measurableSet_Icc) (fun _ _ ↦ measurable_toAdd measurableSet_Icc)
    (fun m k h hh c hc ↦ ?_) (fun m ↦ ?_) (measurable_pitman hf) isEquivariantMap_pitman ?_ hδ θ
  · simp only [mem_preimage, mem_Icc, toAdd_mul, toAdd_inv] at hh hc ⊢
    constructor <;> linarith
  · -- `ρ (S m k) / ρ (F k) = 1 - m / (k + 1) → 1`
    have h0 := ENNReal.tendsto_ofReal
      ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (m : ℝ)).const_sub 1)
    rw [mul_zero, sub_zero, ENNReal.ofReal_one] at h0
    refine h0.congr fun k ↦ ?_
    rw [hvol, hvol, ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  -- the window risks: least squares with `u = 1` and `v = id` against the orbit weights on `ℝ`
  have hW : Measurable fun p : Y × ℝ ↦ f (ofAdd p.2 • e.sec p.1) :=
    hf.comp (e.measurable_smul_sec (measurable_ofAdd.comp measurable_snd) measurable_fst)
  have hWy (y : Y) : Measurable fun c : ℝ ↦ f (ofAdd c • e.sec y) :=
    hf.comp (e.measurable_smul_sec measurable_ofAdd measurable_const)
  have hcond (y : Y) (b : ℝ) :
      condRisk e translationHaar (fun _ ↦ 1) f (squaredErrorLoss ∘ toAdd) y b = ∫⁻ c,
        ENNReal.ofReal ((b * 1 + id c) ^ 2) ∂volume.withDensity fun c ↦ f (ofAdd c • e.sec y) := by
    rw [condRisk_squaredErrorLoss, lintegral_translationHaar,
      lintegral_withDensity_eq_lintegral_mul _ (hWy y) (by fun_prop)]
    simp [mul_comm]
  have hcondC (s : Set ℝ) (hs : MeasurableSet s) (y : Y) (b : ℝ) :
      condRisk e (translationHaar.restrict (toAdd ⁻¹' s)) (fun _ ↦ 1) f (squaredErrorLoss ∘ toAdd)
        y b = ∫⁻ c in s, ENNReal.ofReal ((b * 1 + id c) ^ 2)
          ∂volume.withDensity fun c ↦ f (ofAdd c • e.sec y) := by
    rw [condRisk_squaredErrorLoss, setLIntegral_translationHaar,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (hWy y) (by fun_prop) hs]
    simp [mul_comm]
  have hint : ∀ᵐ y ∂τ, Integrable (fun _ : ℝ ↦ (1 : ℝ) ^ 2)
      (volume.withDensity fun c ↦ f (ofAdd c • e.sec y)) ∧
      Integrable (fun c : ℝ ↦ id c ^ 2) (volume.withDensity fun c ↦ f (ofAdd c • e.sec y)) := by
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
  · simp_rw [hcondC _ measurableSet_Icc]

end ProbabilityTheory.CrossSectionEquiv
