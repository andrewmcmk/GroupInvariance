/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.MinimumRiskEquivariant
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Pitman estimator of a location parameter

Let the real line act freely on a sample space `Ω` with a global cross-section `e`, so that every
point is `x = c +ᵥ s y` with `c = groupPart x` and `y = basePart x`. Consider the location model in
which `X = θ +ᵥ X₀` and `X₀` has density `f` with respect to a measure `μ` that integrates along
orbits with Lebesgue measure. (For a sample of size `n + 1` from a density `f₀ (x - θ)` this is
Lebesgue measure on `ℝⁿ⁺¹` with the cross-section of residuals.) Along the orbit of `s y` the
density is the *conditional weight* `w_y g = f (g +ᵥ s y)`, and under squared error loss the
conditional risk of the action `b` is `∫ (b + g)² w_y(g) dg`.

The **Pitman estimator** is `x ↦ groupPart x - m(w_{basePart x})`, where `m(w) = ∫ g w / ∫ w` is the
centre of the weight. It is equivariant by construction, also off the set where the integrals
converge (where `m = 0`), and, on that set, it is the posterior mean of `θ` for the flat prior:
`∫ θ f(-θ +ᵥ x) dθ / ∫ f(-θ +ᵥ x) dθ` (`pitman_eq_posterior_mean`).

**Theorem (Pitman; Lehmann–Casella, Theorem 3.1.20).** If some equivariant estimator has finite
risk, the Pitman estimator is minimum risk equivariant under squared error loss.

The proof: finite risk of one equivariant estimator forces the weights `w_y` to have finite mass and
finite second moment for almost every `y`; for such a weight, `b ↦ ∫ (b + g)² w(g) dg` is the
quadratic `M b² + 2 S b + Q` (`M = ∫ w`, `S = ∫ g w`, `Q = ∫ g² w`), minimized at `b = -S / M`; and
minimizing the conditional risk on the cross-section gives an MRE rule.

## Main definitions

* `ProbabilityTheory.squaredErrorLoss`: the loss `(a - θ)²`.
* `ProbabilityTheory.weightedMean`: the centre `∫ g w(g) dg / ∫ w(g) dg` of a weight function.
* `ProbabilityTheory.AddCrossSectionEquiv.pitman`: the Pitman estimator.

## Main statements

* `ProbabilityTheory.lintegral_sq_neg_weightedMean_add_le`: the centre minimizes the weighted
  squared error.
* `ProbabilityTheory.AddCrossSectionEquiv.isAddMRE_pitman`: the Pitman estimator is MRE if some
  equivariant estimator has finite risk; `isAddMRE_pitman_of_ae` assumes instead that almost every
  conditional weight has finite mass and finite second moment.
* `ProbabilityTheory.AddCrossSectionEquiv.pitman_eq_posterior_mean`: the posterior mean formula.

## References

* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer (1998),
  Section 3.1.
* E. J. G. Pitman, *The estimation of the location and scale parameters of a continuous
  population of any given form*, Biometrika 30 (1939).
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Squared error loss and the centre of a weight -/

/-- *Squared error loss* `ℓ θ a = (a - θ)²` for estimating a real parameter. -/
def squaredErrorLoss (θ a : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((a - θ) ^ 2)

theorem isAddInvariantLoss_squaredErrorLoss : IsAddInvariantLoss ℝ squaredErrorLoss :=
  fun g θ a ↦ by simp [squaredErrorLoss, vadd_eq_add]

@[fun_prop]
theorem measurable_squaredErrorLoss (θ : ℝ) : Measurable (squaredErrorLoss θ) := by
  unfold squaredErrorLoss
  fun_prop

/-- The *centre* of a weight function `w ≥ 0` on the real line: `∫ g w(g) dg / ∫ w(g) dg`
(and `0` if the integrals do not converge). -/
def weightedMean (w : ℝ → ℝ≥0∞) : ℝ := (∫ g, g * (w g).toReal) / ∫ g, (w g).toReal

/-- **The centre minimizes the weighted squared error.** If the weight `w` has finite mass and
`∫ (b₀ + g)² w(g) dg < ∞` for some `b₀`, then `b = -m(w)` minimizes `b ↦ ∫ (b + g)² w(g) dg`. -/
theorem lintegral_sq_neg_weightedMean_add_le {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    (h1 : ∫⁻ g, w g ≠ ∞) {b₀ : ℝ} (h2 : ∫⁻ g, ENNReal.ofReal ((b₀ + g) ^ 2) * w g ≠ ∞) (b : ℝ) :
    ∫⁻ g, ENNReal.ofReal ((-weightedMean w + g) ^ 2) * w g ≤
      ∫⁻ g, ENNReal.ofReal ((b + g) ^ 2) * w g := by
  set ν : Measure ℝ := volume.withDensity w with hν_def
  have hν (F : ℝ → ℝ≥0∞) (hF : Measurable F) : ∫⁻ g, F g * w g = ∫⁻ g, F g ∂ν := by
    rw [hν_def, lintegral_withDensity_eq_lintegral_mul _ hw hF]
    simp only [Pi.mul_apply, mul_comm]
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity h1
  have hfin : ∀ᵐ g, w g < ∞ := ae_lt_top hw h1
  -- integrability of `(b₀ + g)²`, `g` and `g²` against `ν`
  have hsq₀ : Integrable (fun g ↦ (b₀ + g) ^ 2) ν := by
    rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Filter.Eventually.of_forall fun g ↦ sq_nonneg _), ← hν _ (by fun_prop)]
    exact h2
  have hlin₀ : Integrable (fun g ↦ b₀ + g) ν := by
    refine (hsq₀.add (integrable_const 1)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [abs_mul_abs_self (b₀ + g), abs_nonneg (b₀ + g)]
  have hid : Integrable (fun g : ℝ ↦ g) ν :=
    (hlin₀.sub (integrable_const b₀)).congr (Filter.Eventually.of_forall fun g ↦ by simp)
  have hsq : Integrable (fun g : ℝ ↦ g ^ 2) ν :=
    ((hsq₀.sub (hlin₀.const_mul (2 * b₀))).add (integrable_const (b₀ ^ 2))).congr
      (Filter.Eventually.of_forall fun g ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  -- the weighted squared error is a quadratic in `b`
  set M := ν.real Set.univ
  set S := ∫ g, g ∂ν
  set Q := ∫ g, g ^ 2 ∂ν
  have key (c : ℝ) :
      ∫⁻ g, ENNReal.ofReal ((c + g) ^ 2) * w g = ENNReal.ofReal (c ^ 2 * M + 2 * c * S + Q) := by
    have hc : Integrable (fun g ↦ (c + g) ^ 2) ν :=
      ((integrable_const (c ^ 2)).add ((hid.const_mul (2 * c)).add hsq)).congr
        (Filter.Eventually.of_forall fun g ↦ by simp only [Pi.add_apply]; ring)
    rw [hν _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hc
      (Filter.Eventually.of_forall fun g ↦ sq_nonneg _)]
    congr 1
    calc ∫ g, (c + g) ^ 2 ∂ν = ∫ g, (c ^ 2 + (2 * c * g + g ^ 2)) ∂ν :=
          integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by ring)
      _ = c ^ 2 * M + 2 * c * S + Q := by
        have hA : Integrable (fun g ↦ 2 * c * g + g ^ 2) ν := (hid.const_mul (2 * c)).add hsq
        have hB : Integrable (fun g : ℝ ↦ 2 * c * g) ν := hid.const_mul (2 * c)
        rw [integral_add (integrable_const _) hA, integral_add hB hsq, integral_const,
          integral_const_mul, smul_eq_mul]
        ring
  -- the centre of `w` is `S / M`
  have hS : ∫ g, g * (w g).toReal = S := by
    change _ = ∫ g, g ∂(volume.withDensity w)
    rw [integral_withDensity_eq_integral_toReal_smul hw hfin]
    simp only [smul_eq_mul, mul_comm]
  have hM : ∫ g, (w g).toReal = M := by
    change _ = (volume.withDensity w).real Set.univ
    rw [integral_toReal hw.aemeasurable hfin, measureReal_def,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hmean : weightedMean w = S / M := by rw [weightedMean, hS, hM]
  rw [key, key, hmean]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases measureReal_nonneg.eq_or_lt with hM0 | hMpos
  · have hν0 : ν = 0 := by
      rw [← measure_univ_eq_zero]
      rcases (ENNReal.toReal_eq_zero_iff _).1 hM0.symm with h | h
      · exact h
      · exact absurd h (measure_ne_top _ _)
    have hS0 : S = 0 := by simp [S, hν0]
    have hM' : 0 ≤ M := measureReal_nonneg
    rw [hS0]
    nlinarith [mul_nonneg (sq_nonneg b) hM']
  · have hMne : M ≠ 0 := hMpos.ne'
    have h1 : (-(S / M)) ^ 2 * M + 2 * -(S / M) * S = -(S ^ 2 / M) := by
      field_simp
      ring
    have h2 : b ^ 2 * M + 2 * b * S + S ^ 2 / M = (b * M + S) ^ 2 / M := by
      field_simp
      ring
    have h3 : 0 ≤ (b * M + S) ^ 2 / M := by positivity
    linarith

/-- The weighted squared error `∫ (c h - 1)² dν` is the quadratic `c² ∫ h² - 2 c ∫ h + ν(univ)`. -/
theorem lintegral_mul_sub_one_sq_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {h : α → ℝ} (hm : Measurable h)
    (hsq : Integrable (fun x ↦ h x ^ 2) ν) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((c * h x - 1) ^ 2) ∂ν =
      ENNReal.ofReal (c ^ 2 * ∫ x, h x ^ 2 ∂ν - 2 * c * ∫ x, h x ∂ν + ν.real Set.univ) := by
  have hint : Integrable h ν := by
    refine (hsq.add (integrable_const 1)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [abs_mul_abs_self (h x), abs_nonneg (h x)]
  have hc : Integrable (fun x ↦ (c * h x - 1) ^ 2) ν :=
    (((hsq.const_mul (c ^ 2)).sub (hint.const_mul (2 * c))).add (integrable_const 1)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  rw [← ofReal_integral_eq_lintegral_ofReal hc
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)]
  congr 1
  calc ∫ x, (c * h x - 1) ^ 2 ∂ν = ∫ x, (c ^ 2 * h x ^ 2 - 2 * c * h x + 1) ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    _ = _ := by
      have h1 : Integrable (fun x ↦ c ^ 2 * h x ^ 2) ν := hsq.const_mul _
      have h2 : Integrable (fun x ↦ 2 * c * h x) ν := hint.const_mul _
      have h12 : Integrable (fun x ↦ c ^ 2 * h x ^ 2 - 2 * c * h x) ν := h1.sub h2
      rw [integral_add h12 (integrable_const 1), integral_sub h1 h2,
        integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, mul_one]

/-- **Least squares through the origin.** For a finite measure `ν` and a function `h` with
`∫ h² dν < ∞`, the coefficient `b = ∫ h dν / ∫ h² dν` minimizes `b ↦ ∫ (b h - 1)² dν`. This is
the conditional risk minimization behind the Pitman estimator of a scale parameter, with
`h = g^r` and loss `(a / σ^r - 1)²`. -/
theorem lintegral_mul_sub_one_sq_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {h : α → ℝ} (hm : Measurable h)
    (hsq : Integrable (fun x ↦ h x ^ 2) ν) (b : ℝ) :
    ∫⁻ x, ENNReal.ofReal (((∫ x, h x ∂ν) / (∫ x, h x ^ 2 ∂ν) * h x - 1) ^ 2) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal ((b * h x - 1) ^ 2) ∂ν := by
  have key (c : ℝ) := lintegral_mul_sub_one_sq_eq hm hsq c
  set A := ∫ x, h x ^ 2 ∂ν
  set B := ∫ x, h x ∂ν
  set M := ν.real Set.univ
  rw [key, key]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · -- `h = 0` almost everywhere, so `B = 0`
    have hh : ∀ᵐ x ∂ν, h x = 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (h x)) hsq).1 hA0.symm
      filter_upwards [this] with x hx
      simpa using hx
    have hB0 : B = 0 := by
      simp only [B]
      rw [integral_congr_ae hh, integral_zero]
    rw [← hA0, hB0]
    simp
  · have hAne : A ≠ 0 := hApos.ne'
    have h1 : (B / A) ^ 2 * A - 2 * (B / A) * B = -(B ^ 2 / A) := by
      field_simp
      ring
    have h2 : b ^ 2 * A - 2 * b * B + B ^ 2 / A = (b * A - B) ^ 2 / A := by
      field_simp
      ring
    have h3 : 0 ≤ (b * A - B) ^ 2 / A := by positivity
    linarith

/-- **Least squares.** If `u²` and `v²` are integrable, `b = -∫ u v / ∫ u²` minimizes
`b ↦ ∫ (b u + v)² dν`. -/
theorem lintegral_mul_add_sq_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {u v : α → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hu2 : Integrable (fun x ↦ u x ^ 2) ν)
    (hv2 : Integrable (fun x ↦ v x ^ 2) ν) (b : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((-(∫ x, u x * v x ∂ν) / (∫ x, u x ^ 2 ∂ν) * u x + v x) ^ 2) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal ((b * u x + v x) ^ 2) ∂ν := by
  have huv : Integrable (fun x ↦ u x * v x) ν := by
    refine ((hu2.add hv2).div_const 2).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
  set A := ∫ x, u x ^ 2 ∂ν
  set B := ∫ x, u x * v x ∂ν
  set C := ∫ x, v x ^ 2 ∂ν
  have key (c : ℝ) :
      ∫⁻ x, ENNReal.ofReal ((c * u x + v x) ^ 2) ∂ν =
        ENNReal.ofReal (c ^ 2 * A + 2 * c * B + C) := by
    have h1 : Integrable (fun x ↦ c ^ 2 * u x ^ 2) ν := hu2.const_mul _
    have h2 : Integrable (fun x ↦ 2 * c * (u x * v x)) ν := huv.const_mul _
    have h12 : Integrable (fun x ↦ c ^ 2 * u x ^ 2 + 2 * c * (u x * v x)) ν := h1.add h2
    have hc : Integrable (fun x ↦ (c * u x + v x) ^ 2) ν :=
      (h12.add hv2).congr (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)
    rw [← ofReal_integral_eq_lintegral_ofReal hc (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)]
    congr 1
    calc ∫ x, (c * u x + v x) ^ 2 ∂ν = ∫ x, (c ^ 2 * u x ^ 2 + 2 * c * (u x * v x) + v x ^ 2) ∂ν :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
      _ = _ := by rw [integral_add h12 hv2, integral_add h1 h2, integral_const_mul,
          integral_const_mul]
  rw [key, key]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · have hh : ∀ᵐ x ∂ν, u x = 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (u x)) hu2).1 hA0.symm
      filter_upwards [this] with x hx
      simpa using hx
    have hB0 : B = 0 := by
      simp only [B]
      rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hh.mono fun x hx ↦ by simp [hx]),
        integral_zero]
    rw [← hA0, hB0]
    simp
  · have hAne : A ≠ 0 := hApos.ne'
    have h1 : (-B / A) ^ 2 * A + 2 * (-B / A) * B = -(B ^ 2 / A) := by
      field_simp
      ring
    have h2 : b ^ 2 * A + 2 * b * B + B ^ 2 / A = (b * A + B) ^ 2 / A := by
      field_simp
      ring
    have h3 : 0 ≤ (b * A + B) ^ 2 / A := by positivity
    linarith

/-! ### The Pitman estimator -/

namespace AddCrossSectionEquiv

variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [AddAction ℝ Ω]
  (e : AddCrossSectionEquiv ℝ Y Ω) (f : Ω → ℝ≥0∞)

/-- The **Pitman estimator** of a location parameter: `x ↦ groupPart x - m(w)`, where `m(w)` is the
centre of the conditional weight `w g = f (g +ᵥ s y)` along the orbit of `x`, `y = basePart x`. -/
def pitman (x : Ω) : ℝ :=
  e.groupPart x - weightedMean (fun g ↦ f (g +ᵥ e.sec (e.basePart x)))

variable {e f}

theorem pitman_sec (y : Y) : e.pitman f (e.sec y) = -weightedMean (fun g ↦ f (g +ᵥ e.sec y)) := by
  simp [pitman, e.groupPart_sec, e.basePart_sec]

/-- The Pitman estimator is equivariant, everywhere. -/
theorem isAddEquivariantMap_pitman : IsAddEquivariantMap ℝ (e.pitman f) := fun g x ↦ by
  simp only [pitman, e.groupPart_vadd, e.basePart_vadd, vadd_eq_add]
  ring

theorem measurable_vadd_sec : Measurable fun p : Y × ℝ ↦ p.2 +ᵥ e.sec p.1 := by
  have : (fun p : Y × ℝ ↦ p.2 +ᵥ e.sec p.1) = fun p ↦ e.equiv (p.2, p.1) := by
    funext p; rw [e.equiv_apply]
  rw [this]
  exact e.equiv.measurable.comp measurable_swap

theorem measurable_pitman (hf : Measurable f) : Measurable (e.pitman f) := by
  have hw : Measurable fun p : Y × ℝ ↦ (f (p.2 +ᵥ e.sec p.1)).toReal :=
    (hf.comp measurable_vadd_sec).ennreal_toReal
  have hS : Measurable fun y : Y ↦ ∫ g, g * (f (g +ᵥ e.sec y)).toReal :=
    (measurable_snd.mul hw).stronglyMeasurable.integral_prod_right'.measurable
  have hM : Measurable fun y : Y ↦ ∫ g, (f (g +ᵥ e.sec y)).toReal :=
    hw.stronglyMeasurable.integral_prod_right'.measurable
  exact e.measurable_groupPart.sub ((hS.div hM).comp e.measurable_basePart)

theorem addCondRisk_squaredErrorLoss (y : Y) (b : ℝ) :
    addCondRisk e volume (fun _ ↦ 1) f squaredErrorLoss y b =
      ∫⁻ g, ENNReal.ofReal ((b + g) ^ 2) * f (g +ᵥ e.sec y) := by
  simp [addCondRisk, squaredErrorLoss, sub_neg_eq_add]

/-- **The Pitman estimator is minimum risk equivariant**, assuming that for almost every point `y`
of the cross-section the conditional weight `g ↦ f (g +ᵥ s y)` has finite mass and some action has
finite conditional risk. -/
theorem isAddMRE_pitman_of_ae [MeasurableConstVAdd ℝ Ω] {μ : Measure Ω} {τ : Measure Y}
    (h : HasAddOrbitIntegral (volume : Measure ℝ) (fun _ ↦ 1) μ τ e.sec e.basePart)
    (hf : Measurable f)
    (hw : ∀ᵐ y ∂τ, ∫⁻ g : ℝ, f (g +ᵥ e.sec y) ≠ ∞ ∧
      ∃ b₀ : ℝ, ∫⁻ g, ENNReal.ofReal ((b₀ + g) ^ 2) * f (g +ᵥ e.sec y) ≠ ∞) :
    IsAddMRE ℝ squaredErrorLoss (addGroupFamily (μ.withDensity f)) (e.pitman f) := by
  refine isAddMRE_of_ae_addCondRisk_le h hf isAddInvariantLoss_squaredErrorLoss
    (measurable_squaredErrorLoss 0) (measurable_pitman hf) isAddEquivariantMap_pitman ?_
  filter_upwards [hw] with y ⟨hmy, b₀, hy⟩ b
  rw [pitman_sec, addCondRisk_squaredErrorLoss, addCondRisk_squaredErrorLoss]
  exact lintegral_sq_neg_weightedMean_add_le (hf.comp (measurable_vadd_sec.comp
    measurable_prodMk_left)) hmy hy b

/-- **The Pitman estimator is minimum risk equivariant** (Pitman 1939; Lehmann–Casella,
Theorem 3.1.20). In the location model `X = θ +ᵥ X₀`, `X₀ ∼ f μ`, where `μ` integrates along
orbits with Lebesgue measure, if some measurable equivariant estimator has finite risk then the
Pitman estimator is MRE under squared error loss. -/
theorem isAddMRE_pitman [MeasurableConstVAdd ℝ Ω] {μ : Measure Ω} {τ : Measure Y}
    (h : HasAddOrbitIntegral (volume : Measure ℝ) (fun _ ↦ 1) μ τ e.sec e.basePart)
    (hf : Measurable f) (hfin : ∫⁻ x, f x ∂μ ≠ ∞)
    (hrisk : ∃ d₀ : Ω → ℝ, Measurable d₀ ∧ IsAddEquivariantMap ℝ d₀ ∧
      risk squaredErrorLoss (addGroupFamily (μ.withDensity f)) d₀ 0 ≠ ∞) :
    IsAddMRE ℝ squaredErrorLoss (addGroupFamily (μ.withDensity f)) (e.pitman f) := by
  obtain ⟨d₀, hd₀, hde₀, hr⟩ := hrisk
  refine isAddMRE_pitman_of_ae h hf ?_
  have hjoint : Measurable fun p : Y × ℝ ↦ f (p.2 +ᵥ e.sec p.1) := hf.comp measurable_vadd_sec
  -- the conditional risk of `d₀` is finite almost everywhere
  rw [risk_eq_lintegral_addCondRisk h hf isAddInvariantLoss_squaredErrorLoss
    (measurable_squaredErrorLoss 0) hd₀ hde₀] at hr
  simp_rw [addCondRisk_squaredErrorLoss] at hr
  have hd₀' : Measurable fun p : Y × ℝ ↦ d₀ (e.sec p.1) :=
    hd₀.comp (e.measurable_sec.comp measurable_fst)
  have hr' := ae_lt_top' (Measurable.lintegral_prod_right' (f := fun p : Y × ℝ ↦
    ENNReal.ofReal ((d₀ (e.sec p.1) + p.2) ^ 2) * f (p.2 +ᵥ e.sec p.1))
    (((hd₀'.add measurable_snd).pow_const 2).ennreal_ofReal.mul hjoint)).aemeasurable hr
  -- the conditional weights have finite mass almost everywhere
  rw [h.lintegral_eq f hf] at hfin
  simp only [mul_one] at hfin
  have hm := ae_lt_top' (Measurable.lintegral_prod_right' hjoint).aemeasurable hfin
  filter_upwards [hr', hm] with y hy hmy
  exact ⟨hmy.ne, _, hy.ne⟩

/-- **The Pitman estimator is the posterior mean for the flat prior**: where the conditional weight
along the orbit of `x` and its first moment are integrable, with positive mass,
`pitman x = ∫ θ f(-θ +ᵥ x) dθ / ∫ f(-θ +ᵥ x) dθ`. -/
theorem pitman_eq_posterior_mean (x : Ω)
    (h0 : Integrable fun g : ℝ ↦ (f (g +ᵥ e.sec (e.basePart x))).toReal)
    (h1 : Integrable fun g : ℝ ↦ g * (f (g +ᵥ e.sec (e.basePart x))).toReal)
    (hpos : ∫ g : ℝ, (f (g +ᵥ e.sec (e.basePart x))).toReal ≠ 0) :
    e.pitman f x = (∫ θ : ℝ, θ * (f (-θ +ᵥ x)).toReal) / ∫ θ : ℝ, (f (-θ +ᵥ x)).toReal := by
  have hx (θ : ℝ) : -θ +ᵥ x = (e.groupPart x - θ) +ᵥ e.sec (e.basePart x) := by
    conv_lhs => rw [← e.groupPart_vadd_sec x]
    rw [vadd_vadd]
    congr 1
    ring
  simp_rw [hx]
  have hD := integral_sub_left_eq_self (fun g ↦ (f (g +ᵥ e.sec (e.basePart x))).toReal) volume
    (e.groupPart x)
  have hN := integral_sub_left_eq_self
    (fun g ↦ (e.groupPart x - g) * (f (g +ᵥ e.sec (e.basePart x))).toReal) volume (e.groupPart x)
  simp only [sub_sub_cancel] at hD hN
  rw [hD, hN]
  simp_rw [sub_mul]
  rw [integral_sub (h0.const_mul (e.groupPart x)) h1, integral_const_mul, pitman, weightedMean]
  field_simp

end AddCrossSectionEquiv

end ProbabilityTheory
