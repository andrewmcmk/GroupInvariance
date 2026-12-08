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
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Pitman estimator of a location parameter

Let the translation group `Multiplicative ℝ` of the real line act freely on a sample space `Ω`
with a global cross-section `e`, so that every point is `x = g • s y` with `g = groupPart x` and
`y = basePart x`. Consider the location model in which `X = θ • X₀` and `X₀` has density `f` with
respect to a measure `μ` that integrates along orbits with Lebesgue measure `translationHaar`.
(For a sample of size `n + 1` from a density `f₀ (x - θ)` this is Lebesgue measure on `ℝⁿ⁺¹` with
the cross-section of residuals.) Along the orbit of `s y` the density is the *conditional weight*
`w_y c = f (ofAdd c • s y)`, and under squared error loss the conditional risk of the action `b` is
`∫ (b + c)² w_y(c) dc`.

The **Pitman estimator** is `x ↦ toAdd (groupPart x) - m(w_{basePart x})`, where
`m(w) = ∫ c w / ∫ w` is the centre of the weight. It is equivariant by construction, also off the
set where the integrals converge (where `m = 0`), and, on that set, it is the posterior mean of `θ`
for the flat prior: `∫ θ f((ofAdd θ)⁻¹ • x) dθ / ∫ f((ofAdd θ)⁻¹ • x) dθ`
(`pitman_eq_posterior_mean`).

**Theorem (Pitman; Lehmann–Casella, Theorem 3.1.20).** If some equivariant estimator has finite
risk, the Pitman estimator is minimum risk equivariant under squared error loss.

The proof: finite risk of one equivariant estimator forces the weights `w_y` to have finite mass and
finite second moment for almost every `y`; for such a weight, `b ↦ ∫ (b + g)² w(g) dg` is a least
squares problem, minimized at `b = -m(w)`; and minimizing the conditional risk on the cross-section
gives an MRE rule.

The least squares lemmas are stated for an arbitrary measure, and include the windowed versions
used for the minimaxity of Pitman estimators (`Statlib.Invariance.Minimax`,
`HuntSteinEstimation_Examples`).

## Main definitions

* `ProbabilityTheory.lsqCoeff`: the least squares coefficient `-∫ u v / ∫ u²`.
* `ProbabilityTheory.weightedMean`: the centre `∫ g w(g) dg / ∫ w(g) dg` of a weight function.
* `ProbabilityTheory.CrossSectionEquiv.pitman`: the Pitman estimator.

## Main statements

* `ProbabilityTheory.lintegral_mul_add_sq_le`: least squares, `b = lsqCoeff ν u v` minimizes
  `b ↦ ∫ (b u + v)² dν`; `lintegral_mul_sub_one_sq_le` and `lintegral_mul_sub_one_sq_eq` treat
  `b ↦ ∫ (b h - 1)² dν`.
* `ProbabilityTheory.tendsto_lsqCoeff_restrict`,
  `ProbabilityTheory.lintegral_sq_le_liminf_restrict`,
  `ProbabilityTheory.lintegral_lsq_le_iSup_lintegral_iInf`: least squares on windows exhausting
  the space, and Fatou's lemma.
* `ProbabilityTheory.lintegral_sq_neg_weightedMean_add_le`: the centre minimizes the weighted
  squared error.
* `ProbabilityTheory.CrossSectionEquiv.isMRE_pitman`: the Pitman estimator is MRE if some
  equivariant estimator has finite risk; `isMRE_pitman_of_ae` assumes instead that almost every
  conditional weight has finite mass and finite second moment.
* `ProbabilityTheory.CrossSectionEquiv.pitman_eq_posterior_mean`: the posterior mean formula.

## References

* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer (1998),
  Section 3.1.
* E. J. G. Pitman, *The estimation of the location and scale parameters of a continuous
  population of any given form*, Biometrika 30 (1939).
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Least squares -/

section LeastSquares

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {u v : α → ℝ}

/-- The *least squares coefficient* `-∫ u v dν / ∫ u² dν`, which minimizes `b ↦ ∫ (b u + v)² dν`
(`lintegral_mul_add_sq_le`). -/
def lsqCoeff (ν : Measure α) (u v : α → ℝ) : ℝ := -(∫ x, u x * v x ∂ν) / ∫ x, u x ^ 2 ∂ν

/-- The least squares risk `∫ (c u + v)² dν` is the quadratic `c² ∫ u² + 2 c ∫ u v + ∫ v²`. -/
theorem lintegral_ofReal_mul_add_sq (hu : Measurable u) (hv : Measurable v)
    (hu2 : Integrable (fun x ↦ u x ^ 2) ν) (hv2 : Integrable (fun x ↦ v x ^ 2) ν) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((c * u x + v x) ^ 2) ∂ν =
      ENNReal.ofReal (c ^ 2 * ∫ x, u x ^ 2 ∂ν + 2 * c * ∫ x, u x * v x ∂ν + ∫ x, v x ^ 2 ∂ν) := by
  have h1 := hu2.const_mul (c ^ 2)
  have h2 : Integrable (fun x ↦ 2 * c * (u x * v x)) ν :=
    (((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2 hu2).integrable_mul
      ((memLp_two_iff_integrable_sq hv.aestronglyMeasurable).2 hv2)).const_mul (2 * c)
  have h12 : Integrable (fun x ↦ c ^ 2 * u x ^ 2 + 2 * c * (u x * v x)) ν := h1.add h2
  have h : (fun x ↦ (c * u x + v x) ^ 2) =
      fun x ↦ c ^ 2 * u x ^ 2 + 2 * c * (u x * v x) + v x ^ 2 := by
    ext; ring
  rw [← ofReal_integral_eq_lintegral_ofReal (h ▸ h12.add hv2) (ae_of_all _ fun _ ↦ sq_nonneg _),
    h, integral_add h12 hv2, integral_add h1 h2, integral_const_mul, integral_const_mul]

/-- **Least squares.** If `u²` and `v²` are integrable, the least squares coefficient
`b = -∫ u v / ∫ u²` minimizes `b ↦ ∫ (b u + v)² dν`. -/
theorem lintegral_mul_add_sq_le (hu : Measurable u) (hv : Measurable v)
    (hu2 : Integrable (fun x ↦ u x ^ 2) ν) (hv2 : Integrable (fun x ↦ v x ^ 2) ν) (b : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((lsqCoeff ν u v * u x + v x) ^ 2) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal ((b * u x + v x) ^ 2) ∂ν := by
  rw [lintegral_ofReal_mul_add_sq hu hv hu2 hv2, lintegral_ofReal_mul_add_sq hu hv hu2 hv2,
    lsqCoeff]
  have hA0 : 0 ≤ ∫ x, u x ^ 2 ∂ν := integral_nonneg fun x ↦ sq_nonneg (u x)
  -- if `∫ u² = 0` then `u = 0` almost everywhere, hence `∫ u v = 0`
  have hB : ∫ x, u x ^ 2 ∂ν = 0 → ∫ x, u x * v x ∂ν = 0 := fun hA ↦ integral_eq_zero_of_ae <|
    ((integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (u x)) hu2).1 hA).mono fun x hx ↦ by
      simp_all
  generalize ∫ x, u x ^ 2 ∂ν = A at hA0 hB ⊢
  generalize ∫ x, u x * v x ∂ν = B at hB ⊢
  refine ENNReal.ofReal_le_ofReal ?_
  rcases hA0.eq_or_lt with rfl | hA
  · simp [hB rfl]
  · have key : b ^ 2 * A + 2 * b * B - ((-B / A) ^ 2 * A + 2 * (-B / A) * B) =
        A * (b + B / A) ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg hA.le (sq_nonneg (b + B / A))]

/-- The weighted squared error `∫ (c h - 1)² dν` is the quadratic `c² ∫ h² - 2 c ∫ h + ν(univ)`. -/
theorem lintegral_mul_sub_one_sq_eq [IsFiniteMeasure ν] {h : α → ℝ} (hm : Measurable h)
    (hsq : Integrable (fun x ↦ h x ^ 2) ν) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((c * h x - 1) ^ 2) ∂ν =
      ENNReal.ofReal (c ^ 2 * ∫ x, h x ^ 2 ∂ν - 2 * c * ∫ x, h x ∂ν + ν.real Set.univ) := by
  simpa [sub_eq_add_neg, integral_neg] using
    lintegral_ofReal_mul_add_sq (v := fun _ ↦ -1) hm measurable_const hsq (integrable_const _) c

/-- **Least squares through the origin.** For a finite measure `ν` and a function `h` with
`∫ h² dν < ∞`, the coefficient `b = ∫ h dν / ∫ h² dν` minimizes `b ↦ ∫ (b h - 1)² dν`. This is
the conditional risk minimization behind the Pitman estimator of a scale parameter, with
`h = g^r` and loss `(a / σ^r - 1)²`. -/
theorem lintegral_mul_sub_one_sq_le [IsFiniteMeasure ν] {h : α → ℝ} (hm : Measurable h)
    (hsq : Integrable (fun x ↦ h x ^ 2) ν) (b : ℝ) :
    ∫⁻ x, ENNReal.ofReal (((∫ x, h x ∂ν) / (∫ x, h x ^ 2 ∂ν) * h x - 1) ^ 2) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal ((b * h x - 1) ^ 2) ∂ν := by
  simpa [lsqCoeff, integral_neg, sub_eq_add_neg] using
    lintegral_mul_add_sq_le (v := fun _ ↦ -1) hm measurable_const hsq (integrable_const _) b

/-- The least squares coefficient against a measurable family of weighted measures `w_y ρ` is
measurable in `y`. -/
theorem measurable_lsqCoeff_withDensity {Y : Type*} [MeasurableSpace Y] {ρ : Measure α}
    [SFinite ρ] {w : Y → α → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) (hu : Measurable u)
    (hv : Measurable v) : Measurable fun y ↦ lsqCoeff (ρ.withDensity (w y)) u v := by
  have h (y : Y) : (Kernel.const Y ρ).withDensity w y = ρ.withDensity (w y) := by
    rw [Kernel.withDensity_apply _ hw, Kernel.const_apply]
  simp_rw [← h]
  exact (hu.mul hv).stronglyMeasurable.integral_kernel.measurable.neg.div
    (hu.pow_const 2).stronglyMeasurable.integral_kernel.measurable

/-! ### Least squares on windows -/

/-- **The window coefficients converge.** If the windows `C j` eventually contain every point,
the least squares coefficients on the windows converge to the global one. -/
theorem tendsto_lsqCoeff_restrict (hu : Measurable u) (hv : Measurable v)
    (hu2 : Integrable (fun x ↦ u x ^ 2) ν) (hv2 : Integrable (fun x ↦ v x ^ 2) ν)
    {C : ℕ → Set α} (hC : ∀ j, MeasurableSet (C j)) (hev : ∀ x, ∀ᶠ j in atTop, x ∈ C j) :
    Tendsto (fun j ↦ lsqCoeff (ν.restrict (C j)) u v) atTop (𝓝 (lsqCoeff ν u v)) := by
  -- dominated convergence for the integrals over the windows
  have hlim {w : α → ℝ} (hw : Integrable w ν) :
      Tendsto (fun j ↦ ∫ x in C j, w x ∂ν) atTop (𝓝 (∫ x, w x ∂ν)) := by
    simp_rw [← integral_indicator (hC _)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖w x‖)
      (fun j ↦ (hw.indicator (hC j)).aestronglyMeasurable) hw.norm
      (fun j ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ _)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [hev x] with j hj
    rw [Set.indicator_of_mem hj]
  by_cases h0 : ∫ x, u x ^ 2 ∂ν = 0
  · -- a null weight: all the denominators vanish and all the coefficients are `0`
    have hj0 (j : ℕ) : ∫ x in C j, u x ^ 2 ∂ν = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [← h0]
      exact setIntegral_le_integral hu2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
    simp only [lsqCoeff, hj0, h0, div_zero, tendsto_const_nhds]
  · exact (hlim (((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2 hu2).integrable_mul
      ((memLp_two_iff_integrable_sq hv.aestronglyMeasurable).2 hv2))).neg.div (hlim hu2) h0

/-- **Fatou's lemma for windowed least squares.** The global least squares risk is at most the
lower limit of the least squares risks on the windows. -/
theorem lintegral_sq_le_liminf_restrict (hu : Measurable u) (hv : Measurable v)
    (hu2 : Integrable (fun x ↦ u x ^ 2) ν) (hv2 : Integrable (fun x ↦ v x ^ 2) ν)
    {C : ℕ → Set α} (hC : ∀ j, MeasurableSet (C j)) (hev : ∀ x, ∀ᶠ j in atTop, x ∈ C j) :
    ∫⁻ x, ENNReal.ofReal ((lsqCoeff ν u v * u x + v x) ^ 2) ∂ν ≤
      liminf (fun j ↦ ∫⁻ x in C j, ENNReal.ofReal
        ((lsqCoeff (ν.restrict (C j)) u v * u x + v x) ^ 2) ∂ν) atTop := by
  have hb := tendsto_lsqCoeff_restrict hu hv hu2 hv2 hC hev
  simp_rw [← lintegral_indicator (hC _)]
  refine le_trans (lintegral_mono fun x ↦ le_of_eq ?_) (lintegral_liminf_le fun j ↦ ?_)
  · refine (Tendsto.liminf_eq ?_).symm
    refine ((ENNReal.continuous_ofReal.tendsto _).comp
      (((hb.mul_const (u x)).add_const (v x)).pow 2)).congr' ?_
    filter_upwards [hev x] with j hj
    rw [Set.indicator_of_mem hj, Function.comp_apply]
  · exact (((measurable_const.mul hu).add hv).pow_const 2).ennreal_ofReal.indicator (hC j)

/-- **Least squares on windows, integrated.** Let `ν_y = w_y ρ` be a measurable family of
weighted measures such that `u²` and `v²` are `ν_y`-integrable for `τ`-almost every `y`, and let the
windows `C j` eventually contain every point. Then the integrated least squares risk is at most the
supremum over `j` of the integrated minimal least squares risks on the windows. -/
theorem lintegral_lsq_le_iSup_lintegral_iInf {Y : Type*} [MeasurableSpace Y] {ρ : Measure α}
    [SFinite ρ] {w : Y → α → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) {τ : Measure Y}
    (hu : Measurable u) (hv : Measurable v)
    (h2 : ∀ᵐ y ∂τ, Integrable (fun x ↦ u x ^ 2) (ρ.withDensity (w y)) ∧
      Integrable (fun x ↦ v x ^ 2) (ρ.withDensity (w y)))
    {C : ℕ → Set α} (hC : ∀ j, MeasurableSet (C j)) (hev : ∀ x, ∀ᶠ j in atTop, x ∈ C j) :
    ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((lsqCoeff (ρ.withDensity (w y)) u v * u x + v x) ^ 2)
        ∂ρ.withDensity (w y) ∂τ ≤
      ⨆ j, ∫⁻ y, ⨅ b, ∫⁻ x in C j, ENNReal.ofReal ((b * u x + v x) ^ 2)
        ∂ρ.withDensity (w y) ∂τ := by
  have hwy (y : Y) : Measurable (w y) := hw.comp measurable_prodMk_left
  -- the least squares risk on the `j`-th window at its own coefficient is measurable in `y`
  have hR (j : ℕ) : Measurable fun y ↦ ∫⁻ x in C j, ENNReal.ofReal
      ((lsqCoeff ((ρ.withDensity (w y)).restrict (C j)) u v * u x + v x) ^ 2)
        ∂ρ.withDensity (w y) := by
    have hc : Measurable fun y ↦ lsqCoeff ((ρ.withDensity (w y)).restrict (C j)) u v := by
      simp_rw [restrict_withDensity (hC j)]
      exact measurable_lsqCoeff_withDensity hw hu hv
    have hF : Measurable fun p : Y × α ↦ ENNReal.ofReal
        ((lsqCoeff ((ρ.withDensity (w p.1)).restrict (C j)) u v * u p.2 + v p.2) ^ 2) :=
      ((((hc.comp measurable_fst).mul (hu.comp measurable_snd)).add
        (hv.comp measurable_snd)).pow_const 2).ennreal_ofReal
    convert (hw.mul hF).lintegral_prod_right' (ν := ρ.restrict (C j)) using 2 with y
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (hwy y) ?_ (hC j)]
    exacts [lintegral_congr fun _ ↦ rfl, by fun_prop]
  -- Fatou's lemma on each orbit, then in `y`
  refine (lintegral_mono_ae (h2.mono fun y h ↦ lintegral_sq_le_liminf_restrict hu hv h.1 h.2 hC
    hev)).trans <| (lintegral_liminf_le hR).trans <| (liminf_le_limsup).trans <|
    limsup_le_iSup.trans <| iSup_mono fun j ↦ lintegral_mono_ae <| h2.mono fun y h ↦
    le_iInf fun b ↦ lintegral_mul_add_sq_le hu hv h.1.restrict h.2.restrict b

end LeastSquares

/-! ### The centre of a weight -/

section Centre

/-- The *centre* of a weight function `w ≥ 0` on the real line: `∫ g w(g) dg / ∫ w(g) dg`
(and `0` if the integrals do not converge). -/
def weightedMean (w : ℝ → ℝ≥0∞) : ℝ := (∫ g, g * (w g).toReal) / ∫ g, (w g).toReal

variable {w : ℝ → ℝ≥0∞}

/-- For a weight of finite mass, minus the centre is the least squares coefficient of
`b ↦ ∫ (b + g)² w(g) dg`. -/
theorem neg_weightedMean_eq_lsqCoeff (hw : Measurable w) (h1 : ∫⁻ g, w g ≠ ∞) :
    -weightedMean w = lsqCoeff (volume.withDensity w) (fun _ ↦ 1) id := by
  simp [lsqCoeff, weightedMean, integral_withDensity_eq_integral_toReal_smul hw (ae_lt_top hw h1),
    mul_comm, neg_div]

/-- If the weight `w` has finite mass and `∫ (b₀ + g)² w(g) dg < ∞` for some `b₀`, then `g ↦ g²`
is integrable against `w`. -/
theorem integrable_sq_withDensity (hw : Measurable w) (h1 : ∫⁻ g, w g ≠ ∞) {b₀ : ℝ}
    (h2 : ∫⁻ g, ENNReal.ofReal ((b₀ + g) ^ 2) * w g ≠ ∞) :
    Integrable (fun g : ℝ ↦ g ^ 2) (volume.withDensity w) := by
  have : IsFiniteMeasure (volume.withDensity w) := isFiniteMeasure_withDensity h1
  have h : MemLp (fun g : ℝ ↦ b₀ + g) 2 (volume.withDensity w) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop), ← lintegral_ofReal_ne_top_iff_integrable
      (by fun_prop) (ae_of_all _ fun _ ↦ sq_nonneg _),
      lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop)]
    simpa [mul_comm] using h2
  rw [← memLp_two_iff_integrable_sq (by fun_prop)]
  convert h.sub (memLp_const b₀) using 1
  ext; simp

/-- **The centre minimizes the weighted squared error.** If the weight `w` has finite mass and
`∫ (b₀ + g)² w(g) dg < ∞` for some `b₀`, then `b = -m(w)` minimizes `b ↦ ∫ (b + g)² w(g) dg`. -/
theorem lintegral_sq_neg_weightedMean_add_le (hw : Measurable w) (h1 : ∫⁻ g, w g ≠ ∞) {b₀ : ℝ}
    (h2 : ∫⁻ g, ENNReal.ofReal ((b₀ + g) ^ 2) * w g ≠ ∞) (b : ℝ) :
    ∫⁻ g, ENNReal.ofReal ((-weightedMean w + g) ^ 2) * w g ≤
      ∫⁻ g, ENNReal.ofReal ((b + g) ^ 2) * w g := by
  have : IsFiniteMeasure (volume.withDensity w) := isFiniteMeasure_withDensity h1
  have hν (c : ℝ) : ∫⁻ g, ENNReal.ofReal ((c + g) ^ 2) * w g =
      ∫⁻ g, ENNReal.ofReal ((c * 1 + id g) ^ 2) ∂volume.withDensity w := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop)]
    simp [mul_comm]
  rw [hν, hν, neg_weightedMean_eq_lsqCoeff hw h1]
  exact lintegral_mul_add_sq_le measurable_const measurable_id (integrable_const _)
    (integrable_sq_withDensity hw h1 h2) b

end Centre

/-! ### The Pitman estimator -/

namespace CrossSectionEquiv

open Multiplicative

variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [MulAction (Multiplicative ℝ) Ω]
  (e : CrossSectionEquiv (Multiplicative ℝ) Y Ω) (f : Ω → ℝ≥0∞)

/-- The **Pitman estimator** of a location parameter: `x ↦ toAdd (groupPart x) - m(w)`, where
`m(w)` is the centre of the conditional weight `w c = f (ofAdd c • s y)` along the orbit of `x`,
`y = basePart x`. -/
def pitman (x : Ω) : ℝ :=
  (e.groupPart x).toAdd - weightedMean (fun c ↦ f (ofAdd c • e.sec (e.basePart x)))

variable {e f}

theorem pitman_sec (y : Y) :
    e.pitman f (e.sec y) = -weightedMean (fun c ↦ f (ofAdd c • e.sec y)) := by
  simp [pitman, e.groupPart_sec, e.basePart_sec]

/-- The Pitman estimator is equivariant, everywhere. -/
theorem isEquivariantMap_pitman : IsEquivariantMap (Multiplicative ℝ) (e.pitman f) :=
  fun g x ↦ by
    simp only [pitman, e.groupPart_smul, e.basePart_smul, toAdd_mul, ← toAdd_vadd, vadd_eq_add]
    ring

theorem measurable_pitman (hf : Measurable f) : Measurable (e.pitman f) := by
  have hw : Measurable fun p : Y × ℝ ↦ (f (ofAdd p.2 • e.sec p.1)).toReal :=
    (hf.comp (e.measurable_smul_sec (measurable_ofAdd.comp measurable_snd)
      measurable_fst)).ennreal_toReal
  have hS : Measurable fun y : Y ↦ ∫ c, c * (f (ofAdd c • e.sec y)).toReal :=
    (measurable_snd.mul hw).stronglyMeasurable.integral_prod_right'.measurable
  have hM : Measurable fun y : Y ↦ ∫ c, (f (ofAdd c • e.sec y)).toReal :=
    hw.stronglyMeasurable.integral_prod_right'.measurable
  exact (measurable_toAdd.comp e.measurable_groupPart).sub ((hS.div hM).comp e.measurable_basePart)

/-- Under squared error loss the conditional risk of the action `b` is the weighted squared
error `∫ (b + toAdd g)² f (g • s y) dρ(g)`. -/
theorem condRisk_squaredErrorLoss (ρ : Measure (Multiplicative ℝ)) (y : Y) (b : ℝ) :
    condRisk e ρ (fun _ ↦ 1) f (squaredErrorLoss ∘ toAdd) y b =
      ∫⁻ g, ENNReal.ofReal ((b + g.toAdd) ^ 2) * f (g • e.sec y) ∂ρ := by
  simp [condRisk, squaredErrorLoss, sub_neg_eq_add]

/-- **The Pitman estimator is minimum risk equivariant**, assuming that for almost every point `y`
of the cross-section the conditional weight `c ↦ f (ofAdd c • s y)` has finite mass and some action
has finite conditional risk. -/
theorem isMRE_pitman_of_ae [MeasurableConstSMul (Multiplicative ℝ) Ω] {μ : Measure Ω}
    {τ : Measure Y} (h : HasOrbitIntegral translationHaar (fun _ ↦ 1) μ τ e.sec e.basePart)
    (hf : Measurable f)
    (hw : ∀ᵐ y ∂τ, ∫⁻ c : ℝ, f (ofAdd c • e.sec y) ≠ ∞ ∧
      ∃ b₀ : ℝ, ∫⁻ c, ENNReal.ofReal ((b₀ + c) ^ 2) * f (ofAdd c • e.sec y) ≠ ∞) :
    IsMRE (Multiplicative ℝ) (squaredErrorLoss ∘ toAdd) (groupFamily (μ.withDensity f))
      (e.pitman f) := by
  refine isMRE_of_ae_condRisk_le h hf isInvariantLoss_squaredErrorLoss_comp_toAdd
    (measurable_squaredErrorLoss _) (measurable_pitman hf) isEquivariantMap_pitman ?_
  filter_upwards [hw] with y ⟨hmy, b₀, hy⟩ b
  simp only [pitman_sec, condRisk_squaredErrorLoss, lintegral_translationHaar, toAdd_ofAdd]
  exact lintegral_sq_neg_weightedMean_add_le
    (hf.comp (e.measurable_smul_sec measurable_ofAdd measurable_const)) hmy hy b

/-- **The Pitman estimator is minimum risk equivariant** (Pitman 1939; Lehmann–Casella,
Theorem 3.1.20). In the location model `X = θ • X₀`, `X₀ ∼ f μ`, where the translation group
`Multiplicative ℝ` acts and `μ` integrates along orbits with Lebesgue measure `translationHaar`, if
some measurable equivariant estimator has finite risk then the Pitman estimator is MRE under
squared error loss. -/
theorem isMRE_pitman [MeasurableConstSMul (Multiplicative ℝ) Ω] {μ : Measure Ω} {τ : Measure Y}
    (h : HasOrbitIntegral translationHaar (fun _ ↦ 1) μ τ e.sec e.basePart)
    (hf : Measurable f) (hfin : ∫⁻ x, f x ∂μ ≠ ∞)
    (hrisk : ∃ d₀ : Ω → ℝ, Measurable d₀ ∧ IsEquivariantMap (Multiplicative ℝ) d₀ ∧
      risk (squaredErrorLoss ∘ toAdd) (groupFamily (μ.withDensity f)) d₀ 1 ≠ ∞) :
    IsMRE (Multiplicative ℝ) (squaredErrorLoss ∘ toAdd) (groupFamily (μ.withDensity f))
      (e.pitman f) := by
  obtain ⟨d₀, hd₀, hde₀, hr⟩ := hrisk
  refine isMRE_pitman_of_ae h hf ?_
  have hjoint : Measurable fun p : Y × ℝ ↦ f (ofAdd p.2 • e.sec p.1) :=
    hf.comp (e.measurable_smul_sec (measurable_ofAdd.comp measurable_snd) measurable_fst)
  -- the conditional risk of `d₀` is finite almost everywhere
  rw [risk_eq_lintegral_condRisk h hf isInvariantLoss_squaredErrorLoss_comp_toAdd
    (measurable_squaredErrorLoss _) hd₀ hde₀] at hr
  simp only [condRisk_squaredErrorLoss, lintegral_translationHaar, toAdd_ofAdd] at hr
  have hd₀' : Measurable fun p : Y × ℝ ↦ d₀ (e.sec p.1) :=
    hd₀.comp (e.measurable_sec.comp measurable_fst)
  have hr' := ae_lt_top' (Measurable.lintegral_prod_right' (f := fun p : Y × ℝ ↦
    ENNReal.ofReal ((d₀ (e.sec p.1) + p.2) ^ 2) * f (ofAdd p.2 • e.sec p.1))
    (((hd₀'.add measurable_snd).pow_const 2).ennreal_ofReal.mul hjoint)).aemeasurable hr
  -- the conditional weights have finite mass almost everywhere
  rw [h.lintegral_eq f hf] at hfin
  simp only [mul_one, lintegral_translationHaar] at hfin
  have hm := ae_lt_top' (Measurable.lintegral_prod_right' hjoint).aemeasurable hfin
  filter_upwards [hr', hm] with y hy hmy
  exact ⟨hmy.ne, _, hy.ne⟩

/-- **The Pitman estimator is the posterior mean for the flat prior**: where the conditional weight
along the orbit of `x` and its first moment are integrable, with positive mass,
`pitman x = ∫ θ f((ofAdd θ)⁻¹ • x) dθ / ∫ f((ofAdd θ)⁻¹ • x) dθ`. -/
theorem pitman_eq_posterior_mean (x : Ω)
    (h0 : Integrable fun c : ℝ ↦ (f (ofAdd c • e.sec (e.basePart x))).toReal)
    (h1 : Integrable fun c : ℝ ↦ c * (f (ofAdd c • e.sec (e.basePart x))).toReal)
    (hpos : ∫ c : ℝ, (f (ofAdd c • e.sec (e.basePart x))).toReal ≠ 0) :
    e.pitman f x =
      (∫ θ : ℝ, θ * (f ((ofAdd θ)⁻¹ • x)).toReal) / ∫ θ : ℝ, (f ((ofAdd θ)⁻¹ • x)).toReal := by
  set γ := (e.groupPart x).toAdd with hγ
  have hx (θ : ℝ) : (ofAdd θ)⁻¹ • x = ofAdd (γ - θ) • e.sec (e.basePart x) := by
    conv_lhs => rw [← e.groupPart_smul_sec x]
    rw [smul_smul]
    congr 1
    apply toAdd.injective
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, γ]
    ring
  simp_rw [hx]
  have hD := integral_sub_left_eq_self (fun c ↦ (f (ofAdd c • e.sec (e.basePart x))).toReal)
    volume γ
  have hN := integral_sub_left_eq_self
    (fun c ↦ (γ - c) * (f (ofAdd c • e.sec (e.basePart x))).toReal) volume γ
  simp only [sub_sub_cancel] at hD hN
  rw [hD, hN]
  simp_rw [sub_mul]
  rw [integral_sub (h0.const_mul γ) h1, integral_const_mul, pitman, weightedMean, ← hγ]
  field_simp

end CrossSectionEquiv

end ProbabilityTheory
