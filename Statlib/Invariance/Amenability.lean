/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.ConditionalProbability

/-!
# Asymptotically right invariant sequences of probability measures

The Hunt–Stein theorem replaces the invariant probability measure that exists on a compact group
by a sequence of probability measures `νₖ` on `G` that is only *asymptotically* right invariant:
for every `g ∈ G` and every measurable `B ⊆ G`,

  `νₖ (B g) - νₖ B → 0`.

This is the hypothesis of the Hunt–Stein theorem in Lehmann's *Testing Statistical Hypotheses*
(§8.5). A group admitting such a sequence is amenable; conversely, for the locally compact groups
of statistics a Følner sequence produces one.

## Main definitions

* `IsAsympRightInvariant ν`: `νₖ` are probability measures with `νₖ (B g) - νₖ B → 0` for all `g`
  and measurable `B` (stated with preimages: `νₖ ((· * g) ⁻¹' B) - νₖ B → 0`).

## Main statements

* `tendsto_integral_sub_of_tendsto_measureReal_sub`: if two sequences of probability measures
  satisfy `μₖ B - νₖ B → 0` for every measurable `B` (setwise), then `∫ f dμₖ - ∫ f dνₖ → 0` for
  every measurable `f` with values in `[0, 1]`. The proof is the layer cake formula and dominated
  convergence.
* `IsAsympRightInvariant.tendsto_lintegral_comp_mul_right_sub`: consequently
  `∫ f (g h) dνₖ(g) - ∫ f dνₖ → 0` for `f` with values in `[0, 1]`; this is the form used in the
  Hunt–Stein theorem.
* `isAsympRightInvariant_of_isFoelner`: normalized restrictions of a right invariant measure to a
  (right) Følner sequence are asymptotically right invariant.
* `isAsympRightInvariant_const`: a constant sequence at a right invariant probability measure (for
  example Haar measure on a compact group) is asymptotically right invariant.

The translation group of the real line is `Multiplicative ℝ`; see `Amenability_Examples` for its
Følner intervals.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology Pointwise symmDiff

namespace ProbabilityTheory

section Setwise

variable {α : Type*} [MeasurableSpace α]

/-- If `μₖ B - νₖ B → 0` for every measurable set `B`, then `∫ f dμₖ - ∫ f dνₖ → 0` for every
measurable `f` with values in `[0, 1]`. -/
theorem tendsto_integral_sub_of_tendsto_measureReal_sub {μ ν : ℕ → Measure α}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (h : ∀ B, MeasurableSet B → Tendsto (fun k ↦ (μ k).real B - (ν k).real B) atTop (𝓝 0))
    {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    Tendsto (fun k ↦ ∫ x, f x ∂μ k - ∫ x, f x ∂ν k) atTop (𝓝 0) := by
  have hint (m : Measure α) [IsProbabilityMeasure m] : Integrable f m :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (h0 x)).trans_le (h1 x))
  -- the distribution functions `t ↦ m {t < f}` vanish for `t ≥ 1` and are bounded by `1`
  set D : Measure α → ℝ → ℝ := fun m t ↦ m.real {x | t < f x}
  have hD_meas (m : Measure α) [IsProbabilityMeasure m] : Measurable (D m) :=
    (Antitone.measurable fun s t hst ↦ measureReal_mono (fun x (hx : t < f x) ↦ hst.trans_lt hx)
      (measure_ne_top _ _))
  have hD_zero (m : Measure α) {t : ℝ} (ht : 1 ≤ t) : D m t = 0 := by
    simp [D, fun x ↦ not_lt.2 ((h1 x).trans ht)]
  have hlayer (m : Measure α) [IsProbabilityMeasure m] :
      ∫ x, f x ∂m = ∫ t in Ioc 0 1, D m t := by
    rw [(hint m).integral_eq_integral_meas_lt (Eventually.of_forall h0)]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun t ht ↦ hD_zero m (not_le.1 fun h ↦ ht.2 ⟨ht.1, h⟩).le
  have hDint (m : Measure α) [IsProbabilityMeasure m] : IntegrableOn (D m) (Ioc 0 1) :=
    Measure.integrableOn_of_bounded (M := 1) (by simp) (hD_meas m).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ (Real.norm_of_nonneg measureReal_nonneg).trans_le
        measureReal_le_one)
  have heq (k : ℕ) : ∫ x, f x ∂μ k - ∫ x, f x ∂ν k =
      ∫ t in Ioc 0 1, (D (μ k) t - D (ν k) t) := by
    rw [hlayer, hlayer, integral_sub (hDint _) (hDint _)]
  simp_rw [heq]
  rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ t in Ioc (0 : ℝ) 1, (0 : ℝ)) by simp]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun k ↦ ((hD_meas _).sub (hD_meas _)).aestronglyMeasurable) (integrable_const 1)
    (fun k ↦ Eventually.of_forall fun t ↦ abs_sub_le_of_nonneg_of_le measureReal_nonneg
      measureReal_le_one measureReal_nonneg measureReal_le_one)
    (Eventually.of_forall fun t ↦ h _ (measurableSet_lt measurable_const hf))

end Setwise

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

/-- A sequence `νₖ` of probability measures on a group is *asymptotically right invariant* if
`νₖ (B g) - νₖ B → 0` for every `g` and every measurable `B` (stated with preimages:
`νₖ ((· * g) ⁻¹' B) - νₖ B → 0`). This is the hypothesis of the Hunt–Stein theorem. -/
structure IsAsympRightInvariant (ν : ℕ → Measure G) : Prop where
  isProbabilityMeasure (k : ℕ) : IsProbabilityMeasure (ν k)
  tendsto_measureReal_preimage_mul_right_sub (g : G) {B : Set G} (hB : MeasurableSet B) :
    Tendsto (fun k ↦ (ν k).real ((· * g) ⁻¹' B) - (ν k).real B) atTop (𝓝 0)

/-- For an asymptotically right invariant sequence `νₖ` and a measurable `f` with values in
`[0, 1]`, `∫ f (g h) dνₖ(g) - ∫ f dνₖ → 0` for every `h`. -/
theorem IsAsympRightInvariant.tendsto_lintegral_comp_mul_right_sub {ν : ℕ → Measure G}
    (hν : IsAsympRightInvariant ν) {f : G → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ g, f g ≤ 1)
    (h : G) :
    Tendsto (fun k ↦ (∫⁻ g, f (g * h) ∂ν k).toReal - (∫⁻ g, f g ∂ν k).toReal) atTop (𝓝 0) := by
  have : ∀ k, IsProbabilityMeasure (ν k) := hν.isProbabilityMeasure
  have hlt (g : G) : f g < ∞ := (h1 g).trans_lt ENNReal.one_lt_top
  have key := tendsto_integral_sub_of_tendsto_measureReal_sub (μ := fun k ↦ (ν k).map (· * h))
    (ν := ν) (fun B hB ↦ by
      simp_rw [map_measureReal_apply (measurable_mul_const h) hB]
      exact hν.tendsto_measureReal_preimage_mul_right_sub h hB)
    hf.ennreal_toReal (fun g ↦ ENNReal.toReal_nonneg)
    (fun g ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1 g))
  refine key.congr fun k ↦ ?_
  rw [integral_map (measurable_mul_const h).aemeasurable hf.ennreal_toReal.aestronglyMeasurable,
    integral_toReal (f := fun g ↦ f (g * h)) (hf.comp (measurable_mul_const h)).aemeasurable
      (.of_forall fun _ ↦ hlt _), integral_toReal hf.aemeasurable (.of_forall hlt)]

/-- A right invariant probability measure (for example Haar measure on a compact group) gives a
constant asymptotically right invariant sequence. -/
theorem isAsympRightInvariant_const (μ : Measure G) [IsProbabilityMeasure μ]
    [IsMulRightInvariant μ] : IsAsympRightInvariant fun _ : ℕ ↦ μ where
  isProbabilityMeasure _ := inferInstance
  tendsto_measureReal_preimage_mul_right_sub g B _ := by
    simp only [measureReal_def, measure_preimage_mul_right, sub_self, tendsto_const_nhds]

/-- **Følner sequences give asymptotically right invariant sequences.** If `μ` is right
invariant and `Fₖ` is a Følner sequence for the right action of `G` on itself
(`μ (Fₖ g ∆ Fₖ) / μ Fₖ → 0`), then the normalized restrictions `μ|Fₖ / μ Fₖ` are asymptotically
right invariant. -/
theorem isAsympRightInvariant_of_isFoelner {μ : Measure G} [IsMulRightInvariant μ]
    {F : ℕ → Set G} (hF : IsFoelner Gᵐᵒᵖ μ atTop F)
    (h0 : ∀ k, μ (F k) ≠ 0) (htop : ∀ k, μ (F k) ≠ ∞) :
    IsAsympRightInvariant fun k ↦ μ[|F k] where
  isProbabilityMeasure k := cond_isProbabilityMeasure_of_finite (h0 k) (htop k)
  tendsto_measureReal_preimage_mul_right_sub g B hB := by
    set A : ℕ → Set G := fun k ↦ (· * g⁻¹) ⁻¹' F k
    have hA (k : ℕ) : A k = MulOpposite.op g • F k := by
      ext x
      simp [A, Set.mem_smul_set_iff_inv_smul_mem]
    have hval (k : ℕ) {X : Set G} (hX : MeasurableSet X) :
        μ[|F k].real X = μ.real (X ∩ F k) / μ.real (F k) := by
      rw [measureReal_def, cond_apply' hX, ENNReal.toReal_mul, ENNReal.toReal_inv, inter_comm,
        measureReal_def, measureReal_def, div_eq_inv_mul]
    have hpre (k : ℕ) : μ.real ((· * g) ⁻¹' B ∩ F k) = μ.real (B ∩ A k) := by
      have : (· * g) ⁻¹' B ∩ F k = (· * g) ⁻¹' (B ∩ A k) := by
        ext x; simp [A, mul_inv_cancel_right]
      rw [this, measureReal_def, measure_preimage_mul_right, measureReal_def]
    have hlim : Tendsto (fun k ↦ (μ (A k ∆ F k) / μ (F k)).toReal) atTop (𝓝 0) := by
      simpa only [← hA, ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hF.tendsto_meas_smul_symmDiff (.op g))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hF.eventually_measurableSet] with k hFk
    -- `|μ (B ∩ A k) - μ (B ∩ F k)| ≤ μ ((B ∩ A k) ∆ (B ∩ F k)) ≤ μ (A k ∆ F k)`
    have hAk : μ (A k) ≠ ∞ := (measure_preimage_mul_right μ _ _).trans_ne (htop k)
    have hbound : |μ.real (B ∩ A k) - μ.real (B ∩ F k)| ≤ μ.real (A k ∆ F k) := by
      refine (abs_measureReal_sub_le_measureReal_symmDiff'
        (hB.inter (hFk.preimage (measurable_mul_const _))).nullMeasurableSet
        (hB.inter hFk).nullMeasurableSet (measure_ne_top_of_subset inter_subset_right hAk)
        (measure_ne_top_of_subset inter_subset_right (htop k))).trans ?_
      rw [← inter_symmDiff_distrib_left]
      exact measureReal_mono inter_subset_right (measure_symmDiff_ne_top hAk (htop k))
    rw [hval k (measurable_mul_const g hB), hval k hB, hpre, Real.norm_eq_abs, ← sub_div,
      abs_div, abs_of_nonneg measureReal_nonneg, ENNReal.toReal_div, ← measureReal_def,
      ← measureReal_def]
    exact div_le_div_of_nonneg_right hbound measureReal_nonneg

end Group

end ProbabilityTheory
