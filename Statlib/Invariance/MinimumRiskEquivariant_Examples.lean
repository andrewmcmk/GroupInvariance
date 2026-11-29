/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.MinimumRiskEquivariant
public import Statlib.Invariance.LocationScaleHaar
public import Statlib.Invariance.OrbitDecomposition_Examples
public import Statlib.Invariance.PitmanEstimator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Examples: minimum risk equivariant estimation of location and location–scale parameters

## A location parameter

One observation `X` with density `f (x - θ)`, `θ ∈ ℝ`, and an invariant loss `ℓ θ a = L (a - θ)`.
Here `ℝ` acts on itself freely with the trivial cross-section `{0}`, Lebesgue measure integrates
along the single orbit, and the conditional risk of the action `b` is `∫ L (b + g) f g dg`, the risk
of the estimator `X + b` under `θ = 0`. Hence (Lehmann–Casella, Section 3.1):

**If `a` minimizes `b ↦ ∫ L (b + g) f g dg`, then `X + a` is minimum risk equivariant.**

For squared error the minimizer is `a = -E₀ X`, so the MRE estimator is `X - E₀ X`; the Pitman
estimator for samples of any size is treated in `Statlib.Invariance.PitmanEstimator`.

We also check that the generalized posterior risk for the Lebesgue (right Haar) prior is, up to the
factor `Δ = 1`, the conditional risk recentred at `x`.

## A location parameter with an unknown scale

Observe `m + 2` values `x = μ + σ x⁰` with `x⁰` of density `f`, and estimate `μ` under the loss
`(a - μ)² / σ²`. The location–scale group is not unimodular, and this is where the choice of the
right Haar measure matters.

* The samples with `x₀ ≠ x₁` (almost all of them) have a global cross-section
  `x = (μ, σ) • (0, ±1, z)`: the sign of `x₁ - x₀` and the standardized residuals
  (`lsCrossSection`). In these coordinates Lebesgue measure is `σ^m dμ dσ dz` on each sign class,
  that is, it integrates along orbits with the left Haar measure `dμ dσ / σ²` and weight
  `σ^(m+2)` (`hasOrbitIntegral_ls`).
* The conditional risk of the action `b` is `∫ (σ b + μ)² w(μ, σ)` with `w` the orbit weight, a
  least squares problem (`condRisk_ls`). Its solution gives the **location–scale Pitman
  estimator** `x₀ + |x₁ - x₀| · b*(basePart x)` (`lsPitman`), which is **minimum risk
  equivariant** (`isMRE_lsPitman`).
* It is **generalized Bayes for the right Haar prior `dμ dσ / σ`** (`isGeneralizedBayes_lsPitman`,
  with `leftHaar_inv`), as the general theory predicts. It is not generalized Bayes for the left
  Haar prior `dμ dσ / σ²`.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.MinimumRiskEquivariantExamples

/-- The trivial cross-section of `ℝ` acting on itself by translation: `(g, ()) ↦ g`. -/
def realCrossSection : AddCrossSectionEquiv ℝ Unit ℝ where
  equiv := MeasurableEquiv.prodPUnit
  equiv_add _ _ _ := rfl

@[simp] theorem realCrossSection_sec (y : Unit) : realCrossSection.sec y = 0 := rfl

@[simp] theorem realCrossSection_groupPart (x : ℝ) : realCrossSection.groupPart x = x := rfl

/-- Lebesgue measure integrates along the single orbit of `ℝ` acting on itself. -/
theorem hasAddOrbitIntegral_realCrossSection :
    HasAddOrbitIntegral (volume : Measure ℝ) (fun _ ↦ 1) volume (dirac ())
      realCrossSection.sec realCrossSection.basePart where
  measurable_section := realCrossSection.measurable_sec
  measurable_base := realCrossSection.measurable_basePart
  base_vadd := realCrossSection.basePart_vadd
  base_section := realCrossSection.basePart_sec
  lintegral_eq F _ := by
    rw [lintegral_dirac]
    simp [vadd_eq_add]

/-- A loss of the form `L (a - θ)` is translation invariant. -/
theorem isAddInvariantLoss_sub (L : ℝ → ℝ≥0∞) :
    IsAddInvariantLoss ℝ (fun θ a : ℝ ↦ L (a - θ)) := fun g θ a ↦ by
  simp only [vadd_eq_add, add_sub_add_left_eq_sub]

/-- The conditional risk of the action `b` is `∫ L (b + g) f g dg`. -/
theorem addCondRisk_eq (L : ℝ → ℝ≥0∞) (f : ℝ → ℝ≥0∞) (b : ℝ) :
    addCondRisk realCrossSection volume (fun _ ↦ 1) f (fun θ a : ℝ ↦ L (a - θ)) () b =
      ∫⁻ g, L (b + g) * f g := by
  simp [addCondRisk, vadd_eq_add, sub_neg_eq_add]

/-- **MRE estimation of a location parameter from one observation** (Lehmann–Casella, Section
3.1). If `a` minimizes `b ↦ ∫ L (b + g) f g dg`, then `X + a` is minimum risk equivariant for the
location family with density `f (x - θ)` and loss `L (a - θ)`. -/
theorem isAddMRE_add_const {L : ℝ → ℝ≥0∞} (hL : Measurable L) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {a : ℝ} (ha : ∀ b, ∫⁻ g, L (a + g) * f g ≤ ∫⁻ g, L (b + g) * f g) :
    IsAddMRE ℝ (fun θ a : ℝ ↦ L (a - θ)) (addGroupFamily ((volume : Measure ℝ).withDensity f))
      (fun x ↦ x + a) := by
  refine isAddMRE_of_ae_addCondRisk_le hasAddOrbitIntegral_realCrossSection hf
    (isAddInvariantLoss_sub L) (by simpa using hL) (by fun_prop) (fun g x ↦ ?_)
    (Filter.Eventually.of_forall fun y b ↦ ?_)
  · simp only [vadd_eq_add]; ring
  · obtain rfl : y = () := rfl
    simpa [addCondRisk_eq] using ha b

/-- The generalized posterior risk for the Lebesgue prior is the conditional risk recentred at the
observation (here `Δ = 1` and `χ = 1`). -/
example {L : ℝ → ℝ≥0∞} {f : ℝ → ℝ≥0∞} (x b : ℝ) :
    addGenPosteriorRisk (volume : Measure ℝ) (fun _ ↦ 1) f (fun θ a : ℝ ↦ L (a - θ)) x b =
      addModularCharacterFun x * (1 * addCondRisk realCrossSection volume (fun _ ↦ 1) f
        (fun θ a : ℝ ↦ L (a - θ)) () (-x +ᵥ b)) := by
  simpa using addGenPosteriorRisk_eq (e := realCrossSection) (isAddInvariantLoss_sub L)
    (fun _ _ ↦ (one_mul 1).symm) (fun _ ↦ ENNReal.one_ne_top) x b

end ProbabilityTheory.MinimumRiskEquivariantExamples

namespace ProbabilityTheory.LocationScalePitman

open LocScale OrbitDecompositionExamples Set

variable {m : ℕ}

/-- A sample of size `m + 2`, arranged as the first two observations and the remaining `m`. -/
abbrev Sample (m : ℕ) := ℝ × ℝ × (Fin m → ℝ)

/-- Samples whose first two observations differ: a set of full measure, on which the
location–scale group acts freely. -/
abbrev LSData (m : ℕ) := {x : Sample m | x.1 ≠ x.2.1}

theorem smul_sample (g : LocScale) (x : Sample m) :
    g • x = (g • x.1, g • x.2.1, g • x.2.2) := rfl

theorem smul_mem_lsData (g : LocScale) {x : Sample m} (hx : x ∈ LSData m) : g • x ∈ LSData m := by
  simp only [Set.mem_ofPred_eq, smul_sample, smul_def] at hx ⊢
  intro h
  apply hx
  have h' : g.scale * x.1 = g.scale * x.2.1 := by linarith
  exact mul_left_cancel₀ g.scale_pos.ne' h'

instance : MulAction LocScale (LSData m) where
  smul g x := ⟨g • (x : Sample m), smul_mem_lsData g x.property⟩
  one_smul x := Subtype.ext (one_smul LocScale (x : Sample m))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : Sample m))

@[simp] theorem coe_smul_lsData (g : LocScale) (x : LSData m) :
    ((g • x : LSData m) : Sample m) = g • (x : Sample m) := rfl

instance : MeasurableConstSMul LocScale (LSData m) where
  measurable_const_smul g := by
    refine Measurable.subtype_mk ?_
    change Measurable fun x : LSData m ↦ (g.loc + g.scale * (x : Sample m).1,
      g.loc + g.scale * (x : Sample m).2.1, fun k ↦ g.loc + g.scale * (x : Sample m).2.2 k)
    fun_prop

/-- The point of the cross-section with sign `s` and standardized residuals `z`: `(0, s, z)`. -/
def lsSection (q : ℤˣ × (Fin m → ℝ)) : LSData m :=
  ⟨(0, ((q.1 : ℤ) : ℝ), q.2), by
    rcases Int.units_eq_one_or q.1 with h | h <;> simp [h]⟩

/-- The group coordinate `(x₀, |x₁ - x₀|)` of a sample. -/
def lsGroupPart (x : LSData m) : LocScale :=
  ⟨(x : Sample m).1, |(x : Sample m).2.1 - (x : Sample m).1|,
    abs_pos.2 (sub_ne_zero.2 (Ne.symm x.property))⟩

/-- The sign of `x₁ - x₀`. -/
def lsSign (x : LSData m) : ℤˣ := if (x : Sample m).1 < (x : Sample m).2.1 then 1 else -1

/-- The base coordinate: the sign of `x₁ - x₀` and the standardized residuals
`(x_{k+2} - x₀) / |x₁ - x₀|`. -/
def lsBasePart (x : LSData m) : ℤˣ × (Fin m → ℝ) :=
  (lsSign x, fun k ↦ ((x : Sample m).2.2 k - (x : Sample m).1) /
    |(x : Sample m).2.1 - (x : Sample m).1|)

theorem lsGroupPart_smul_lsSection (x : LSData m) :
    lsGroupPart x • lsSection (lsBasePart x) = x := by
  have hne : (x : Sample m).1 ≠ (x : Sample m).2.1 := x.property
  have hd : |(x : Sample m).2.1 - (x : Sample m).1| ≠ 0 :=
    abs_ne_zero.2 (sub_ne_zero.2 (Ne.symm hne))
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [lsSection, lsGroupPart, smul_def]
  · simp only [coe_smul_lsData, smul_sample, lsSection, lsGroupPart, lsBasePart, lsSign, smul_def]
    split_ifs with h
    · rw [abs_of_pos (sub_pos.2 h)]; simp
    · rw [abs_of_neg (sub_neg.2 (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne)))]; simp
  · funext k
    simp only [coe_smul_lsData, smul_sample, lsSection, lsGroupPart, lsBasePart, Pi.smul_apply,
      smul_def]
    field_simp
    ring

theorem lsGroupPart_smul (g : LocScale) (q : ℤˣ × (Fin m → ℝ)) :
    lsGroupPart (g • lsSection q) = g := by
  rcases Int.units_eq_one_or q.1 with h | h <;>
    ext <;> simp [lsGroupPart, lsSection, smul_def, h, abs_of_pos g.scale_pos]

theorem lsBasePart_smul (g : LocScale) (q : ℤˣ × (Fin m → ℝ)) :
    lsBasePart (g • lsSection q) = q := by
  have hb := g.scale_pos
  rcases Int.units_eq_one_or q.1 with h | h <;> refine Prod.ext ?_ ?_
  · simp [lsBasePart, lsSign, lsSection, smul_def, h, hb]
  · funext k
    simp [lsBasePart, lsSection, smul_def, h, abs_of_pos hb, hb.ne']
  · simp [lsBasePart, lsSign, lsSection, smul_def, h, hb.le]
  · funext k
    simp [lsBasePart, lsSection, smul_def, h, abs_of_pos hb, hb.ne']

theorem measurable_coe_units_int : Measurable fun u : ℤˣ ↦ ((u : ℤ) : ℝ) :=
  Measurable.of_discrete

theorem measurable_smul_lsSection :
    Measurable fun p : LocScale × (ℤˣ × (Fin m → ℝ)) ↦ p.1 • lsSection p.2 := by
  refine Measurable.subtype_mk ?_
  change Measurable fun p : LocScale × (ℤˣ × (Fin m → ℝ)) ↦
    (p.1.loc + p.1.scale * 0, p.1.loc + p.1.scale * ((p.2.1 : ℤ) : ℝ),
      fun k ↦ p.1.loc + p.1.scale * p.2.2 k)
  have h1 : Measurable fun p : LocScale × (ℤˣ × (Fin m → ℝ)) ↦ p.1.loc :=
    measurable_loc.comp measurable_fst
  have h2 : Measurable fun p : LocScale × (ℤˣ × (Fin m → ℝ)) ↦ p.1.scale :=
    measurable_scale.comp measurable_fst
  have h3 : Measurable fun p : LocScale × (ℤˣ × (Fin m → ℝ)) ↦ ((p.2.1 : ℤ) : ℝ) :=
    measurable_coe_units_int.comp (measurable_fst.comp measurable_snd)
  refine (h1.add (h2.mul measurable_const)).prodMk ((h1.add (h2.mul h3)).prodMk ?_)
  exact measurable_pi_iff.2 fun k ↦ h1.add (h2.mul
    ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))

theorem measurable_lsGroupPart : Measurable (lsGroupPart (m := m)) := by
  refine (logCoordsMeasurableEquiv.measurableEmbedding.measurable_comp_iff
    (f := lsGroupPart (m := m))).1 ?_
  change Measurable fun x : LSData m ↦
    ((x : Sample m).1, Real.log |(x : Sample m).2.1 - (x : Sample m).1|)
  fun_prop

theorem measurable_lsBasePart : Measurable (lsBasePart (m := m)) := by
  refine Measurable.prodMk ?_ ?_
  · unfold lsSign
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  · exact measurable_pi_iff.2 fun k ↦ by fun_prop

/-- The cross-section coordinates `(g, (s, z)) ↦ g • (0, s, z)`, a measurable equivalence. -/
def lsEquiv : LocScale × (ℤˣ × (Fin m → ℝ)) ≃ᵐ LSData m where
  toFun p := p.1 • lsSection p.2
  invFun x := (lsGroupPart x, lsBasePart x)
  left_inv p := Prod.ext (lsGroupPart_smul p.1 p.2) (lsBasePart_smul p.1 p.2)
  right_inv x := lsGroupPart_smul_lsSection x
  measurable_toFun := measurable_smul_lsSection
  measurable_invFun := measurable_lsGroupPart.prodMk measurable_lsBasePart

/-- **The location–scale cross-section** of samples with `x₀ ≠ x₁`: the sign of `x₁ - x₀`
together with the standardized residuals. -/
def lsCrossSection : CrossSectionEquiv LocScale (ℤˣ × (Fin m → ℝ)) (LSData m) where
  equiv := lsEquiv
  equiv_mul g h q := mul_smul g h (lsSection q)

theorem lsCrossSection_apply (g : LocScale) (q : ℤˣ × (Fin m → ℝ)) :
    lsCrossSection.equiv (g, q) = g • lsSection q := rfl

theorem lsCrossSection_sec (q : ℤˣ × (Fin m → ℝ)) : lsCrossSection.sec q = lsSection q := by
  rw [CrossSectionEquiv.sec, lsCrossSection_apply, one_smul]

/-! ### Lebesgue measure along location–scale orbits -/

/-- Lebesgue measure on `ℝᵐ` under `z ↦ c + r z`. -/
theorem lintegral_add_smul (G : (Fin m → ℝ) → ℝ≥0∞) (c : Fin m → ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ z, G (c + r • z) = ENNReal.ofReal |(r ^ m)⁻¹| * ∫⁻ w, G w := by
  have h := Measure.map_addHaar_smul (volume : Measure (Fin m → ℝ)) hr
  rw [Module.finrank_fin_fun] at h
  calc ∫⁻ z, G (c + r • z) = ∫⁻ w, G (c + w) ∂(volume.map (MeasurableEquiv.smul₀ r hr)) :=
        (lintegral_map_equiv (fun w ↦ G (c + w)) (MeasurableEquiv.smul₀ r hr)).symm
    _ = ENNReal.ofReal |(r ^ m)⁻¹| * ∫⁻ w, G (c + w) := by
        rw [show ⇑(MeasurableEquiv.smul₀ r hr) = (r • ·) from rfl, h, lintegral_smul_measure,
          smul_eq_mul]
    _ = _ := by rw [lintegral_add_left_eq_self]

/-- The substitution `t = eᵘ`. -/
theorem lintegral_exp_mul_comp_exp (K : ℝ → ℝ≥0∞) :
    ∫⁻ u, ENNReal.ofReal (Real.exp u) * K (Real.exp u) = ∫⁻ t in Ioi 0, K t := by
  rw [← Real.range_exp, ← image_univ, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ]
  simp_rw [abs_of_pos (Real.exp_pos _)]

theorem lintegral_Ioi_zero_comp_add (K : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ t in Ioi 0, K (a + t) = ∫⁻ x in Ioi a, K x := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_left_eq_self ((Ioi a).indicator K) a]
  congr 1
  funext t
  simp only [indicator, mem_Ioi, lt_add_iff_pos_right]

theorem lintegral_Ioi_zero_comp_sub (K : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ t in Ioi 0, K (a - t) = ∫⁻ x in Iio a, K x := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Iio,
    ← lintegral_add_left_eq_self ((Iio a).indicator K) a]
  have h := Real.lintegral_comp_mul_left (fun t ↦ (Iio a).indicator K (a + t))
    (neg_ne_zero.2 one_ne_zero)
  simp only [neg_mul, one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one,
    one_mul] at h
  rw [← h]
  congr 1
  funext t
  simp only [indicator, mem_Ioi, mem_Iio, ← sub_eq_add_neg, sub_lt_self_iff]

theorem lintegral_Ioi_add_lintegral_Iio (K : ℝ → ℝ≥0∞) (a : ℝ) :
    (∫⁻ x in Ioi a, K x) + ∫⁻ x in Iio a, K x = ∫⁻ x, K x := by
  rw [add_comm, ← lintegral_union measurableSet_Ioi (Set.disjoint_left.2 fun x hx hx' ↦
    lt_asymm (mem_Iio.1 hx) (mem_Ioi.1 hx')), Iio_union_Ioi, MeasureTheory.restrict_compl_singleton]

theorem measurableSet_lsData : MeasurableSet (LSData m) :=
  (measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)).compl

theorem sum_units_int (f : ℤˣ → ℝ≥0∞) : ∑ s, f s = f 1 + f (-1) := by
  have : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; rcases Int.units_eq_one_or u with h | h <;> simp [h]
  rw [this, Finset.sum_pair (by decide)]

/-- The orbit integrals for one sign class, in logarithmic coordinates. -/
theorem lintegral_orbit_sign (F' : Sample m → ℝ≥0∞) (hF' : Measurable F') (σ : ℝ) :
    ∫⁻ z : Fin m → ℝ, ∫⁻ g : LocScale, F' (g.loc, g.loc + g.scale * σ,
        fun k ↦ g.loc + g.scale * z k) * ENNReal.ofReal (g.scale ^ (m + 2)) ∂leftHaar =
      ∫⁻ a, ∫⁻ t in Ioi 0, ∫⁻ w, F' (a, a + σ * t, w) := by
  have hmeas (z : Fin m → ℝ) : Measurable fun g : LocScale ↦ F' (g.loc, g.loc + g.scale * σ,
      fun k ↦ g.loc + g.scale * z k) * ENNReal.ofReal (g.scale ^ (m + 2)) := by
    refine (hF'.comp ?_).mul (by fun_prop)
    exact measurable_loc.prodMk ((measurable_loc.add (measurable_scale.mul measurable_const)).prodMk
      (measurable_pi_iff.2 fun k ↦ measurable_loc.add (measurable_scale.mul measurable_const)))
  have hg (z : Fin m → ℝ) : ∫⁻ g : LocScale, F' (g.loc, g.loc + g.scale * σ,
      fun k ↦ g.loc + g.scale * z k) * ENNReal.ofReal (g.scale ^ (m + 2)) ∂leftHaar =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp p.2 ^ (m + 1)) *
        F' (p.1, p.1 + σ * Real.exp p.2, (fun _ ↦ p.1) + Real.exp p.2 • z) := by
    rw [lintegral_leftHaar _ (hmeas z)]
    refine lintegral_congr fun p ↦ ?_
    simp only [logCoords_symm_apply_loc, logCoords_symm_apply_scale]
    have hpi : (fun k ↦ p.1 + Real.exp p.2 * z k) = (fun _ ↦ p.1) + Real.exp p.2 • z := by
      funext k; simp
    rw [hpi, mul_comm (Real.exp p.2) σ]
    have hc : ENNReal.ofReal (Real.exp (-p.2)) * ENNReal.ofReal (Real.exp p.2 ^ (m + 2)) =
        ENNReal.ofReal (Real.exp p.2 ^ (m + 1)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [Real.exp_neg, pow_succ]
      field_simp
    rw [← hc]
    ring
  simp_rw [hg]
  have hm2 : Measurable fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal (Real.exp q.2.2 ^ (m + 1)) *
      F' (q.2.1, q.2.1 + σ * Real.exp q.2.2, (fun _ ↦ q.2.1) + Real.exp q.2.2 • q.1) := by
    refine (by fun_prop : Measurable fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦
      ENNReal.ofReal (Real.exp q.2.2 ^ (m + 1))).mul (hF'.comp ?_)
    fun_prop
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  have hz (p : ℝ × ℝ) : ∫⁻ z : Fin m → ℝ, ENNReal.ofReal (Real.exp p.2 ^ (m + 1)) *
      F' (p.1, p.1 + σ * Real.exp p.2, (fun _ ↦ p.1) + Real.exp p.2 • z) =
      ENNReal.ofReal (Real.exp p.2) * ∫⁻ w, F' (p.1, p.1 + σ * Real.exp p.2, w) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_smul (fun w ↦ F' (p.1, p.1 + σ * Real.exp p.2, w)) _ (Real.exp_pos _).ne',
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [abs_of_pos (by positivity), pow_succ]
    field_simp
  simp_rw [hz]
  have hm3 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp p.2) *
      ∫⁻ w, F' (p.1, p.1 + σ * Real.exp p.2, w) := by
    refine (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp p.2)).mul ?_
    exact Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × (Fin m → ℝ) ↦
      F' (q.1.1, q.1.1 + σ * Real.exp q.1.2, q.2)) (hF'.comp (by fun_prop))
  rw [volume_eq_prod, lintegral_prod _ hm3.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  exact lintegral_exp_mul_comp_exp (fun t ↦ ∫⁻ w, F' (a, a + σ * t, w))

/-- **Lebesgue measure in location–scale coordinates.** For `x = (a, a + b s, a + b z)`,
`dx = b^m da db dz` on each of the two sign classes: in terms of the left Haar measure
`da db / b²`, the weight is `b^(m+2)`. -/
theorem lintegral_lsData (F : LSData m → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂(volume.comap Subtype.val) =
      ∫⁻ q, ∫⁻ g, F (g • lsSection q) * ENNReal.ofReal (g.scale ^ (m + 2)) ∂leftHaar
        ∂(Measure.count.prod volume) := by
  classical
  -- extend `F` by `0` to all samples
  set F' : Sample m → ℝ≥0∞ := Function.extend Subtype.val F 0 with hF'def
  have hemb : MeasurableEmbedding (Subtype.val : LSData m → Sample m) :=
    MeasurableEmbedding.subtypeVal measurableSet_lsData
  have hF' : Measurable F' := hemb.measurable_extend hF measurable_const
  have hFF' (x : LSData m) : F x = F' x := (Subtype.val_injective.extend_apply F 0 x).symm
  have hF'0 (x : Sample m) (hx : x ∉ LSData m) : F' x = 0 := by
    rw [hF'def, Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)]
    rfl
  -- the left-hand side is the Lebesgue integral of `F'`
  have hL : ∫⁻ x, F x ∂(volume.comap Subtype.val) = ∫⁻ x, F' x := by
    simp_rw [hFF']
    rw [lintegral_subtype_comap measurableSet_lsData, ← lintegral_indicator measurableSet_lsData]
    congr 1
    funext x
    by_cases hx : x ∈ LSData m
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hF'0 x hx]
  rw [hL]
  -- the integral over each orbit, in logarithmic coordinates
  set H : ℝ → ℝ → ℝ≥0∞ := fun x₀ x₁ ↦ ∫⁻ w, F' (x₀, x₁, w) with hHdef
  have hH : Measurable (Function.uncurry H) :=
    Measurable.lintegral_prod_right' (f := fun p : (ℝ × ℝ) × (Fin m → ℝ) ↦ F' (p.1.1, p.1.2, p.2))
      (hF'.comp (by fun_prop))
  have hsec (g : LocScale) (q : ℤˣ × (Fin m → ℝ)) : F (g • lsSection q) =
      F' (g.loc, g.loc + g.scale * ((q.1 : ℤ) : ℝ), fun k ↦ g.loc + g.scale * q.2 k) := by
    rw [hFF']
    congr 1
    simp only [coe_smul_lsData, lsSection, smul_sample, smul_def, mul_zero, add_zero]
    rfl
  simp_rw [hsec]
  have hmq : Measurable fun q : ℤˣ × (Fin m → ℝ) ↦ ∫⁻ g : LocScale,
      F' (g.loc, g.loc + g.scale * ((q.1 : ℤ) : ℝ), fun k ↦ g.loc + g.scale * q.2 k) *
        ENNReal.ofReal (g.scale ^ (m + 2)) ∂leftHaar := by
    refine Measurable.lintegral_prod_right' (f := fun r : (ℤˣ × (Fin m → ℝ)) × LocScale ↦
      F' (r.2.loc, r.2.loc + r.2.scale * ((r.1.1 : ℤ) : ℝ), fun k ↦ r.2.loc + r.2.scale * r.1.2 k) *
        ENNReal.ofReal (r.2.scale ^ (m + 2))) ?_
    have h1 : Measurable fun r : (ℤˣ × (Fin m → ℝ)) × LocScale ↦ r.2.loc :=
      measurable_loc.comp measurable_snd
    have h2 : Measurable fun r : (ℤˣ × (Fin m → ℝ)) × LocScale ↦ r.2.scale :=
      measurable_scale.comp measurable_snd
    have h3 : Measurable fun r : (ℤˣ × (Fin m → ℝ)) × LocScale ↦ ((r.1.1 : ℤ) : ℝ) :=
      measurable_coe_units_int.comp (measurable_fst.comp measurable_fst)
    refine (hF'.comp (h1.prodMk ((h1.add (h2.mul h3)).prodMk (measurable_pi_iff.2 fun k ↦
      h1.add (h2.mul ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst))))))).mul ?_
    exact ENNReal.measurable_ofReal.comp (h2.pow_const _)
  rw [lintegral_prod _ hmq.aemeasurable, lintegral_count, tsum_fintype, sum_units_int]
  simp only
  rw [lintegral_orbit_sign F' hF', lintegral_orbit_sign F' hF']
  have h1 (a : ℝ) : ∫⁻ t in Ioi 0, ∫⁻ w, F' (a, a + (((1 : ℤˣ) : ℤ) : ℝ) * t, w) =
      ∫⁻ x in Ioi a, H a x := by
    simpa [hHdef] using lintegral_Ioi_zero_comp_add (H a) a
  have h2 (a : ℝ) : ∫⁻ t in Ioi 0, ∫⁻ w, F' (a, a + (((-1 : ℤˣ) : ℤ) : ℝ) * t, w) =
      ∫⁻ x in Iio a, H a x := by
    simpa [hHdef, sub_eq_add_neg] using lintegral_Ioi_zero_comp_sub (H a) a
  simp_rw [h1, h2]
  have hA : Measurable fun a ↦ ∫⁻ x in Ioi a, H a x := by
    have : (fun a ↦ ∫⁻ x in Ioi a, H a x) = fun a ↦
        ∫⁻ x, ({p : ℝ × ℝ | p.1 < p.2}.indicator (Function.uncurry H)) (a, x) := by
      funext a
      rw [← lintegral_indicator measurableSet_Ioi]
      congr 1
    rw [this]
    exact Measurable.lintegral_prod_right' (hH.indicator (measurableSet_lt measurable_fst
      measurable_snd))
  rw [← lintegral_add_left hA]
  simp_rw [lintegral_Ioi_add_lintegral_Iio]
  rw [volume_eq_prod, lintegral_prod _ hF'.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [volume_eq_prod, lintegral_prod (fun y : ℝ × (Fin m → ℝ) ↦ F' (a, y))
    (hF'.comp measurable_prodMk_left).aemeasurable]

theorem hasOrbitIntegral_ls :
    HasOrbitIntegral leftHaar (fun g : LocScale ↦ ENNReal.ofReal (g.scale ^ (m + 2)))
      (volume.comap Subtype.val : Measure (LSData m)) (Measure.count.prod volume)
      lsCrossSection.sec lsCrossSection.basePart where
  measurable_section := lsCrossSection.measurable_sec
  measurable_base := lsCrossSection.measurable_basePart
  base_smul := lsCrossSection.basePart_smul
  base_section := lsCrossSection.basePart_sec
  lintegral_eq F hF := by
    rw [lintegral_lsData F hF]
    simp_rw [lsCrossSection_sec]

/-! ### The location–scale Pitman estimator -/

/-- The loss `(a - μ)² / σ²` for estimating the location `μ` of `θ = (μ, σ)`. -/
def lsLoss (θ : LocScale) (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((a - θ.loc) ^ 2 / θ.scale ^ 2)

theorem isInvariantLoss_lsLoss : IsInvariantLoss LocScale lsLoss := fun g θ a ↦ by
  have hg := g.scale_pos.ne'
  have hθ := θ.scale_pos.ne'
  simp only [lsLoss, smul_def, smul_eq_mul, mul_loc, mul_scale]
  congr 1
  field_simp
  ring

theorem measurable_lsLoss_one : Measurable (lsLoss 1) := by
  unfold lsLoss; fun_prop

/-- The weight `g ↦ f (g • s y) σ_g^(m+2)` along the orbit of the point `s y` of the
cross-section. -/
def lsWeight (f : LSData m → ℝ≥0∞) (y : ℤˣ × (Fin m → ℝ)) (g : LocScale) : ℝ≥0∞ :=
  f (g • lsSection y) * ENNReal.ofReal (g.scale ^ (m + 2))

theorem measurable_lsWeight_uncurry {f : LSData m → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : (ℤˣ × (Fin m → ℝ)) × LocScale ↦ lsWeight f p.1 p.2 := by
  refine (hf.comp (measurable_smul_lsSection.comp measurable_swap)).mul ?_
  exact ENNReal.measurable_ofReal.comp ((measurable_scale.comp measurable_snd).pow_const _)

/-- The optimal action on the cross-section: `-∫ μ σ w / ∫ σ² w`, for the weight `w` along the
orbit. -/
def lsOffset (f : LSData m → ℝ≥0∞) (y : ℤˣ × (Fin m → ℝ)) : ℝ :=
  -(∫ g, (lsWeight f y g).toReal * (g.loc * g.scale) ∂leftHaar) /
    ∫ g, (lsWeight f y g).toReal * g.scale ^ 2 ∂leftHaar

/-- The **location–scale Pitman estimator** of `μ`: `x ↦ x₀ + |x₁ - x₀| · offset(basePart x)`. -/
def lsPitman (f : LSData m → ℝ≥0∞) (x : LSData m) : ℝ :=
  lsCrossSection.groupPart x • lsOffset f (lsCrossSection.basePart x)

theorem isEquivariantMap_lsPitman (f : LSData m → ℝ≥0∞) :
    IsEquivariantMap LocScale (lsPitman f) :=
  lsCrossSection.isEquivariantMap_groupPart_smul _

theorem measurable_lsOffset {f : LSData m → ℝ≥0∞} (hf : Measurable f) :
    Measurable (lsOffset f) := by
  have hw := (measurable_lsWeight_uncurry hf).ennreal_toReal
  have h1 : Measurable fun y : ℤˣ × (Fin m → ℝ) ↦
      ∫ g, (lsWeight f y g).toReal * (g.loc * g.scale) ∂leftHaar :=
    (hw.mul ((measurable_loc.comp measurable_snd).mul
      (measurable_scale.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have h2 : Measurable fun y : ℤˣ × (Fin m → ℝ) ↦
      ∫ g, (lsWeight f y g).toReal * g.scale ^ 2 ∂leftHaar :=
    (hw.mul ((measurable_scale.comp measurable_snd).pow_const 2)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  exact h1.neg.div h2

theorem measurable_lsPitman {f : LSData m → ℝ≥0∞} (hf : Measurable f) :
    Measurable (lsPitman f) :=
  lsCrossSection.measurable_groupPart.smul ((measurable_lsOffset hf).comp
    lsCrossSection.measurable_basePart)

theorem lsPitman_sec (f : LSData m → ℝ≥0∞) (y : ℤˣ × (Fin m → ℝ)) :
    lsPitman f (lsCrossSection.sec y) = lsOffset f y := by
  rw [lsPitman, lsCrossSection.groupPart_sec, lsCrossSection.basePart_sec, one_smul]

/-- **The conditional risk** of the action `b` at the point `s y` is `∫ (σ b + μ)² w(μ, σ)` against
the left Haar measure. -/
theorem condRisk_ls (f : LSData m → ℝ≥0∞) (hf : Measurable f) (y : ℤˣ × (Fin m → ℝ)) (b : ℝ) :
    condRisk lsCrossSection leftHaar (fun g : LocScale ↦ ENNReal.ofReal (g.scale ^ (m + 2))) f
        lsLoss y b =
      ∫⁻ g, ENNReal.ofReal ((b * g.scale + g.loc) ^ 2) ∂(leftHaar.withDensity (lsWeight f y)) := by
  have hw : Measurable (lsWeight f y) :=
    (measurable_lsWeight_uncurry hf).comp measurable_prodMk_left
  rw [condRisk, lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop)]
  refine lintegral_congr fun g ↦ ?_
  have hg := g.scale_pos.ne'
  simp only [Pi.mul_apply, lsWeight, lsLoss, inv_loc, inv_scale, lsCrossSection_sec]
  have h : (b - -g.loc / g.scale) ^ 2 / g.scale⁻¹ ^ 2 = (b * g.scale + g.loc) ^ 2 := by
    field_simp
    ring
  rw [h]
  ring

/-- At a point of the cross-section whose orbit weight has finite second moments, the Pitman
offset minimizes the conditional risk. -/
theorem condRisk_lsOffset_le {f : LSData m → ℝ≥0∞} (hf : Measurable f) {y : ℤˣ × (Fin m → ℝ)}
    (h1 : Integrable (fun g : LocScale ↦ g.scale ^ 2) (leftHaar.withDensity (lsWeight f y)))
    (h2 : Integrable (fun g : LocScale ↦ g.loc ^ 2) (leftHaar.withDensity (lsWeight f y))) (b : ℝ) :
    condRisk lsCrossSection leftHaar (fun g : LocScale ↦ ENNReal.ofReal (g.scale ^ (m + 2))) f
        lsLoss y (lsOffset f y) ≤
      condRisk lsCrossSection leftHaar (fun g : LocScale ↦ ENNReal.ofReal (g.scale ^ (m + 2))) f
        lsLoss y b := by
  rw [condRisk_ls f hf, condRisk_ls f hf]
  have hW : Measurable (lsWeight f y) :=
    (measurable_lsWeight_uncurry hf).comp measurable_prodMk_left
  -- the weight is finite almost everywhere, since `σ² > 0` is integrable against it
  have hfin : ∀ᵐ g ∂leftHaar, lsWeight f y g < ∞ := by
    have h := h1.2
    rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul _ hW (by fun_prop)] at h
    filter_upwards [ae_lt_top' (by fun_prop) h.ne] with g hg
    have hpos : 0 < ‖g.scale ^ 2‖ₑ := by
      rw [eNorm_pos]; exact pow_ne_zero 2 g.scale_pos.ne'
    simp only [Pi.mul_apply] at hg
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hpos.ne'] at hg
    exact lt_irrefl _ hg
  have hoff : lsOffset f y = -(∫ g, g.scale * g.loc ∂(leftHaar.withDensity (lsWeight f y))) /
      ∫ g, g.scale ^ 2 ∂(leftHaar.withDensity (lsWeight f y)) := by
    rw [lsOffset, integral_withDensity_eq_integral_toReal_smul hW hfin,
      integral_withDensity_eq_integral_toReal_smul hW hfin]
    simp only [smul_eq_mul, mul_comm (LocScale.loc _)]
  rw [hoff]
  exact lintegral_mul_add_sq_le measurable_scale measurable_loc h1 h2 b

/-- **The location–scale Pitman estimator is minimum risk equivariant** for estimating `μ` under
the loss `(a - μ)² / σ²` (Lehmann–Casella, Section 3.3), from `m + 2` observations with density
`f (σ⁻¹ (x - μ)) / σ^(m+2)`, provided that for almost every point of the cross-section the weight
along its orbit has finite second moments in `μ` and `σ`. -/
theorem isMRE_lsPitman {f : LSData m → ℝ≥0∞} (hf : Measurable f)
    (hw : ∀ᵐ y ∂(Measure.count.prod volume),
      Integrable (fun g : LocScale ↦ g.scale ^ 2) (leftHaar.withDensity (lsWeight f y)) ∧
      Integrable (fun g : LocScale ↦ g.loc ^ 2) (leftHaar.withDensity (lsWeight f y))) :
    IsMRE LocScale lsLoss
      (groupFamily ((volume.comap Subtype.val : Measure (LSData m)).withDensity f))
      (lsPitman f) := by
  refine isMRE_of_ae_condRisk_le hasOrbitIntegral_ls hf isInvariantLoss_lsLoss
    measurable_lsLoss_one (measurable_lsPitman hf) (isEquivariantMap_lsPitman f) ?_
  filter_upwards [hw] with y ⟨h1, h2⟩ b
  rw [lsPitman_sec]
  exact condRisk_lsOffset_le hf h1 h2 b

/-- The prior of the generalized Bayes rule is the inverse image of the left Haar measure: the
right Haar measure `dμ dσ / σ`. -/
theorem leftHaar_inv : leftHaar.inv = rightHaar := rightHaar.inv_inv

/-- **The location–scale Pitman estimator is generalized Bayes for the right Haar prior**
`dμ dσ / σ` (not for the left Haar prior `dμ dσ / σ²`): if every orbit weight has finite second
moments, then at every sample `x` the estimate minimizes the posterior risk
`a ↦ ∫ (a - μ)² / σ² · σ^(-(m+2)) f (σ⁻¹ (x - μ)) dμ dσ / σ`. -/
theorem isGeneralizedBayes_lsPitman {f : LSData m → ℝ≥0∞} (hf : Measurable f)
    (hw : ∀ y, Integrable (fun g : LocScale ↦ g.scale ^ 2) (leftHaar.withDensity (lsWeight f y)) ∧
      Integrable (fun g : LocScale ↦ g.loc ^ 2) (leftHaar.withDensity (lsWeight f y))) :
    IsGeneralizedBayes leftHaar (fun g : LocScale ↦ ENNReal.ofReal (g.scale ^ (m + 2))) f lsLoss
      (lsPitman f) :=
  isGeneralizedBayes_groupPart_smul isInvariantLoss_lsLoss
    (fun g k ↦ by rw [mul_scale, mul_pow, ENNReal.ofReal_mul (by positivity [g.scale_pos])])
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun y b ↦ condRisk_lsOffset_le hf (hw y).1 (hw y).2 b)

end ProbabilityTheory.LocationScalePitman
