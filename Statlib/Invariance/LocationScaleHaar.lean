/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.LocationScale
public import Statlib.Invariance.RelativeInvariance
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Haar measures of the location–scale group

We put a topology on the location–scale group `LocScale` (the maps `x ↦ a + b x`, `b > 0`) and
identify its left and right Haar measures and its modular function:

* the **right Haar measure** is `da db / b`,
* the **left Haar measure** is `da db / b²`,
* the **modular function** is `Δ (a, b) = b`.

In particular the location–scale group is not unimodular: the two Haar measures differ, and in
minimum risk equivariant estimation (Lehmann–Casella, Section 3.3) the right Haar measure
`dμ dσ / σ` is the prior whose generalized Bayes rule is the MRE estimator.

## Method

Everything is done in *logarithmic coordinates* `g ↦ (g.loc, log g.scale)`, a bijection of
`LocScale` with `ℝ × ℝ` which we declare to be a homeomorphism. In these coordinates

* left multiplication by `g` is `(a, u) ↦ (g.loc + g.scale * a, log g.scale + u)`,
* right multiplication by `g` is the shear `(a, u) ↦ (a + exp u * g.loc, u + log g.scale)`.

The shear preserves Lebesgue measure on `ℝ × ℝ` (translate the inner variable, then the outer
one), so the image of Lebesgue measure is a right Haar measure; this is `da db / b`. The left Haar
measure is its image under inversion, and a one-dimensional change of variables identifies it with
`exp (-u) da du`, that is `da db / b²`. Right translating it by `g` multiplies it by `g.scale`.

## Main definitions

* `LocScale.logCoords`: the coordinates `g ↦ (g.loc, log g.scale)`.
* `LocScale.rightHaar`, `LocScale.leftHaar`: the right and left Haar measures.

## Main statements

* `LocScale.instIsTopologicalGroup`, together with Hausdorff, locally compact, second countable and
  Borel instances.
* `LocScale.lintegral_rightHaar_eq`: `∫⁻ g, F g.loc g.scale ∂rightHaar = ∫∫ F a b da db / b`.
* `LocScale.lintegral_leftHaar_eq`: `∫⁻ g, F g.loc g.scale ∂leftHaar = ∫∫ F a b da db / b²`.
* `LocScale.map_mul_right_leftHaar`: right translation by `g` multiplies the left Haar measure by
  `g.scale`.
* `LocScale.modularCharacterFun_eq`: Mathlib's modular function is `Δ g = g.scale`.
* `LocScale.not_isMulRightInvariant_leftHaar`, `LocScale.leftHaar_ne_rightHaar`: the group is not
  unimodular.

## References

* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer (1998),
  Section 3.3 and Example 4.4.9.
* M. L. Eaton, *Group Invariance Applications in Statistics*, IMS (1989), Example 1.6.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

namespace LocScale

/-! ### Logarithmic coordinates and the topology -/

/-- *Logarithmic coordinates* on the location–scale group: `g ↦ (g.loc, log g.scale)`. -/
def logCoords : LocScale ≃ ℝ × ℝ where
  toFun g := (g.loc, Real.log g.scale)
  invFun p := ⟨p.1, Real.exp p.2, Real.exp_pos _⟩
  left_inv g := by ext <;> simp [Real.exp_log g.scale_pos]
  right_inv p := by simp

@[simp] theorem logCoords_apply (g : LocScale) : logCoords g = (g.loc, Real.log g.scale) := rfl

@[simp] theorem logCoords_symm_apply_loc (p : ℝ × ℝ) : (logCoords.symm p).loc = p.1 := rfl

@[simp] theorem logCoords_symm_apply_scale (p : ℝ × ℝ) :
    (logCoords.symm p).scale = Real.exp p.2 := rfl

/-- The location–scale group carries the topology making `logCoords` a homeomorphism; this is
also the topology of `ℝ × (0, ∞)`. -/
instance : TopologicalSpace LocScale := TopologicalSpace.induced logCoords inferInstance

/-- `logCoords` as a homeomorphism `LocScale ≃ₜ ℝ × ℝ`. -/
def logCoordsHomeomorph : LocScale ≃ₜ ℝ × ℝ := logCoords.toHomeomorphOfIsInducing ⟨rfl⟩

@[simp] theorem coe_logCoordsHomeomorph : ⇑logCoordsHomeomorph = logCoords := rfl

@[simp] theorem coe_logCoordsHomeomorph_symm : ⇑logCoordsHomeomorph.symm = logCoords.symm := rfl

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → LocScale} :
    Continuous f ↔ Continuous (logCoords ∘ f) :=
  continuous_induced_rng

@[fun_prop]
theorem continuous_loc : Continuous LocScale.loc :=
  continuous_fst.comp logCoordsHomeomorph.continuous

@[fun_prop]
theorem continuous_log_scale : Continuous fun g : LocScale ↦ Real.log g.scale :=
  continuous_snd.comp logCoordsHomeomorph.continuous

@[fun_prop]
theorem continuous_scale : Continuous LocScale.scale := by
  have : LocScale.scale = fun g ↦ Real.exp (Real.log g.scale) := by
    funext g; rw [Real.exp_log g.scale_pos]
  rw [this]
  fun_prop

theorem logCoords_mul (g h : LocScale) :
    logCoords (g * h) = (g.loc + g.scale * h.loc, Real.log g.scale + Real.log h.scale) := by
  simp [Real.log_mul g.scale_pos.ne' h.scale_pos.ne']

theorem logCoords_inv (g : LocScale) :
    logCoords g⁻¹ = (-g.loc * g.scale⁻¹, -Real.log g.scale) := by
  simp [div_eq_mul_inv, Real.log_inv]

instance instIsTopologicalGroup : IsTopologicalGroup LocScale where
  continuous_mul := by
    rw [continuous_iff]
    have : (logCoords ∘ fun p : LocScale × LocScale ↦ p.1 * p.2) = fun p ↦
        (p.1.loc + p.1.scale * p.2.loc, Real.log p.1.scale + Real.log p.2.scale) := by
      funext p; exact logCoords_mul p.1 p.2
    rw [this]
    exact ((continuous_loc.comp continuous_fst).add ((continuous_scale.comp continuous_fst).mul
      (continuous_loc.comp continuous_snd))).prodMk
      ((continuous_log_scale.comp continuous_fst).add (continuous_log_scale.comp continuous_snd))
  continuous_inv := by
    rw [continuous_iff]
    have : (logCoords ∘ fun g : LocScale ↦ g⁻¹) = fun g ↦
        (-g.loc * g.scale⁻¹, -Real.log g.scale) := by
      funext g; exact logCoords_inv g
    rw [this]
    exact (continuous_loc.neg.mul (continuous_scale.inv₀ fun g ↦ g.scale_pos.ne')).prodMk
      continuous_log_scale.neg

instance : T2Space LocScale := logCoordsHomeomorph.isEmbedding.t2Space

instance : LocallyCompactSpace LocScale :=
  logCoordsHomeomorph.isClosedEmbedding.locallyCompactSpace

instance : SecondCountableTopology LocScale :=
  logCoordsHomeomorph.isInducing.secondCountableTopology

/-- The action on the real line is jointly continuous. -/
instance : ContinuousSMul LocScale ℝ where
  continuous_smul := by
    simp only [smul_def]
    fun_prop

/-- The location–scale group carries its Borel σ-algebra. -/
instance : MeasurableSpace LocScale := borel LocScale

instance : BorelSpace LocScale := ⟨rfl⟩

/-- `logCoords` as a measurable equivalence. -/
def logCoordsMeasurableEquiv : LocScale ≃ᵐ ℝ × ℝ := logCoordsHomeomorph.toMeasurableEquiv

@[simp] theorem coe_logCoordsMeasurableEquiv : ⇑logCoordsMeasurableEquiv = logCoords := rfl

@[simp] theorem coe_logCoordsMeasurableEquiv_symm :
    ⇑logCoordsMeasurableEquiv.symm = logCoords.symm := rfl

@[fun_prop]
theorem measurable_logCoords_symm : Measurable logCoords.symm :=
  logCoordsMeasurableEquiv.symm.measurable

@[fun_prop]
theorem measurable_loc : Measurable LocScale.loc := continuous_loc.measurable

@[fun_prop]
theorem measurable_scale : Measurable LocScale.scale := continuous_scale.measurable

/-- Right multiplication in logarithmic coordinates is a shear. -/
theorem logCoords_symm_mul (p : ℝ × ℝ) (g : LocScale) :
    logCoords.symm p * g =
      logCoords.symm (p.1 + Real.exp p.2 * g.loc, p.2 + Real.log g.scale) := by
  ext
  · rfl
  · simp [Real.exp_add, Real.exp_log g.scale_pos]

/-- Inversion in logarithmic coordinates. -/
theorem logCoords_symm_inv (p : ℝ × ℝ) :
    (logCoords.symm p)⁻¹ = logCoords.symm (-Real.exp (-p.2) * p.1, -p.2) := by
  ext
  · simp [Real.exp_neg, div_eq_mul_inv, mul_comm]
  · simp [Real.exp_neg]

/-! ### A one-dimensional change of variables -/

/-- Lebesgue measure on `ℝ` under the dilation `x ↦ k x`. -/
theorem _root_.Real.lintegral_comp_mul_left (f : ℝ → ℝ≥0∞) {k : ℝ} (hk : k ≠ 0) :
    ∫⁻ x, f (k * x) = ENNReal.ofReal |k⁻¹| * ∫⁻ x, f x := by
  have h : (volume : Measure ℝ).map (MeasurableEquiv.mulLeft₀ k hk) =
      ENNReal.ofReal |k⁻¹| • volume := Real.map_volume_mul_left hk
  calc ∫⁻ x, f (k * x) = ∫⁻ x, f x ∂(volume.map (MeasurableEquiv.mulLeft₀ k hk)) :=
        (lintegral_map_equiv f (MeasurableEquiv.mulLeft₀ k hk)).symm
    _ = _ := by rw [h, lintegral_smul_measure, smul_eq_mul]

/-! ### The right Haar measure -/

/-- The **right Haar measure** of the location–scale group: Lebesgue measure in logarithmic
coordinates, that is `da db / b` (`LocScale.lintegral_rightHaar_eq`). -/
def rightHaar : Measure LocScale := (volume : Measure (ℝ × ℝ)).map logCoordsMeasurableEquiv.symm

theorem lintegral_rightHaar (f : LocScale → ℝ≥0∞) :
    ∫⁻ g, f g ∂rightHaar = ∫⁻ p : ℝ × ℝ, f (logCoords.symm p) :=
  lintegral_map_equiv f logCoordsMeasurableEquiv.symm

/-- Lebesgue measure is preserved by the shear `(a, u) ↦ (a + exp u * c, u + v)`. -/
theorem lintegral_shear (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) (c v : ℝ) :
    ∫⁻ p : ℝ × ℝ, F (p.1 + Real.exp p.2 * c, p.2 + v) = ∫⁻ p, F p := by
  rw [volume_eq_prod, lintegral_prod_symm' _ (by fun_prop), lintegral_prod_symm' _ hF]
  calc ∫⁻ y, ∫⁻ x, F (x + Real.exp y * c, y + v)
      = ∫⁻ y, ∫⁻ x, F (x, y + v) :=
        lintegral_congr fun y ↦ lintegral_add_right_eq_self (fun x ↦ F (x, y + v)) _
    _ = ∫⁻ y, ∫⁻ x, F (x, y) := lintegral_add_right_eq_self (fun y ↦ ∫⁻ x, F (x, y)) v

instance : IsMulRightInvariant rightHaar := ⟨fun g ↦ by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf (measurable_mul_const g), lintegral_rightHaar, lintegral_rightHaar]
  simp_rw [logCoords_symm_mul]
  exact lintegral_shear (fun p ↦ f (logCoords.symm p)) (by fun_prop) _ _⟩

theorem rightHaar_eq_map_homeomorph :
    rightHaar = (volume : Measure (ℝ × ℝ)).map logCoordsHomeomorph.symm := rfl

instance : IsFiniteMeasureOnCompacts rightHaar := by
  rw [rightHaar_eq_map_homeomorph]
  exact IsFiniteMeasureOnCompacts.map _ _

instance : IsOpenPosMeasure rightHaar := by
  rw [rightHaar_eq_map_homeomorph]
  exact logCoordsHomeomorph.symm.continuous.isOpenPosMeasure_map
    logCoordsHomeomorph.symm.surjective

/-- **The right Haar measure is `da db / b`.** -/
theorem lintegral_rightHaar_eq (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ g, F g.loc g.scale ∂rightHaar =
      ∫⁻ b in Ioi 0, (∫⁻ a, F a b) * ENNReal.ofReal b⁻¹ := by
  have hm : Measurable fun p : ℝ × ℝ ↦ F p.1 (Real.exp p.2) :=
    hF.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1, Real.exp p.2))
  rw [lintegral_rightHaar]
  simp only [logCoords_symm_apply_loc, logCoords_symm_apply_scale]
  rw [volume_eq_prod, lintegral_prod_symm' _ hm, ← Real.range_exp, ← image_univ,
    lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ]
  refine lintegral_congr fun u ↦ ?_
  have h1 : ENNReal.ofReal (Real.exp u) * ENNReal.ofReal (Real.exp u)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos u).le, mul_inv_cancel₀ (Real.exp_pos u).ne',
      ENNReal.ofReal_one]
  rw [abs_of_pos (Real.exp_pos u), mul_left_comm, h1, mul_one]

/-! ### The left Haar measure -/

/-- The **left Haar measure** of the location–scale group: the image of the right Haar measure
under inversion, that is `da db / b²` (`LocScale.lintegral_leftHaar_eq`). -/
def leftHaar : Measure LocScale := rightHaar.inv

instance : IsHaarMeasure leftHaar where
  toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts rightHaar.inv)
  toIsMulLeftInvariant := inferInstanceAs (IsMulLeftInvariant rightHaar.inv)
  toIsOpenPosMeasure := inferInstanceAs (IsOpenPosMeasure rightHaar.inv)

theorem lintegral_leftHaar_eq_lintegral_rightHaar (f : LocScale → ℝ≥0∞) :
    ∫⁻ g, f g ∂leftHaar = ∫⁻ g, f g⁻¹ ∂rightHaar :=
  lintegral_map_equiv f (MeasurableEquiv.inv LocScale)

/-- In logarithmic coordinates the left Haar measure has density `exp (-u)`. -/
theorem lintegral_leftHaar (f : LocScale → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂leftHaar =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-p.2)) * f (logCoords.symm p) := by
  rw [lintegral_leftHaar_eq_lintegral_rightHaar, lintegral_rightHaar]
  simp_rw [logCoords_symm_inv]
  rw [volume_eq_prod, lintegral_prod_symm' _ (by fun_prop), lintegral_prod_symm' _ (by fun_prop)]
  have hin (y : ℝ) : ∫⁻ x, f (logCoords.symm (-Real.exp (-y) * x, -y)) =
      ENNReal.ofReal (Real.exp y) * ∫⁻ x, f (logCoords.symm (x, -y)) := by
    rw [Real.lintegral_comp_mul_left (fun x ↦ f (logCoords.symm (x, -y)))
      (neg_ne_zero.2 (Real.exp_pos _).ne')]
    simp [Real.exp_neg]
  simp_rw [hin]
  have hout := Real.lintegral_comp_mul_left
    (fun y ↦ ENNReal.ofReal (Real.exp (-y)) * ∫⁻ x, f (logCoords.symm (x, y)))
    (neg_ne_zero.2 one_ne_zero)
  simp only [neg_mul, one_mul, neg_neg, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one,
    one_mul] at hout
  rw [hout]
  refine lintegral_congr fun y ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **The left Haar measure is `da db / b²`.** -/
theorem lintegral_leftHaar_eq (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ g, F g.loc g.scale ∂leftHaar =
      ∫⁻ b in Ioi 0, (∫⁻ a, F a b) * ENNReal.ofReal (b ^ 2)⁻¹ := by
  have hF' : Measurable fun g : LocScale ↦ F g.loc g.scale :=
    hF.comp (continuous_loc.measurable.prodMk continuous_scale.measurable)
  have hm : Measurable fun p : ℝ × ℝ ↦ F p.1 (Real.exp p.2) :=
    hF.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1, Real.exp p.2))
  rw [lintegral_leftHaar _ hF']
  simp only [logCoords_symm_apply_loc, logCoords_symm_apply_scale]
  rw [volume_eq_prod, lintegral_prod_symm' _ (by fun_prop), ← Real.range_exp, ← image_univ,
    lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ]
  refine lintegral_congr fun u ↦ ?_
  have h1 : Real.exp (-u) = Real.exp u * (Real.exp u ^ 2)⁻¹ := by
    rw [Real.exp_neg, sq]
    field_simp
  dsimp only
  rw [abs_of_pos (Real.exp_pos u), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1,
    ENNReal.ofReal_mul (Real.exp_pos u).le]
  ring

/-! ### The modular function -/

/-- **Right translation by `g` multiplies the left Haar measure by `g.scale`.** -/
theorem map_mul_right_leftHaar (g : LocScale) :
    map (· * g) leftHaar = Real.toNNReal g.scale • leftHaar := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf (measurable_mul_const g),
    lintegral_leftHaar (fun a ↦ f (a * g)) (hf.comp (measurable_mul_const g)),
    lintegral_smul_measure, lintegral_leftHaar _ hf]
  simp_rw [logCoords_symm_mul]
  have hexp (y : ℝ) : ENNReal.ofReal (Real.exp (-y)) = ENNReal.ofReal g.scale *
      ENNReal.ofReal (Real.exp (-(y + Real.log g.scale))) := by
    rw [← ENNReal.ofReal_mul g.scale_pos.le, ← Real.exp_log g.scale_pos, ← Real.exp_add,
      Real.log_exp]
    ring_nf
  have key := lintegral_shear (fun p ↦ ENNReal.ofReal (Real.exp (-p.2)) * f (logCoords.symm p))
    (by fun_prop) g.loc (Real.log g.scale)
  simp only at key
  rw [ENNReal.smul_def, smul_eq_mul, ← key,
    show (g.scale.toNNReal : ℝ≥0∞) = ENNReal.ofReal g.scale from rfl,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun p ↦ by rw [← mul_assoc, ← hexp]

/-- **The modular function of the location–scale group is `Δ g = g.scale`.** In Mathlib's
convention `map (· * g) μ = Δ g • μ` for a left Haar measure `μ`. -/
theorem modularCharacterFun_eq (g : LocScale) : (modularCharacterFun g : ℝ) = g.scale := by
  have key : ∀ (ν : Measure LocScale) [IsHaarMeasure ν], ν = Real.toNNReal g.scale • leftHaar →
      (haarScalarFactor ν leftHaar : ℝ) = g.scale := by
    rintro ν _ rfl
    rw [haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one,
      Real.coe_toNNReal _ g.scale_pos.le]
  rw [modularCharacterFun_eq_haarScalarFactor leftHaar]
  exact key _ (map_mul_right_leftHaar g)

/-- **The location–scale group is not unimodular**: its left Haar measure is not right
invariant. -/
theorem not_isMulRightInvariant_leftHaar : ¬ IsMulRightInvariant leftHaar := by
  intro h
  have h1 := modularCharacterFun_eq_one_of_isMulRightInvariant leftHaar (ofScale 2 two_pos)
  have h2 := modularCharacterFun_eq (ofScale 2 two_pos)
  rw [h1] at h2
  norm_num [ofScale] at h2

/-- The left and right Haar measures of the location–scale group differ. -/
theorem leftHaar_ne_rightHaar : leftHaar ≠ rightHaar := by
  intro h
  apply not_isMulRightInvariant_leftHaar
  rw [h]
  infer_instance

end LocScale

end ProbabilityTheory
