/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.CrossSection
public import Statlib.Invariance.OrbitDecomposition

/-!
# Bruhat functions and the Weil formula

Let `G` act measurably on `X`, and let `ρ` be a measure on `G`. A **Bruhat function** is a
measurable `b : X → [0, ∞]` whose average over every orbit is one:

  `∫ b (g⁻¹ • x) dρ(g) = 1`   for every `x`.

Bruhat functions replace global cross-sections and compactness in the decomposition of measures
along orbits. For proper actions of locally compact groups they exist in great generality
(Bourbaki, *Intégration*, VII §2); here we take one as a hypothesis, and construct it in the
cases used in statistics: from a measurable cross-section, and for compact groups.

**The Weil formula.** If `μ` is relatively invariant with multiplier `χ`, then for every
measurable `F ≥ 0`,

  `∫ F dμ = ∫ b(y) (∫ F (g • y) χ(g) dρ(g)) dμ(y)`.

So `μ` is a mixture, with weights `b dμ`, of the images of `χ dρ` on the orbits. No compactness of
`G` and no cross-section are needed.

## Main definitions

* `IsBruhatFunction ρ b`: `b` is measurable and `∫ b (g⁻¹ • x) dρ(g) = 1` for every `x`.
* `IsRightRelInvariant ν`: the right translates of `ν` are positive finite multiples of `ν`.
* `orbitLaw ν f x`: the conditional law within the orbit of `x` for the density `f`, the
  normalized image of `f (g • x) dν(g)` under `g ↦ g • x`; `orbitSpaceLaw` is the same law as a
  kernel on the orbit space.

## Main statements

* `IsBruhatFunction.lintegral_eq`: the Weil formula.
* `isBruhatFunction_one_haarProb`: on a compact group, `b = 1` is a Bruhat function for the Haar
  probability measure.
* `CrossSectionEquiv.isBruhatFunction`: from a cross-section `x = g • s(y)` and a left invariant
  `ρ`, the function `x ↦ k (groupPart x)` is a Bruhat function whenever `∫ k (g⁻¹) dρ(g) = 1`.
* `IsBruhatFunction.bind_orbitLawKernel`, `IsBruhatFunction.map_orbitMk_prod_eq_compProd`: for a
  finite measure `f μ` with `μ` relatively invariant, drawing a point from `orbitLaw` gives back
  `f μ`, so the joint law of the orbit and the point factorizes through `orbitSpaceLaw`.
* `IsBruhatFunction.condDistrib_ae_eq_orbitSpaceLaw`: in a standard Borel space, the conditional
  distribution of `X ∼ f μ` given its orbit is `orbitSpaceLaw`.

## References

* N. Bourbaki, *Intégration*, Chapter VII, §2.
* R. A. Wijsman, *Invariant Measures on Groups and Their Use in Statistics*, IMS (1990).
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace ProbabilityTheory

/-- A **Bruhat function** for a measure `ρ` on an additive group acting on `X`: a measurable
function whose average over every orbit is one, `∫ b (-g +ᵥ x) dρ(g) = 1`. -/
structure IsAddBruhatFunction {G X : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableSpace X]
    [AddAction G X] (ρ : Measure G) (b : X → ℝ≥0∞) : Prop where
  measurable : Measurable b
  lintegral_neg_vadd (x : X) : ∫⁻ g, b (-g +ᵥ x) ∂ρ = 1

variable {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]

/-- A **Bruhat function** for a measure `ρ` on a group acting on `X`: a measurable function whose
average over every orbit is one, `∫ b (g⁻¹ • x) dρ(g) = 1`. -/
structure IsBruhatFunction (ρ : Measure G) (b : X → ℝ≥0∞) : Prop where
  measurable : Measurable b
  lintegral_inv_smul (x : X) : ∫⁻ g, b (g⁻¹ • x) ∂ρ = 1

attribute [to_additive IsAddBruhatFunction] IsBruhatFunction

variable [MeasurableInv G] [MeasurableSMul₂ G X]

/-- **The Weil formula.** For a Bruhat function `b` and a relatively invariant measure `μ` with
multiplier `χ`, `∫ F dμ = ∫ b(y) ∫ F (g • y) χ(g) dρ(g) dμ(y)`. -/
@[to_additive]
theorem IsBruhatFunction.lintegral_eq {ρ : Measure G} [SFinite ρ] {b : X → ℝ≥0∞}
    (hb : IsBruhatFunction ρ b) {μ : Measure X} [SFinite μ] {χ : G → ℝ≥0∞}
    (hμ : IsRelInvariant μ χ) (hχ : Measurable χ) {F : X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂μ = ∫⁻ y, b y * ∫⁻ g, F (g • y) * χ g ∂ρ ∂μ := by
  have hb1 : Measurable fun p : X × G ↦ b (p.2⁻¹ • p.1) :=
    hb.measurable.comp (measurable_snd.inv.smul measurable_fst)
  have hF1 : Measurable fun p : X × G ↦ F p.1 * b (p.2⁻¹ • p.1) :=
    (hF.comp measurable_fst).mul hb1
  have hF2 : Measurable fun p : G × X ↦ χ p.1 * (F (p.1 • p.2) * b p.2) :=
    (hχ.comp measurable_fst).mul ((hF.comp measurable_smul).mul (hb.measurable.comp measurable_snd))
  calc ∫⁻ x, F x ∂μ = ∫⁻ x, (∫⁻ g, F x * b (g⁻¹ • x) ∂ρ) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        have hx : Measurable fun g : G ↦ b (g⁻¹ • x) :=
          hb.measurable.comp (measurable_inv.smul_const x)
        rw [lintegral_const_mul _ hx, hb.lintegral_inv_smul, mul_one]
    _ = ∫⁻ g, (∫⁻ x, F x * b (g⁻¹ • x) ∂μ) ∂ρ := lintegral_lintegral_swap hF1.aemeasurable
    _ = ∫⁻ g, (∫⁻ y, χ g * (F (g • y) * b y) ∂μ) ∂ρ := by
        refine lintegral_congr fun g ↦ ?_
        have hH : Measurable fun y ↦ F (g • y) * b y :=
          (hF.comp (measurable_const_smul g)).mul hb.measurable
        have h := hμ.lintegral_comp_smul g⁻¹ hH
        simp only [smul_inv_smul, inv_inv] at h
        rw [h, lintegral_const_mul _ hH]
    _ = ∫⁻ y, (∫⁻ g, χ g * (F (g • y) * b y) ∂ρ) ∂μ := lintegral_lintegral_swap hF2.aemeasurable
    _ = ∫⁻ y, b y * ∫⁻ g, F (g • y) * χ g ∂ρ ∂μ := by
        refine lintegral_congr fun y ↦ ?_
        have hy : Measurable fun g : G ↦ F (g • y) * χ g :=
          (hF.comp (measurable_smul_const y)).mul hχ
        rw [← lintegral_const_mul _ hy]
        refine lintegral_congr fun g ↦ ?_
        ring

/-! ### Existence of Bruhat functions -/

/-- **Compact groups.** The constant function `1` is a Bruhat function for the Haar probability
measure. -/
theorem isBruhatFunction_one_haarProb {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MulAction G X] :
    IsBruhatFunction (haarProb G) (fun _ : X ↦ (1 : ℝ≥0∞)) where
  measurable := measurable_const
  lintegral_inv_smul _ := by simp

omit [MeasurableInv G] [MeasurableSMul₂ G X] in
/-- **Bruhat functions from a cross-section.** If `x = groupPart x • s (basePart x)` and `ρ` is
left invariant, then `x ↦ k (groupPart x)` is a Bruhat function as soon as `∫ k (g⁻¹) dρ(g) = 1`.
For example `k` can be the density of any probability measure with respect to `ρ.inv`. -/
@[to_additive AddCrossSectionEquiv.isAddBruhatFunction]
theorem CrossSectionEquiv.isBruhatFunction {Y : Type*} [MeasurableSpace Y]
    (e : CrossSectionEquiv G Y X) {ρ : Measure G} [IsMulLeftInvariant ρ] [MeasurableMul G]
    {k : G → ℝ≥0∞} (hk : Measurable k) (hk1 : ∫⁻ g, k g⁻¹ ∂ρ = 1) :
    IsBruhatFunction ρ (fun x ↦ k (e.groupPart x)) where
  measurable := hk.comp e.measurable_groupPart
  lintegral_inv_smul x := by
    simp_rw [e.groupPart_smul]
    have h := lintegral_mul_left_eq_self (μ := ρ) (fun g ↦ k g⁻¹) (e.groupPart x)⁻¹
    simp only [mul_inv_rev, inv_inv] at h
    rw [h, hk1]

/-! ### The conditional law within an orbit -/

section OrbitLaw

variable [MeasurableMul G]

/-- A measure `ν` on `G` is *relatively right invariant* if its right translates are positive
finite multiples of it. A right Haar measure, and `ρ.withDensity χ` for a right Haar measure `ρ`
and a multiplicative `χ` with values in `(0, ∞)`, are examples. -/
@[to_additive IsAddRightRelInvariant
/-- A measure on an additive group is *relatively right invariant* if its right translates are
positive finite multiples of it. -/]
def IsRightRelInvariant (ν : Measure G) : Prop :=
  ∀ h : G, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ν.map (· * h) = c • ν

omit [MeasurableInv G] [MeasurableSMul₂ G X] [MeasurableMul G] in
/-- A right invariant measure is relatively right invariant. -/
@[to_additive isAddRightRelInvariant_of_isAddRightInvariant]
theorem isRightRelInvariant_of_isMulRightInvariant (ν : Measure G) [IsMulRightInvariant ν] :
    IsRightRelInvariant ν := fun h ↦
  ⟨1, one_ne_zero, ENNReal.one_ne_top, by rw [map_mul_right_eq_self, one_smul]⟩

/-- The mass `∫ f (g • x) dν(g)` of the density `f` along the orbit of `x`. -/
@[to_additive addOrbitMass
/-- The mass `∫ f (g +ᵥ x) dν(g)` of the density `f` along the orbit of `x`. -/]
def orbitMass (ν : Measure G) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ := ∫⁻ g, f (g • x) ∂ν

/-- The **conditional law within the orbit** of `x` for the density `f`: the image under
`g ↦ g • x` of `f (g • x) dν(g)`, normalized. -/
@[to_additive addOrbitLaw
/-- The conditional law within the orbit of `x` for the density `f`, for an additive action:
the image under `g ↦ g +ᵥ x` of `f (g +ᵥ x) dν(g)`, normalized. -/]
def orbitLaw (ν : Measure G) (f : X → ℝ≥0∞) (x : X) : Measure X :=
  (orbitMass ν f x)⁻¹ • (ν.withDensity fun g ↦ f (g • x)).map (· • x)

omit [MeasurableInv G] [MeasurableMul G] in
@[to_additive lintegral_addOrbitLaw]
theorem lintegral_orbitLaw (ν : Measure G) {f : X → ℝ≥0∞} (hf : Measurable f) (x : X)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂orbitLaw ν f x = (orbitMass ν f x)⁻¹ * ∫⁻ g, f (g • x) * φ (g • x) ∂ν := by
  have hfx : Measurable fun g : G ↦ f (g • x) := hf.comp (measurable_smul_const x)
  have hφx : Measurable fun g : G ↦ φ (g • x) := hφ.comp (measurable_smul_const x)
  rw [orbitLaw, lintegral_smul_measure, smul_eq_mul, lintegral_map hφ (measurable_smul_const x),
    lintegral_withDensity_eq_lintegral_mul _ hfx hφx]
  rfl

omit [MeasurableInv G] [MeasurableSMul₂ G X] in
/-- Right translation of an integral against a relatively right invariant measure. -/
@[to_additive]
theorem IsRightRelInvariant.lintegral_mul_right {ν : Measure G} (hν : IsRightRelInvariant ν)
    (h : G) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      ∀ φ : G → ℝ≥0∞, Measurable φ → ∫⁻ g, φ (g * h) ∂ν = c * ∫⁻ g, φ g ∂ν := by
  obtain ⟨c, hc0, hctop, hc⟩ := hν h
  refine ⟨c, hc0, hctop, fun φ hφ ↦ ?_⟩
  rw [← lintegral_map hφ (measurable_mul_const h), hc, lintegral_smul_measure, smul_eq_mul]

omit [MeasurableInv G] in
/-- **The conditional law is constant on orbits.** -/
@[to_additive addOrbitLaw_vadd]
theorem orbitLaw_smul {ν : Measure G} (hν : IsRightRelInvariant ν) {f : X → ℝ≥0∞}
    (hf : Measurable f) (h : G) (x : X) : orbitLaw ν f (h • x) = orbitLaw ν f x := by
  obtain ⟨c, hc0, hctop, hc⟩ := hν.lintegral_mul_right h
  refine ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [lintegral_orbitLaw ν hf _ hφ, lintegral_orbitLaw ν hf _ hφ]
  have hM : orbitMass ν f (h • x) = c * orbitMass ν f x := by
    simp only [orbitMass, smul_smul]
    exact hc (fun g ↦ f (g • x)) (hf.comp (measurable_smul_const x))
  have hI : ∫⁻ g, f (g • h • x) * φ (g • h • x) ∂ν = c * ∫⁻ g, f (g • x) * φ (g • x) ∂ν := by
    simp only [smul_smul]
    exact hc (fun g ↦ f (g • x) * φ (g • x))
      ((hf.comp (measurable_smul_const x)).mul (hφ.comp (measurable_smul_const x)))
  rw [hM, hI, ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel hc0 hctop, one_mul]

end OrbitLaw

/-! ### The orbit decomposition of a density -/

section Decomposition

variable [MeasurableMul G]

omit [MeasurableInv G] [MeasurableMul G] in
@[to_additive measurable_addOrbitMass]
theorem measurable_orbitMass (ν : Measure G) [SFinite ν] {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (orbitMass ν f) :=
  Measurable.lintegral_prod_right' (f := fun p : X × G ↦ f (p.2 • p.1))
    (hf.comp (measurable_snd.smul measurable_fst))

omit [MeasurableInv G] [MeasurableMul G] in
/-- The total mass of `orbitLaw ν f x` is at most one (it is one when `0 < orbitMass < ∞`). -/
@[to_additive addOrbitLaw_univ_le]
theorem orbitLaw_univ_le (ν : Measure G) {f : X → ℝ≥0∞} (hf : Measurable f) (x : X) :
    orbitLaw ν f x Set.univ ≤ 1 := by
  rw [← lintegral_one, lintegral_orbitLaw ν hf x measurable_const]
  simp only [mul_one]
  change (orbitMass ν f x)⁻¹ * orbitMass ν f x ≤ 1
  rcases eq_or_ne (orbitMass ν f x) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (orbitMass ν f x) ∞ with ht | ht
  · simp [ht]
  rw [ENNReal.inv_mul_cancel h0 ht]

/-- The conditional law within orbits, as a kernel. -/
@[to_additive addOrbitLawKernel
/-- The conditional law within orbits of an additive action, as a kernel. -/]
def orbitLawKernel (ν : Measure G) [SFinite ν] {f : X → ℝ≥0∞} (hf : Measurable f) : Kernel X X where
  toFun := orbitLaw ν f
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hs1 : Measurable (s.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hs
    have : (fun x ↦ orbitLaw ν f x s) = fun x ↦
        (orbitMass ν f x)⁻¹ * ∫⁻ g, f (g • x) * s.indicator 1 (g • x) ∂ν := by
      funext x
      rw [← lintegral_indicator_one hs, lintegral_orbitLaw ν hf x hs1]
    rw [this]
    exact (measurable_orbitMass ν hf).inv.mul (Measurable.lintegral_prod_right'
      (f := fun p : X × G ↦ f (p.2 • p.1) * s.indicator 1 (p.2 • p.1))
      ((hf.mul hs1).comp (measurable_snd.smul measurable_fst)))

omit [MeasurableInv G] [MeasurableMul G] in
@[to_additive addOrbitLawKernel_apply]
theorem orbitLawKernel_apply (ν : Measure G) [SFinite ν] {f : X → ℝ≥0∞} (hf : Measurable f)
    (x : X) : orbitLawKernel ν hf x = orbitLaw ν f x := rfl

@[to_additive isFiniteKernel_addOrbitLawKernel]
instance isFiniteKernel_orbitLawKernel (ν : Measure G) [SFinite ν] {f : X → ℝ≥0∞}
    (hf : Measurable f) : IsFiniteKernel (orbitLawKernel ν hf) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x ↦ orbitLaw_univ_le ν hf x⟩⟩

omit [MeasurableMul G] in
/-- The Weil formula with the weight `χ` absorbed into `ν = ρ.withDensity χ`. -/
@[to_additive]
theorem IsBruhatFunction.lintegral_eq_withDensity {ρ : Measure G} [SFinite ρ] {b : X → ℝ≥0∞}
    (hb : IsBruhatFunction ρ b) {μ : Measure X} [SFinite μ] {χ : G → ℝ≥0∞}
    (hμ : IsRelInvariant μ χ) (hχ : Measurable χ) {F : X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂μ = ∫⁻ y, b y * ∫⁻ g, F (g • y) ∂(ρ.withDensity χ) ∂μ := by
  rw [hb.lintegral_eq hμ hχ hF]
  refine lintegral_congr fun y ↦ ?_
  have hFy : Measurable fun g : G ↦ F (g • y) := hF.comp (measurable_smul_const y)
  rw [lintegral_withDensity_eq_lintegral_mul _ hχ hFy]
  simp only [Pi.mul_apply, mul_comm (χ _)]

/-- **Drawing a point of the orbit from the conditional law gives back the distribution.** Let `b`
be a Bruhat function for `ρ`, let `μ` be relatively invariant with multiplier `χ`, with
`ρ.withDensity χ` relatively right invariant, and let `P = f μ` be finite. Then
`P = ∫ orbitLaw(x) dP(x)`. -/
@[to_additive IsAddBruhatFunction.bind_addOrbitLawKernel]
theorem IsBruhatFunction.bind_orbitLawKernel {ρ : Measure G} [SFinite ρ] {b : X → ℝ≥0∞}
    (hb : IsBruhatFunction ρ b) {μ : Measure X} [SFinite μ] {χ : G → ℝ≥0∞}
    (hμ : IsRelInvariant μ χ) (hχ : Measurable χ) (hν : IsRightRelInvariant (ρ.withDensity χ))
    {f : X → ℝ≥0∞} (hf : Measurable f) (hfin : ∫⁻ x, f x ∂μ ≠ ∞) :
    orbitLawKernel (ρ.withDensity χ) hf ∘ₘ μ.withDensity f = μ.withDensity f := by
  set ν := ρ.withDensity χ
  refine ext_of_lintegral _ fun F hF ↦ ?_
  -- `Ψ x = ∫ F d(orbitLaw x)` is constant on orbits
  set Ψ : X → ℝ≥0∞ := fun x ↦ ∫⁻ z, F z ∂orbitLaw ν f x
  have hΨm : Measurable Ψ := hF.lintegral_kernel (κ := orbitLawKernel ν hf)
  have hΨ (g : G) (y : X) : Ψ (g • y) = Ψ y := by simp only [Ψ, orbitLaw_smul hν hf]
  have hfg (y : X) : Measurable fun g : G ↦ f (g • y) := hf.comp (measurable_smul_const y)
  have hFg (y : X) : Measurable fun g : G ↦ f (g • y) * F (g • y) :=
    (hf.mul hF).comp (measurable_smul_const y)
  -- the orbit masses are finite where `b > 0`
  have hmass : ∀ᵐ y ∂μ, b y = 0 ∨ orbitMass ν f y ≠ ∞ := by
    rw [hb.lintegral_eq_withDensity hμ hχ hf] at hfin
    filter_upwards [ae_lt_top' ((hb.measurable.mul (measurable_orbitMass ν hf)).aemeasurable)
      hfin] with y hy
    refine or_iff_not_imp_left.2 fun hb0 ht ↦ ?_
    simp [ht, ENNReal.mul_top hb0] at hy
  rw [Measure.lintegral_bind (orbitLawKernel ν hf).aemeasurable hF.aemeasurable]
  change ∫⁻ a, Ψ a ∂μ.withDensity f = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hΨm,
    lintegral_withDensity_eq_lintegral_mul _ hf hF,
    hb.lintegral_eq_withDensity hμ hχ (hf.mul hΨm), hb.lintegral_eq_withDensity hμ hχ (hf.mul hF)]
  refine lintegral_congr_ae ?_
  filter_upwards [hmass] with y hy
  simp only [Pi.mul_apply, hΨ]
  rcases hy with hb0 | hM
  · simp [hb0]
  congr 1
  rw [lintegral_mul_const _ (hfg y)]
  change orbitMass ν f y * Ψ y = _
  simp only [Ψ]
  rw [lintegral_orbitLaw ν hf y hF]
  rcases eq_or_ne (orbitMass ν f y) 0 with h0 | h0
  · -- a null orbit mass: the density vanishes along the orbit
    have hz : (fun g ↦ f (g • y)) =ᵐ[ν] 0 := (lintegral_eq_zero_iff (hfg y)).1 h0
    rw [h0, zero_mul, eq_comm, lintegral_eq_zero_iff (hFg y)]
    filter_upwards [hz] with g hg
    simp [show f (g • y) = 0 from hg]
  · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hM, one_mul]

/-- The conditional law within orbits, as a kernel on the orbit space. -/
@[to_additive addOrbitSpaceLaw
/-- The conditional law within orbits of an additive action, as a kernel on the orbit space. -/]
def orbitSpaceLaw (ν : Measure G) [SFinite ν] (hν : IsRightRelInvariant ν) {f : X → ℝ≥0∞}
    (hf : Measurable f) : Kernel (MulAction.orbitRel.Quotient G X) X where
  toFun := Quotient.lift (orbitLawKernel ν hf) fun x y hxy ↦ by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 hxy
    exact orbitLaw_smul hν hf g y
  measurable' := measurable_from_quotient.2 (orbitLawKernel ν hf).measurable

omit [MeasurableInv G] in
@[to_additive addOrbitSpaceLaw_mk]
theorem orbitSpaceLaw_mk (ν : Measure G) [SFinite ν] (hν : IsRightRelInvariant ν)
    {f : X → ℝ≥0∞} (hf : Measurable f) (x : X) :
    orbitSpaceLaw ν hν hf (Quotient.mk'' x : MulAction.orbitRel.Quotient G X) = orbitLaw ν f x :=
  rfl

@[to_additive isFiniteKernel_addOrbitSpaceLaw]
instance isFiniteKernel_orbitSpaceLaw (ν : Measure G) [SFinite ν] (hν : IsRightRelInvariant ν)
    {f : X → ℝ≥0∞} (hf : Measurable f) : IsFiniteKernel (orbitSpaceLaw ν hν hf) :=
  ⟨⟨1, ENNReal.one_lt_top, fun q ↦ Quotient.inductionOn' q fun x ↦ orbitLaw_univ_le ν hf x⟩⟩

/-- **Orbit factorization for non-compact groups.** Under the hypotheses of
`IsBruhatFunction.bind_orbitLawKernel`, the joint law of the orbit `⟦X⟧` and of `X ∼ f μ` is the
law of `⟦X⟧` composed with the conditional law within the orbit. -/
@[to_additive IsAddBruhatFunction.map_orbitMk_prod_eq_compProd]
theorem IsBruhatFunction.map_orbitMk_prod_eq_compProd {ρ : Measure G} [SFinite ρ]
    {b : X → ℝ≥0∞} (hb : IsBruhatFunction ρ b) {μ : Measure X} [SFinite μ] {χ : G → ℝ≥0∞}
    (hμ : IsRelInvariant μ χ) (hχ : Measurable χ) (hν : IsRightRelInvariant (ρ.withDensity χ))
    {f : X → ℝ≥0∞} (hf : Measurable f) (hfin : ∫⁻ x, f x ∂μ ≠ ∞) :
    (μ.withDensity f).map (fun x ↦ ((Quotient.mk'' x : MulAction.orbitRel.Quotient G X), x)) =
      (μ.withDensity f).map Quotient.mk'' ⊗ₘ orbitSpaceLaw (ρ.withDensity χ) hν hf := by
  have hmk : Measurable (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X) :=
    measurable_quotient_mk''
  refine ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_map hF (hmk.prodMk measurable_id :
      Measurable fun x ↦ ((Quotient.mk'' x : MulAction.orbitRel.Quotient G X), x)),
    Measure.lintegral_compProd hF,
    lintegral_map (Measurable.lintegral_kernel_prod_right' hF) hmk]
  have hG : Measurable fun x : X ↦ F (Quotient.mk'' x, x) := hF.comp (hmk.prodMk measurable_id)
  conv_lhs => rw [← hb.bind_orbitLawKernel hμ hχ hν hf hfin]
  rw [Measure.lintegral_bind (orbitLawKernel _ hf).aemeasurable hG.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hGx : Measurable fun z : X ↦ F (Quotient.mk'' x, z) := hF.comp measurable_prodMk_left
  rw [orbitSpaceLaw_mk, orbitLawKernel_apply, lintegral_orbitLaw _ hf x hG,
    lintegral_orbitLaw _ hf x hGx]
  congr 1
  refine lintegral_congr fun g ↦ ?_
  rw [show (Quotient.mk'' (g • x) : MulAction.orbitRel.Quotient G X) = Quotient.mk'' x from
    Quotient.sound' (MulAction.mem_orbit x g)]

/-- **The conditional distribution given the orbit.** In a standard Borel space, the conditional
distribution of `X ∼ f μ` given its orbit is `orbitLaw`: the normalized image of
`f (g • x) dρ(g)` along the orbit (weighted by the multiplier). For a compact group and an
invariant density this is the uniform distribution on the orbit. -/
@[to_additive IsAddBruhatFunction.condDistrib_ae_eq_addOrbitSpaceLaw]
theorem IsBruhatFunction.condDistrib_ae_eq_orbitSpaceLaw [StandardBorelSpace X] [Nonempty X]
    {ρ : Measure G} [SFinite ρ] {b : X → ℝ≥0∞} (hb : IsBruhatFunction ρ b) {μ : Measure X}
    [SFinite μ] {χ : G → ℝ≥0∞} (hμ : IsRelInvariant μ χ) (hχ : Measurable χ)
    (hν : IsRightRelInvariant (ρ.withDensity χ)) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∫⁻ x, f x ∂μ ≠ ∞) :
    have : IsFiniteMeasure (μ.withDensity f) := isFiniteMeasure_withDensity hfin
    condDistrib id (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X) (μ.withDensity f)
      =ᵐ[(μ.withDensity f).map Quotient.mk''] orbitSpaceLaw (ρ.withDensity χ) hν hf :=
  have : IsFiniteMeasure (μ.withDensity f) := isFiniteMeasure_withDensity hfin
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_quotient_mk'' measurable_id
    (hb.map_orbitMk_prod_eq_compProd hμ hχ hν hf hfin)

end Decomposition

end ProbabilityTheory
