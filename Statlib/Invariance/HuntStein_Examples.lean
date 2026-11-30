/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.HuntStein
public import Statlib.Invariance.Amenability_Examples

/-!
# Examples: the Hunt–Stein theorem

**Testing the shape of a location family.** Observe `X = ξ 𝟙 + ε ∈ ℝⁿ` where the location `ξ ∈ ℝ`
is an unknown nuisance parameter and the noise `ε` has one of the shapes `Q i`, `i ∈ ι` (for
example normal against Cauchy noise). The parameter is the pair `(i, ξ)`, and translating the data
by `c 𝟙` translates `ξ` by `c` (`isAddEquivariantFamily_shapeLocFamily`). For a hypothesis
`i ∈ H` against an alternative `i ∈ K` about the shape alone, both are invariant. Since the
uniform distributions on growing intervals are asymptotically invariant
(`AmenabilityExamples.isAddAsympRightInvariant_cond_Icc`), the Hunt–Stein theorem applies: **every
test can be replaced by an almost translation invariant test with no larger size and no smaller
minimum power** (`exists_isAddAlmostInvariant_shapeLocFamily`). Since Lebesgue measure on `ℝ` is
translation invariant, the replacement can even be taken exactly invariant
(`exists_isAddInvariantStatistic_shapeLocFamily`). So a maximin test can be sought among
translation invariant tests, which depend on the data only through the maximal invariant
`(x₂ - x₁, …, xₙ - x₁)`. This is the setting of Lehmann and Romano, §6.3 and §8.5.

**Testing the shape of a location–scale family.** With both the location and the scale unknown,
`X = a 𝟙 + b ε`, the same holds for the location–scale group, which is amenable through the Følner
boxes of `AmenabilityExamples.isFoelner_lsBox`. Its left Haar measure makes the replacement exactly
invariant (`exists_isInvariantStatistic_shapeLocScaleFamily`): a maximin test of the shape depends
on the data only through the maximal invariant `(x - x₁ 𝟙) / |x₂ - x₁|` (on `x₁ ≠ x₂`). This is the
setting of most powerful location–scale invariant tests of the shape of a distribution.

**Compact groups.** For a compact group the inverted Haar probability measure gives a constant
asymptotically right invariant sequence, so the Hunt–Stein theorem holds for every group
transformation family under a compact group (`exists_isAlmostInvariant_of_compact`).
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal

namespace ProbabilityTheory.HuntSteinExamples

/-! ### Testing the shape of a location family -/

section ShapeLocation

variable {n : ℕ} {ι : Type*}

/-- `ℝ` acts on `ℝⁿ` by `c +ᵥ x = x + c 𝟙`, jointly measurably. -/
instance : MeasurableVAdd₂ ℝ (Fin n → ℝ) :=
  ⟨measurable_pi_iff.2 fun i ↦ by
    change Measurable fun q : ℝ × (Fin n → ℝ) ↦ q.1 + q.2 i
    fun_prop⟩

/-- Parameters of a location model with unknown shape: a shape index `i` and a location `ξ`. -/
def ShapeLocation (ι : Type*) := ι × ℝ

/-- Translations act on the location only. -/
instance : AddAction ℝ (ShapeLocation ι) where
  vadd c p := (p.1, c + p.2)
  zero_vadd p := by change (p.1, 0 + p.2) = p; rw [zero_add]; rfl
  add_vadd c d p := by change (p.1, c + d + p.2) = (p.1, c + (d + p.2)); rw [add_assoc]

theorem ShapeLocation.vadd_def (c : ℝ) (p : ShapeLocation ι) :
    c +ᵥ p = ((p.1, c + p.2) : ι × ℝ) := rfl

/-- The location family with shapes `Q i`: `(i, ξ) ↦` the law of `ε + ξ 𝟙` for `ε ∼ Q i`. -/
def shapeLocFamily (Q : ι → Measure (Fin n → ℝ)) (p : ShapeLocation ι) : Measure (Fin n → ℝ) :=
  (Q p.1).map (p.2 +ᵥ ·)

/-- Translating the data translates the location parameter. -/
theorem isAddEquivariantFamily_shapeLocFamily (Q : ι → Measure (Fin n → ℝ)) :
    IsAddEquivariantFamily ℝ (shapeLocFamily Q) := fun c p ↦ by
  simp only [shapeLocFamily, ShapeLocation.vadd_def]
  rw [Measure.map_map (measurable_const_vadd c) (measurable_const_vadd p.2)]
  congr 1
  funext x
  exact add_vadd c p.2 x

instance (Q : ι → Measure (Fin n → ℝ)) [∀ i, IsProbabilityMeasure (Q i)] (p : ShapeLocation ι) :
    IsProbabilityMeasure (shapeLocFamily Q p) :=
  (isProbabilityMeasure_map_iff (measurable_const_vadd _).aemeasurable).2 inferInstance

/-- If every shape has a density, so does every member of the location family. -/
theorem shapeLocFamily_absolutelyContinuous {Q : ι → Measure (Fin n → ℝ)}
    (hQ : ∀ i, Q i ≪ volume) (p : ShapeLocation ι) : shapeLocFamily Q p ≪ volume := by
  have h := (hQ p.1).map (measurable_const_vadd p.2)
  have htr : (volume : Measure (Fin n → ℝ)).map (p.2 +ᵥ ·) = volume :=
    map_add_left_eq_self volume (fun _ ↦ p.2)
  rwa [htr] at h

/-- **Hunt–Stein for testing the shape of a location family.** For a hypothesis `H` and an
alternative `K` about the shape, with the location unknown, every test `φ` can be replaced by an
almost translation invariant test `ψ` with no larger size and no smaller minimum power. -/
theorem exists_isAddAlmostInvariant_shapeLocFamily (Q : ι → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (Q i)] (hQ : ∀ i, Q i ≪ volume) (H K : Set ι)
    {φ : (Fin n → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1) :
    ∃ ψ : (Fin n → ℝ) → ℝ≥0∞, Measurable ψ ∧ (∀ x, ψ x ≤ 1) ∧
      IsAddAlmostInvariant ℝ (shapeLocFamily Q) ψ ∧
      (⨆ p ∈ {p : ShapeLocation ι | p.1 ∈ H}, ∫⁻ x, ψ x ∂shapeLocFamily Q p) ≤
        (⨆ p ∈ {p : ShapeLocation ι | p.1 ∈ H}, ∫⁻ x, φ x ∂shapeLocFamily Q p) ∧
      (⨅ p ∈ {p : ShapeLocation ι | p.1 ∈ K}, ∫⁻ x, φ x ∂shapeLocFamily Q p) ≤
        ⨅ p ∈ {p : ShapeLocation ι | p.1 ∈ K}, ∫⁻ x, ψ x ∂shapeLocFamily Q p :=
  exists_isAddAlmostInvariant_of_vadd_mem (isAddEquivariantFamily_shapeLocFamily Q) volume
    (shapeLocFamily_absolutelyContinuous hQ) AmenabilityExamples.isAddAsympRightInvariant_cond_Icc
    hφ hφ1 (fun _ _ hp ↦ hp) (fun _ _ hp ↦ hp)

/-- **An exactly translation invariant replacement.** Since Lebesgue measure on `ℝ` is translation
invariant, the almost invariant test can be taken exactly invariant: `ψ (x + c 𝟙) = ψ x` for
every `x` and `c`. So `ψ` is a function of the maximal invariant `(x₂ - x₁, …, xₙ - x₁)`. -/
theorem exists_isAddInvariantStatistic_shapeLocFamily (Q : ι → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (Q i)] (hQ : ∀ i, Q i ≪ volume) (H K : Set ι)
    {φ : (Fin n → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1) :
    ∃ ψ : (Fin n → ℝ) → ℝ≥0∞, Measurable ψ ∧ (∀ x, ψ x ≤ 1) ∧
      IsAddInvariantStatistic ℝ ψ ∧
      (⨆ p ∈ {p : ShapeLocation ι | p.1 ∈ H}, ∫⁻ x, ψ x ∂shapeLocFamily Q p) ≤
        (⨆ p ∈ {p : ShapeLocation ι | p.1 ∈ H}, ∫⁻ x, φ x ∂shapeLocFamily Q p) ∧
      (⨅ p ∈ {p : ShapeLocation ι | p.1 ∈ K}, ∫⁻ x, φ x ∂shapeLocFamily Q p) ≤
        ⨅ p ∈ {p : ShapeLocation ι | p.1 ∈ K}, ∫⁻ x, ψ x ∂shapeLocFamily Q p := by
  obtain ⟨ψ, hψm, hψ1, hψinv, hsize, hpow⟩ :=
    exists_isAddAlmostInvariant_shapeLocFamily Q hQ H K hφ hφ1
  obtain ⟨ψ', hψ'm, hψ'inv, hψ'le, hψ'ae⟩ :=
    hψinv.exists_isAddInvariantStatistic_ae_eq_of_isAddLeftInvariant (volume : Measure ℝ) hψm
  have heq (p : ShapeLocation ι) :
      ∫⁻ x, ψ' x ∂shapeLocFamily Q p = ∫⁻ x, ψ x ∂shapeLocFamily Q p :=
    lintegral_congr_ae (hψ'ae p)
  exact ⟨ψ', hψ'm, hψ'le 1 hψ1, hψ'inv, (iSup₂_mono fun p _ ↦ (heq p).le).trans hsize,
    hpow.trans (iInf₂_mono fun p _ ↦ (heq p).ge)⟩

/-- An almost invariant test is unchanged by a common shift of all observations, for almost every
sample under every member of the family. -/
example {Q : ι → Measure (Fin n → ℝ)} {ψ : (Fin n → ℝ) → ℝ≥0∞}
    (hψ : IsAddAlmostInvariant ℝ (shapeLocFamily Q) ψ) (c : ℝ) (p : ShapeLocation ι) :
    ∀ᵐ x ∂shapeLocFamily Q p, ψ (fun j ↦ c + x j) = ψ x :=
  hψ c p

end ShapeLocation

/-! ### Testing the shape of a location–scale family -/

section ShapeLocationScale

variable {n : ℕ} {ι : Type*}

/-- The location–scale group acts on `ℝⁿ` by `x ↦ a 𝟙 + b x`, jointly measurably. -/
instance : MeasurableSMul₂ LocScale (Fin n → ℝ) :=
  ⟨measurable_pi_iff.2 fun i ↦ by
    change Measurable fun q : LocScale × (Fin n → ℝ) ↦ q.1.loc + q.1.scale * q.2 i
    have := LocScale.measurable_loc
    have := LocScale.measurable_scale
    fun_prop⟩

/-- Parameters of a location–scale model with unknown shape: a shape index and a location–scale
transformation. -/
def ShapeLocScale (ι : Type*) := ι × LocScale

/-- The location–scale group acts on the location–scale part only. -/
instance : MulAction LocScale (ShapeLocScale ι) where
  smul g p := (p.1, g * p.2)
  one_smul p := by change (p.1, 1 * p.2) = p; rw [one_mul]; rfl
  mul_smul g h p := by change (p.1, g * h * p.2) = (p.1, g * (h * p.2)); rw [mul_assoc]

theorem ShapeLocScale.smul_def (g : LocScale) (p : ShapeLocScale ι) :
    g • p = ((p.1, g * p.2) : ι × LocScale) := rfl

/-- The location–scale family with shapes `Q i`: `(i, g) ↦` the law of `a 𝟙 + b ε` for `ε ∼ Q i`,
where `g = (a, b)`. -/
def shapeLocScaleFamily (Q : ι → Measure (Fin n → ℝ)) (p : ShapeLocScale ι) :
    Measure (Fin n → ℝ) :=
  (Q p.1).map (p.2 • ·)

/-- Transforming the data transforms the location–scale parameter. -/
theorem isEquivariantFamily_shapeLocScaleFamily (Q : ι → Measure (Fin n → ℝ)) :
    IsEquivariantFamily LocScale (shapeLocScaleFamily Q) := fun g p ↦ by
  simp only [shapeLocScaleFamily, ShapeLocScale.smul_def]
  rw [Measure.map_map (measurable_const_smul g) (measurable_const_smul p.2)]
  congr 1
  funext x
  exact mul_smul g p.2 x

instance (Q : ι → Measure (Fin n → ℝ)) [∀ i, IsProbabilityMeasure (Q i)] (p : ShapeLocScale ι) :
    IsProbabilityMeasure (shapeLocScaleFamily Q p) :=
  (isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).2 inferInstance

/-- An affine map `x ↦ a 𝟙 + b x` with `b > 0` preserves Lebesgue null sets. -/
theorem quasiMeasurePreserving_locScale_smul (g : LocScale) :
    QuasiMeasurePreserving (g • · : (Fin n → ℝ) → Fin n → ℝ) volume volume := by
  have h1 := Measure.quasiMeasurePreserving_smul (volume : Measure (Fin n → ℝ)) g.scale_pos.ne'
  have h2 := (measurePreserving_add_left volume (fun _ : Fin n ↦ g.loc)).quasiMeasurePreserving
  have : (g • · : (Fin n → ℝ) → Fin n → ℝ) = (fun x ↦ (fun _ ↦ g.loc) + x) ∘ (g.scale • ·) := by
    funext x i
    rfl
  rw [this]
  exact h2.comp h1

/-- If every shape has a density, so does every member of the location–scale family. -/
theorem shapeLocScaleFamily_absolutelyContinuous {Q : ι → Measure (Fin n → ℝ)}
    (hQ : ∀ i, Q i ≪ volume) (p : ShapeLocScale ι) : shapeLocScaleFamily Q p ≪ volume :=
  ((hQ p.1).map (measurable_const_smul _)).trans
    (quasiMeasurePreserving_locScale_smul p.2).absolutelyContinuous

/-- **Hunt–Stein for testing the shape of a location–scale family.** With location and scale both
unknown, every test of a hypothesis `H` against an alternative `K` about the shape can be replaced
by an exactly location–scale invariant test with no larger size and no smaller minimum power. -/
theorem exists_isInvariantStatistic_shapeLocScaleFamily (Q : ι → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (Q i)] (hQ : ∀ i, Q i ≪ volume) (H K : Set ι)
    {φ : (Fin n → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1) :
    ∃ ψ : (Fin n → ℝ) → ℝ≥0∞, Measurable ψ ∧ (∀ x, ψ x ≤ 1) ∧
      IsInvariantStatistic LocScale ψ ∧
      (⨆ p ∈ {p : ShapeLocScale ι | p.1 ∈ H}, ∫⁻ x, ψ x ∂shapeLocScaleFamily Q p) ≤
        (⨆ p ∈ {p : ShapeLocScale ι | p.1 ∈ H}, ∫⁻ x, φ x ∂shapeLocScaleFamily Q p) ∧
      (⨅ p ∈ {p : ShapeLocScale ι | p.1 ∈ K}, ∫⁻ x, φ x ∂shapeLocScaleFamily Q p) ≤
        ⨅ p ∈ {p : ShapeLocScale ι | p.1 ∈ K}, ∫⁻ x, ψ x ∂shapeLocScaleFamily Q p := by
  obtain ⟨ψ, hψm, hψ1, hψinv, hsize, hpow⟩ :=
    exists_isAlmostInvariant_of_smul_mem (Θ₀ := {p : ShapeLocScale ι | p.1 ∈ H})
      (Θ₁ := {p : ShapeLocScale ι | p.1 ∈ K}) (isEquivariantFamily_shapeLocScaleFamily Q) volume
      (shapeLocScaleFamily_absolutelyContinuous hQ)
      AmenabilityExamples.isAsympRightInvariant_cond_lsBox hφ hφ1 (fun _ _ hp ↦ hp)
      (fun _ _ hp ↦ hp)
  obtain ⟨ψ', hψ'm, hψ'inv, hψ'le, hψ'ae⟩ :=
    hψinv.exists_isInvariantStatistic_ae_eq_of_isMulLeftInvariant LocScale.leftHaar hψm
  have heq (p : ShapeLocScale ι) :
      ∫⁻ x, ψ' x ∂shapeLocScaleFamily Q p = ∫⁻ x, ψ x ∂shapeLocScaleFamily Q p :=
    lintegral_congr_ae (hψ'ae p)
  exact ⟨ψ', hψ'm, hψ'le 1 hψ1, hψ'inv, (iSup₂_mono fun p _ ↦ (heq p).le).trans hsize,
    hpow.trans (iInf₂_mono fun p _ ↦ (heq p).ge)⟩

end ShapeLocationScale

/-! ### Compact groups -/

section Compact

variable {G Θ Ω : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Ω] [MulAction G Ω] [MulAction G Θ]
  [MeasurableSMul₂ G Ω]

/-- **Hunt–Stein for compact groups.** Under a compact group, every critical function can be
replaced by an almost invariant one whose power at each `θ` lies between the infimum and the
supremum of the power of `φ` over the orbit of `θ`. -/
theorem exists_isAlmostInvariant_of_compact {P : Θ → Measure Ω} (hP : IsEquivariantFamily G P)
    [∀ θ, IsProbabilityMeasure (P θ)] (μ : Measure Ω) [SFinite μ] (hPμ : ∀ θ, P θ ≪ μ)
    {φ : Ω → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1) :
    ∃ ψ : Ω → ℝ≥0∞, Measurable ψ ∧ (∀ x, ψ x ≤ 1) ∧ IsAlmostInvariant G P ψ ∧
      ∀ θ, (⨅ g : G, ∫⁻ x, φ x ∂P (g • θ)) ≤ ∫⁻ x, ψ x ∂P θ ∧
        ∫⁻ x, ψ x ∂P θ ≤ ⨆ g : G, ∫⁻ x, φ x ∂P (g • θ) :=
  exists_isAlmostInvariant_iInf_le_lintegral_le_iSup hP μ hPμ
    (AmenabilityExamples.isAsympRightInvariant_haarProb_inv G) hφ hφ1

end Compact

end ProbabilityTheory.HuntSteinExamples
