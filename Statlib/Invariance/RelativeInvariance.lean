/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.TransformationFamilies
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Relatively invariant measures and Haar measure

A measure `μ` on a `G`-space `X` is *relatively invariant* with *multiplier* `χ : G → ℝ≥0∞`
(Eaton's terminology) if `μ (g • s) = χ g * μ s` for every group element `g` and every set `s`.
Invariant measures are those with multiplier `1`; Lebesgue measure under linear maps has
multiplier `|det|`. Densities with respect to a relatively invariant measure transform by the
multiplier, which gives the standard way of producing group transformation families
(`IsRelInvariant.isEquivariantFamily_withDensity`).

The second part sets up the Haar measure facts used later:
* the normalized Haar measure `haarProb G` of a compact group, which is a bi-invariant probability
  measure, and the fact that compact groups are unimodular;
* the structure `HasOrbitIntegral`, which records that a measure disintegrates along the orbits of
  a group action through a section, and its first consequence, the law of the orbit
  (`HasOrbitIntegral.map_withDensity`). It is the common interface between the orbit
  decompositions (compact groups, free actions) and their uses in minimum risk equivariant
  estimation and in Wijsman's representation of the density of a maximal invariant.

## Main definitions

* `IsRelInvariant μ χ`: `μ (g • s) = χ g * μ s` for all `g` and `s`.
* `haarProb G`: the Haar probability measure of a compact group.
* `translationHaar`: Lebesgue measure on the translation group `Multiplicative ℝ`.
* `HasOrbitIntegral ρ χ μ τ s T`: `∫⁻ f dμ = ∫⁻ y, ∫⁻ g, f (g • s y) * χ g ∂ρ ∂τ`.

## Main statements

* `isRelInvariant_one_iff`: relative invariance with multiplier `1` is invariance.
* `IsRelInvariant.map_smul`, `IsRelInvariant.lintegral_comp_smul`: change of variables.
* `IsRelInvariant.mul_inv_eq_one`, `IsRelInvariant.map_mul`: a multiplier of a non-degenerate
  measure is a homomorphism into the positive reals.
* `IsRelInvariant.isEquivariantFamily_withDensity` (Eaton's density rule).
* `modularCharacterFun_eq_one_of_isMulRightInvariant`: a group with a right invariant Haar measure
  is unimodular; in particular abelian groups (`modularCharacterFun_eq_one_of_commGroup`) and
  compact groups (`isMulRightInvariant_haarProb`, `modularCharacterFun_eq_one_of_compactSpace`).
* `lintegral_translationHaar`, `integral_translationHaar`, `setLIntegral_translationHaar`:
  integrals against `translationHaar` are Lebesgue integrals over `ℝ`; `translationHaar` is a
  left and right invariant Haar measure.
* `HasOrbitIntegral.map_withDensity`: the law of the base point under a density.

## Implementation notes

The multiplier is an unbundled function `G → ℝ≥0∞` rather than a monoid homomorphism: the
homomorphism property is a consequence (`IsRelInvariant.map_mul`), so it need not be assumed.

All groups are multiplicative. Translations of the real line are the group `Multiplicative ℝ`,
acting through `Multiplicative.mulAction` (`ofAdd c • x = c +ᵥ x`); its Haar measure is
`translationHaar`, the image of Lebesgue measure under `Multiplicative.ofAdd`.

Mathlib's modular function `modularCharacterFun` satisfies `map (· * g) μ = Δ g • μ` for a left
Haar measure `μ`, that is `μ (A * g⁻¹) = Δ g * μ A`. This is the *inverse* of the modular
function `Δ_F` of Folland, Eaton and Wijsman, defined by `μ (A * g) = Δ_F g * μ A`.

## References

* M. L. Eaton, *Group Invariance Applications in Statistics*, IMS/ASA (1989), Chapters 1–3.
* R. A. Wijsman, *Invariant Measures on Groups and Their Use in Statistics*, IMS (1990).
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, Section 2.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory.Measure

/-! ### Relatively invariant measures -/

section RelInvariant

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- A measure `μ` on a `G`-space is *relatively invariant* with *multiplier* `χ` if
`μ (g • s) = χ g * μ s` for every `g : G` and every set `s`. -/
def IsRelInvariant (μ : Measure X) (χ : G → ℝ≥0∞) : Prop :=
  ∀ (g : G) (s : Set X), μ (g • s) = χ g * μ s

variable {μ : Measure X} {χ : G → ℝ≥0∞}

/-- Relative invariance with multiplier `1` is invariance. -/
theorem isRelInvariant_one_iff [MeasurableConstSMul G X] :
    IsRelInvariant μ (1 : G → ℝ≥0∞) ↔ SMulInvariantMeasure G X μ := by
  refine Iff.trans ?_ ((smulInvariantMeasure_tfae G μ).out 1 5).symm
  simp [IsRelInvariant]

/-- The image of a relatively invariant measure under `x ↦ g • x` is a multiple of it. -/
theorem IsRelInvariant.map_smul [MeasurableConstSMul G X] (hμ : IsRelInvariant μ χ) (g : G) :
    μ.map (fun x ↦ g • x) = χ g⁻¹ • μ := by
  ext s hs
  rw [map_apply (measurable_const_smul g) hs, Set.preimage_smul, hμ, smul_apply, smul_eq_mul]

/-- Change of variables for a relatively invariant measure:
`∫⁻ f (g • x) ∂μ = χ g⁻¹ * ∫⁻ f ∂μ`. -/
theorem IsRelInvariant.lintegral_comp_smul [MeasurableConstSMul G X] (hμ : IsRelInvariant μ χ)
    (g : G) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (g • x) ∂μ = χ g⁻¹ * ∫⁻ x, f x ∂μ := by
  rw [← lintegral_map hf (measurable_const_smul g), hμ.map_smul, lintegral_smul_measure,
    smul_eq_mul]

/-- Conversely, a measure whose images under `x ↦ g • x` are the multiples `χ g⁻¹ • μ` is
relatively invariant with multiplier `χ`. -/
theorem isRelInvariant_of_map_smul [MeasurableConstSMul G X]
    (h : ∀ g : G, μ.map (fun x ↦ g • x) = χ g⁻¹ • μ) : IsRelInvariant μ χ := fun g s ↦ by
  have h' := congrArg (fun ν : Measure X ↦ ν s) (h g⁻¹)
  simp only [inv_inv, smul_apply, smul_eq_mul] at h'
  rw [← h', (measurableEmbedding_const_smul g⁻¹).map_apply, Set.preimage_smul_inv]

/-- **Densities of transformed measures.** If `μ` is relatively invariant with multiplier `χ`,
then the image of `μ.withDensity f` under `x ↦ g • x` has density `z ↦ χ g⁻¹ * f (g⁻¹ • z)`. -/
theorem IsRelInvariant.map_smul_withDensity [MeasurableConstSMul G X] (hμ : IsRelInvariant μ χ)
    {f : X → ℝ≥0∞} (hf : Measurable f) (g : G) :
    (μ.withDensity f).map (fun x ↦ g • x) = μ.withDensity fun z ↦ χ g⁻¹ * f (g⁻¹ • z) := by
  ext A hA
  have hgA : MeasurableSet ((fun x ↦ g • x) ⁻¹' A) := measurable_const_smul g hA
  have hF : Measurable (A.indicator fun z ↦ f (g⁻¹ • z)) :=
    (hf.comp (measurable_const_smul g⁻¹)).indicator hA
  rw [map_apply (measurable_const_smul g) hA, withDensity_apply _ hgA, withDensity_apply _ hA,
    ← lintegral_indicator hgA, ← lintegral_indicator hA]
  simp_rw [Set.indicator_mul_right]
  rw [lintegral_const_mul _ hF, ← hμ.lintegral_comp_smul g hF]
  exact lintegral_congr fun x ↦ by by_cases hx : g • x ∈ A <;> simp [hx]

/-- For a non-degenerate relatively invariant measure, `χ g * χ g⁻¹ = 1`. In particular every
`χ g` is positive and finite. -/
theorem IsRelInvariant.mul_inv_eq_one (hμ : IsRelInvariant μ χ) {s : Set X} (hs₀ : μ s ≠ 0)
    (hs : μ s ≠ ∞) (g : G) : χ g * χ g⁻¹ = 1 := by
  have h : χ g * χ g⁻¹ * μ s = 1 * μ s := by
    rw [mul_assoc, ← hμ g⁻¹ s, ← hμ g, smul_inv_smul, one_mul]
  exact (ENNReal.mul_left_inj hs₀ hs).1 h

/-- The multiplier of a non-degenerate relatively invariant measure is multiplicative. -/
theorem IsRelInvariant.map_mul (hμ : IsRelInvariant μ χ) {s : Set X} (hs₀ : μ s ≠ 0)
    (hs : μ s ≠ ∞) (g h : G) : χ (g * h) = χ g * χ h := by
  have h' : χ (g * h) * μ s = χ g * χ h * μ s := by
    rw [← hμ, mul_assoc, ← hμ h s, ← hμ g, smul_smul]
  exact (ENNReal.mul_left_inj hs₀ hs).1 h'

/-- **Eaton's density rule.** Let `μ` be relatively invariant with multiplier `χ`, and let
`p θ` be densities with respect to `μ` that transform by the multiplier:
`p (g • θ) (g • x) * χ g = p θ x`. Then `θ ↦ μ.withDensity (p θ)` is a group transformation
family. -/
theorem IsRelInvariant.isEquivariantFamily_withDensity [MeasurableConstSMul G X] {Θ : Type*}
    [MulAction G Θ] (hμ : IsRelInvariant μ χ) (hχ : ∀ g : G, χ g * χ g⁻¹ = 1)
    {p : Θ → X → ℝ≥0∞} (hp : ∀ θ, Measurable (p θ))
    (hpg : ∀ (g : G) (θ : Θ) (x : X), p (g • θ) (g • x) * χ g = p θ x) :
    IsEquivariantFamily G (fun θ ↦ μ.withDensity (p θ)) := fun g θ ↦ by
  rw [hμ.map_smul_withDensity (hp θ)]
  refine congrArg μ.withDensity (funext fun z ↦ ?_)
  rw [← hpg g θ (g⁻¹ • z), smul_inv_smul, mul_left_comm, mul_comm (χ g⁻¹), hχ, mul_one]

end RelInvariant

/-! ### Unimodular groups -/

section Unimodular

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- If some Haar measure is right invariant, the group is unimodular: the modular function is
identically `1`. -/
theorem modularCharacterFun_eq_one_of_isMulRightInvariant [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ] (g : G) :
    modularCharacterFun g = 1 := by
  rw [modularCharacterFun_eq_haarScalarFactor μ]
  simp only [map_mul_right_eq_self, haarScalarFactor_self]

/-- Abelian groups are unimodular. -/
theorem modularCharacterFun_eq_one_of_commGroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (g : G) : modularCharacterFun g = 1 := by
  borelize G
  exact modularCharacterFun_eq_one_of_isMulRightInvariant haar g

end Unimodular

/-! ### Lebesgue measure on the translation group -/

section TranslationHaar

open Multiplicative

/-- Lebesgue measure on the translation group `Multiplicative ℝ` of the real line: the image of
Lebesgue measure under `Multiplicative.ofAdd`. It is a left and right invariant Haar measure. -/
noncomputable def translationHaar : Measure (Multiplicative ℝ) := volume.map ofAdd

theorem translationHaar_eq_map : translationHaar = volume.map MeasurableEquiv.multiplicative := rfl

/-- Integrals against `translationHaar` are Lebesgue integrals over `ℝ`. -/
theorem lintegral_translationHaar (F : Multiplicative ℝ → ℝ≥0∞) :
    ∫⁻ g, F g ∂translationHaar = ∫⁻ c, F (ofAdd c) :=
  lintegral_map_equiv F MeasurableEquiv.multiplicative

/-- Integrals against `translationHaar` are Lebesgue integrals over `ℝ`. -/
theorem integral_translationHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Multiplicative ℝ → E) : ∫ g, F g ∂translationHaar = ∫ c, F (ofAdd c) :=
  MeasurableEquiv.multiplicative.measurableEmbedding.integral_map F

theorem translationHaar_preimage_toAdd (s : Set ℝ) : translationHaar (toAdd ⁻¹' s) = volume s :=
  MeasurableEquiv.multiplicative.map_apply _

theorem restrict_translationHaar_preimage_toAdd (s : Set ℝ) :
    translationHaar.restrict (toAdd ⁻¹' s) = (volume.restrict s).map ofAdd :=
  (MeasurableEquiv.multiplicative.restrict_map volume (toAdd ⁻¹' s)).trans (by rfl)

/-- Integrals over `toAdd ⁻¹' s` against `translationHaar` are Lebesgue integrals over `s`. -/
theorem setLIntegral_translationHaar (F : Multiplicative ℝ → ℝ≥0∞) (s : Set ℝ) :
    ∫⁻ g in toAdd ⁻¹' s, F g ∂translationHaar = ∫⁻ c in s, F (ofAdd c) := by
  rw [restrict_translationHaar_preimage_toAdd]
  exact lintegral_map_equiv F MeasurableEquiv.multiplicative

/-- The image of `translationHaar` under `toAdd` is Lebesgue measure. -/
theorem map_toAdd_translationHaar : translationHaar.map toAdd = volume := by
  rw [translationHaar, map_map measurable_toAdd measurable_ofAdd]
  exact map_id

instance isHaarMeasure_translationHaar : IsHaarMeasure translationHaar where
  map_mul_left_eq_self g := by
    rw [translationHaar, map_map (measurable_const_mul g) measurable_ofAdd]
    have h : (fun x ↦ g * x) ∘ ofAdd = ofAdd ∘ fun c : ℝ ↦ toAdd g + c := rfl
    rw [h, ← map_map measurable_ofAdd (measurable_const_add _), map_add_left_eq_self]
  lt_top_of_isCompact K hK := by
    rw [← hK.measure_closure, translationHaar,
      map_apply measurable_ofAdd isClosed_closure.measurableSet]
    rw [show ofAdd ⁻¹' closure K = toAdd '' closure K from (toAdd.image_eq_preimage_symm _).symm]
    exact (hK.closure.image continuous_toAdd).measure_lt_top
  open_pos := (continuous_ofAdd.isOpenPosMeasure_map ofAdd.surjective).open_pos

instance sigmaFinite_translationHaar : SigmaFinite translationHaar :=
  MeasurableEquiv.multiplicative.sigmaFinite_map

end TranslationHaar

/-- The image of a probability measure under inversion is a probability measure. -/
instance inv.instIsProbabilityMeasure {G : Type*} [Inv G] [MeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure μ.inv :=
  inferInstanceAs (IsProbabilityMeasure (μ.map Inv.inv))

/-! ### Haar probability measure of a compact group -/

section Compact

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The Haar probability measure of a compact group: the normalized Haar measure. -/
noncomputable def haarProb : Measure G := haarMeasure ⊤

instance isHaarMeasure_haarProb : IsHaarMeasure (haarProb G) := isHaarMeasure_haarMeasure _

instance isProbabilityMeasure_haarProb : IsProbabilityMeasure (haarProb G) :=
  ⟨by simpa [haarProb] using haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩

/-- The Haar probability measure of a compact group is right invariant: compact groups are
unimodular. -/
instance isMulRightInvariant_haarProb : IsMulRightInvariant (haarProb G) :=
  ⟨fun _ ↦ isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- Compact groups are unimodular: the modular function is identically `1`. -/
theorem modularCharacterFun_eq_one_of_compactSpace (g : G) : modularCharacterFun g = 1 :=
  modularCharacterFun_eq_one_of_isMulRightInvariant (haarProb G) g

/-- The Haar probability measure is the unique left invariant probability measure that is
finite on compacts and positive on open sets: any Haar probability measure equals `haarProb`. -/
theorem eq_haarProb (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = haarProb G :=
  isHaarMeasure_eq_of_isProbabilityMeasure _ _

end Compact

/-! ### Integration along orbits -/

section OrbitIntegral

variable {G Ω Y : Type*} [Group G] [MulAction G Ω] [MeasurableSpace G] [MeasurableSpace Ω]
  [MeasurableSpace Y]

/-- The measure `μ` on `Ω` *integrates along the orbits* of `G` through the section `s : Y → Ω`,
with group measure `ρ`, weight `χ` and base measure `τ`, if
`∫⁻ f dμ = ∫⁻ y, ∫⁻ g, f (g • s y) * χ g ∂ρ ∂τ` for every measurable `f ≥ 0`. The map `T` is an
invariant base map with `T ∘ s = id`, a maximal invariant in all examples.

There is no surjectivity requirement: the formula already ignores null sets, so for instance
the scaling action on `ℝⁿ` integrates along orbits through the unit sphere although the origin
is a fixed point. -/
structure HasOrbitIntegral (ρ : Measure G) (χ : G → ℝ≥0∞) (μ : Measure Ω) (τ : Measure Y)
    (s : Y → Ω) (T : Ω → Y) : Prop where
  /-- The section is measurable. -/
  measurable_section : Measurable s
  /-- The base map is measurable. -/
  measurable_base : Measurable T
  /-- The base map is invariant. -/
  base_smul : ∀ (g : G) (x : Ω), T (g • x) = T x
  /-- The section is a right inverse of the base map. -/
  base_section : ∀ y, T (s y) = y
  /-- The orbit integral formula. -/
  lintegral_eq : ∀ f : Ω → ℝ≥0∞, Measurable f →
    ∫⁻ x, f x ∂μ = ∫⁻ y, ∫⁻ g, f (g • s y) * χ g ∂ρ ∂τ

namespace HasOrbitIntegral

variable {ρ : Measure G} {χ : G → ℝ≥0∞} {μ : Measure Ω} {τ : Measure Y} {s : Y → Ω}
  {T : Ω → Y}

/-- **The law of the base point.** If `μ` integrates along orbits, then under the density `p`
the base point `T x` has density `y ↦ ∫⁻ g, p (g • s y) * χ g ∂ρ` with respect to `τ`. -/
theorem map_withDensity (h : HasOrbitIntegral ρ χ μ τ s T) {p : Ω → ℝ≥0∞} (hp : Measurable p) :
    (μ.withDensity p).map T = τ.withDensity fun y ↦ ∫⁻ g, p (g • s y) * χ g ∂ρ := by
  ext A hA
  rw [map_apply h.measurable_base hA, withDensity_apply _ (h.measurable_base hA),
    withDensity_apply _ hA, ← lintegral_indicator (h.measurable_base hA), ← lintegral_indicator hA]
  have hf : Measurable ((T ⁻¹' A).indicator p) := hp.indicator (h.measurable_base hA)
  rw [h.lintegral_eq _ hf]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ A <;> simp [h.base_smul, h.base_section, hy]

/-- **A measure that integrates along orbits is relatively invariant.** If the group measure `ρ`
is left invariant and the weight `χ` is multiplicative (and finite), then `μ` is relatively
invariant with multiplier `χ`. -/
theorem isRelInvariant [MeasurableMul G] [IsMulLeftInvariant ρ] [MeasurableConstSMul G Ω]
    (h : HasOrbitIntegral ρ χ μ τ s T) (hχ : ∀ g k, χ (g * k) = χ g * χ k)
    (hχtop : ∀ g, χ g ≠ ∞) : IsRelInvariant μ χ := by
  refine isRelInvariant_of_map_smul fun g ↦ ?_
  ext A hA
  have hgA : MeasurableSet ((fun x ↦ g • x) ⁻¹' A) := measurable_const_smul g hA
  rw [map_apply (measurable_const_smul g) hA, smul_apply, smul_eq_mul,
    ← lintegral_indicator_one hgA, ← lintegral_indicator_one hA,
    h.lintegral_eq _ (measurable_one.indicator hgA), h.lintegral_eq _ (measurable_one.indicator hA),
    ← lintegral_const_mul' _ _ (hχtop _)]
  refine lintegral_congr fun y ↦ ?_
  have hχh : ∀ k : G, χ k = χ g⁻¹ * χ (g * k) := fun k ↦ by rw [← hχ, inv_mul_cancel_left]
  calc ∫⁻ k, ((fun x ↦ g • x) ⁻¹' A).indicator 1 (k • s y) * χ k ∂ρ
      = ∫⁻ k, χ g⁻¹ * (A.indicator 1 ((g * k) • s y) * χ (g * k)) ∂ρ := by
        refine lintegral_congr fun k ↦ ?_
        rw [hχh k, mul_smul]
        by_cases hk : g • k • s y ∈ A <;> simp [hk]
    _ = χ g⁻¹ * ∫⁻ k, A.indicator 1 (k • s y) * χ k ∂ρ := by
        rw [lintegral_const_mul' _ _ (hχtop _),
          lintegral_mul_left_eq_self (fun k ↦ A.indicator 1 (k • s y) * χ k) g]

end HasOrbitIntegral

end OrbitIntegral

end MeasureTheory.Measure
