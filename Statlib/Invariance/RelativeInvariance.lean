/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.TransformationFamilies
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Haar.Unique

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
* `HasOrbitIntegral.map_withDensity`: the law of the base point under a density.

## Implementation notes

The multiplier is an unbundled function `G → ℝ≥0∞` rather than a monoid homomorphism: the
homomorphism property is a consequence (`IsRelInvariant.map_mul`), and an unbundled function
keeps the definitions compatible with `to_additive`.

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
@[to_additive IsAddRelInvariant
/-- A measure `μ` on an additive `G`-space is *relatively invariant* with *multiplier* `χ` if
`μ (g +ᵥ s) = χ g * μ s` for every `g : G` and every set `s`. -/]
def IsRelInvariant (μ : Measure X) (χ : G → ℝ≥0∞) : Prop :=
  ∀ (g : G) (s : Set X), μ (g • s) = χ g * μ s

variable {μ : Measure X} {χ : G → ℝ≥0∞}

/-- Relative invariance with multiplier `1` is invariance. -/
@[to_additive isAddRelInvariant_one_iff
/-- Relative invariance with multiplier `1` is invariance. -/]
theorem isRelInvariant_one_iff [MeasurableConstSMul G X] :
    IsRelInvariant μ (1 : G → ℝ≥0∞) ↔ SMulInvariantMeasure G X μ := by
  refine Iff.trans ?_ ((smulInvariantMeasure_tfae G μ).out 1 5).symm
  simp [IsRelInvariant]

/-- The image of a relatively invariant measure under `x ↦ g • x` is a multiple of it. -/
@[to_additive /-- The image of a relatively invariant measure under `x ↦ g +ᵥ x` is a multiple of
it. -/]
theorem IsRelInvariant.map_smul [MeasurableConstSMul G X] (hμ : IsRelInvariant μ χ) (g : G) :
    μ.map (fun x ↦ g • x) = χ g⁻¹ • μ := by
  ext s hs
  rw [map_apply (measurable_const_smul g) hs, Set.preimage_smul, hμ, smul_apply, smul_eq_mul]

/-- Change of variables for a relatively invariant measure:
`∫⁻ f (g • x) ∂μ = χ g⁻¹ * ∫⁻ f ∂μ`. -/
@[to_additive /-- Change of variables for a relatively invariant measure:
`∫⁻ f (g +ᵥ x) ∂μ = χ (-g) * ∫⁻ f ∂μ`. -/]
theorem IsRelInvariant.lintegral_comp_smul [MeasurableConstSMul G X] (hμ : IsRelInvariant μ χ)
    (g : G) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (g • x) ∂μ = χ g⁻¹ * ∫⁻ x, f x ∂μ := by
  rw [← lintegral_map hf (measurable_const_smul g), hμ.map_smul, lintegral_smul_measure,
    smul_eq_mul]

/-- For a non-degenerate relatively invariant measure, `χ g * χ g⁻¹ = 1`. In particular every
`χ g` is positive and finite. -/
@[to_additive IsAddRelInvariant.mul_neg_eq_one
/-- For a non-degenerate relatively invariant measure, `χ g * χ (-g) = 1`. -/]
theorem IsRelInvariant.mul_inv_eq_one (hμ : IsRelInvariant μ χ) {s : Set X} (hs₀ : μ s ≠ 0)
    (hs : μ s ≠ ∞) (g : G) : χ g * χ g⁻¹ = 1 := by
  have h : χ g * χ g⁻¹ * μ s = 1 * μ s := by
    rw [mul_assoc, ← hμ g⁻¹ s, ← hμ g, smul_inv_smul, one_mul]
  exact (ENNReal.mul_left_inj hs₀ hs).1 h

/-- The multiplier of a non-degenerate relatively invariant measure is multiplicative. -/
@[to_additive /-- The multiplier of a non-degenerate relatively invariant measure satisfies
`χ (g + h) = χ g * χ h`. -/]
theorem IsRelInvariant.map_mul (hμ : IsRelInvariant μ χ) {s : Set X} (hs₀ : μ s ≠ 0)
    (hs : μ s ≠ ∞) (g h : G) : χ (g * h) = χ g * χ h := by
  have h' : χ (g * h) * μ s = χ g * χ h * μ s := by
    rw [← hμ, mul_assoc, ← hμ h s, ← hμ g, smul_smul]
  exact (ENNReal.mul_left_inj hs₀ hs).1 h'

/-- **Eaton's density rule.** Let `μ` be relatively invariant with multiplier `χ`, and let
`p θ` be densities with respect to `μ` that transform by the multiplier:
`p (g • θ) (g • x) * χ g = p θ x`. Then `θ ↦ μ.withDensity (p θ)` is a group transformation
family. -/
@[to_additive IsAddRelInvariant.isAddEquivariantFamily_withDensity
/-- **Eaton's density rule**, additive version. -/]
theorem IsRelInvariant.isEquivariantFamily_withDensity [MeasurableConstSMul G X] {Θ : Type*}
    [MulAction G Θ] (hμ : IsRelInvariant μ χ) (hχ : ∀ g : G, χ g * χ g⁻¹ = 1)
    {p : Θ → X → ℝ≥0∞} (hp : ∀ θ, Measurable (p θ))
    (hpg : ∀ (g : G) (θ : Θ) (x : X), p (g • θ) (g • x) * χ g = p θ x) :
    IsEquivariantFamily G (fun θ ↦ μ.withDensity (p θ)) := fun g θ ↦ by
  ext s hs
  have hsg : MeasurableSet ((fun x ↦ g • x) ⁻¹' s) := measurable_const_smul g hs
  rw [map_apply (measurable_const_smul g) hs, withDensity_apply _ hs, withDensity_apply _ hsg,
    ← lintegral_indicator hs, ← lintegral_indicator hsg]
  have key : ∀ x, ((fun x ↦ g • x) ⁻¹' s).indicator (p θ) x =
      s.indicator (p (g • θ)) (g • x) * χ g := fun x ↦ by
    by_cases hx : g • x ∈ s
    · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ (fun x ↦ g • x) ⁻¹' s from hx),
        hpg g θ x]
    · simp [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show x ∉ (fun x ↦ g • x) ⁻¹' s from hx)]
  simp_rw [key]
  have hm : Measurable fun a ↦ s.indicator (p (g • θ)) (g • a) :=
    ((hp _).indicator hs).comp (measurable_const_smul g)
  rw [lintegral_mul_const _ hm, hμ.lintegral_comp_smul g ((hp _).indicator hs), mul_right_comm,
    mul_comm (χ g⁻¹), hχ, one_mul]

end RelInvariant

/-! ### Unimodular groups -/

section Unimodular

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- If some Haar measure is right invariant, the group is unimodular: the modular function is
identically `1`. -/
@[to_additive addModularCharacterFun_eq_one_of_isAddRightInvariant
/-- If some additive Haar measure is right invariant, the additive modular function is
identically `1`. -/]
theorem modularCharacterFun_eq_one_of_isMulRightInvariant [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ] (g : G) :
    modularCharacterFun g = 1 := by
  rw [modularCharacterFun_eq_haarScalarFactor μ]
  simp only [map_mul_right_eq_self, haarScalarFactor_self]

/-- Abelian groups are unimodular. -/
@[to_additive addModularCharacterFun_eq_one_of_addCommGroup
/-- Abelian additive groups are unimodular. -/]
theorem modularCharacterFun_eq_one_of_commGroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (g : G) : modularCharacterFun g = 1 := by
  borelize G
  exact modularCharacterFun_eq_one_of_isMulRightInvariant haar g

end Unimodular

/-! ### Haar probability measure of a compact group -/

section Compact

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The Haar probability measure of a compact group: the normalized Haar measure. -/
@[to_additive /-- The Haar probability measure of a compact additive group. -/]
noncomputable def haarProb : Measure G := haarMeasure ⊤

@[to_additive]
instance isHaarMeasure_haarProb : IsHaarMeasure (haarProb G) := isHaarMeasure_haarMeasure _

@[to_additive]
instance isProbabilityMeasure_haarProb : IsProbabilityMeasure (haarProb G) :=
  ⟨by simpa [haarProb] using haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩

/-- The Haar probability measure of a compact group is right invariant: compact groups are
unimodular. -/
@[to_additive /-- The Haar probability measure of a compact additive group is right invariant. -/]
instance isMulRightInvariant_haarProb : IsMulRightInvariant (haarProb G) :=
  ⟨fun _ ↦ isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- Compact groups are unimodular: the modular function is identically `1`. -/
@[to_additive addModularCharacterFun_eq_one_of_compactSpace
/-- Compact additive groups are unimodular. -/]
theorem modularCharacterFun_eq_one_of_compactSpace (g : G) : modularCharacterFun g = 1 :=
  modularCharacterFun_eq_one_of_isMulRightInvariant (haarProb G) g

/-- The Haar probability measure is the unique left invariant probability measure that is
finite on compacts and positive on open sets: any Haar probability measure equals `haarProb`. -/
@[to_additive /-- Any additive Haar probability measure equals `addHaarProb`. -/]
theorem eq_haarProb (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = haarProb G :=
  isHaarMeasure_eq_of_isProbabilityMeasure _ _

end Compact

/-! ### Integration along orbits -/

section OrbitIntegral

/-- The measure `μ` on `Ω` *integrates along the orbits* of the additive action of `G` through
the section `s : Y → Ω`, with group measure `ρ`, weight `χ` and base measure `τ`, if
`∫⁻ f dμ = ∫⁻ y, ∫⁻ g, f (g +ᵥ s y) * χ g ∂ρ ∂τ` for every measurable `f ≥ 0`. -/
structure HasAddOrbitIntegral {G Ω Y : Type*} [AddGroup G] [AddAction G Ω] [MeasurableSpace G]
    [MeasurableSpace Ω] [MeasurableSpace Y] (ρ : Measure G) (χ : G → ℝ≥0∞) (μ : Measure Ω)
    (τ : Measure Y) (s : Y → Ω) (T : Ω → Y) : Prop where
  /-- The section is measurable. -/
  measurable_section : Measurable s
  /-- The base map is measurable. -/
  measurable_base : Measurable T
  /-- The base map is invariant. -/
  base_vadd : ∀ (g : G) (x : Ω), T (g +ᵥ x) = T x
  /-- The section is a right inverse of the base map. -/
  base_section : ∀ y, T (s y) = y
  /-- The orbit integral formula. -/
  lintegral_eq : ∀ f : Ω → ℝ≥0∞, Measurable f →
    ∫⁻ x, f x ∂μ = ∫⁻ y, ∫⁻ g, f (g +ᵥ s y) * χ g ∂ρ ∂τ

variable {G Ω Y : Type*} [Group G] [MulAction G Ω] [MeasurableSpace G] [MeasurableSpace Ω]
  [MeasurableSpace Y]

/-- The measure `μ` on `Ω` *integrates along the orbits* of `G` through the section `s : Y → Ω`,
with group measure `ρ`, weight `χ` and base measure `τ`, if
`∫⁻ f dμ = ∫⁻ y, ∫⁻ g, f (g • s y) * χ g ∂ρ ∂τ` for every measurable `f ≥ 0`. The map `T` is an
invariant base map with `T ∘ s = id`, a maximal invariant in all examples.

There is no surjectivity requirement: the formula already ignores null sets, so for instance
the scaling action on `ℝⁿ` integrates along orbits through the unit sphere although the origin
is a fixed point. -/
@[to_additive existing HasAddOrbitIntegral]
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
@[to_additive /-- **The law of the base point**, additive version. -/]
theorem map_withDensity (h : HasOrbitIntegral ρ χ μ τ s T) {p : Ω → ℝ≥0∞} (hp : Measurable p) :
    (μ.withDensity p).map T = τ.withDensity fun y ↦ ∫⁻ g, p (g • s y) * χ g ∂ρ := by
  ext A hA
  rw [map_apply h.measurable_base hA, withDensity_apply _ (h.measurable_base hA),
    withDensity_apply _ hA, ← lintegral_indicator (h.measurable_base hA), ← lintegral_indicator hA]
  have hf : Measurable ((T ⁻¹' A).indicator p) := hp.indicator (h.measurable_base hA)
  rw [h.lintegral_eq _ hf]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ A
  · rw [Set.indicator_of_mem hy]
    refine lintegral_congr fun g ↦ ?_
    have : g • s y ∈ T ⁻¹' A := by simp [Set.mem_preimage, h.base_smul, h.base_section, hy]
    rw [Set.indicator_of_mem this]
  · rw [Set.indicator_of_notMem hy]
    refine (lintegral_congr fun g ↦ ?_).trans lintegral_zero
    have : g • s y ∉ T ⁻¹' A := by simp [Set.mem_preimage, h.base_smul, h.base_section, hy]
    simp [Set.indicator_of_notMem this]

end HasOrbitIntegral

end OrbitIntegral

end MeasureTheory.Measure
