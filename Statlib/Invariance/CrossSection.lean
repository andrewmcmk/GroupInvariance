/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.MaximalInvariants
public import Statlib.Invariance.RelativeInvariance
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Free actions with a global cross-section

Many group actions in statistics are *free with a global cross-section*: every point `x` can be
written uniquely as `x = g • s(y)` with `g` in the group and `y` in a "base" set `Y`. Examples:
* the translations of `ℝⁿ⁺¹`, with base the vectors whose first coordinate is `0`;
* the positive scalings of `ℝⁿ ∖ {0}`, with base the unit sphere;
* the location–scale group acting on non-constant vectors.

Such a decomposition is recorded as a measurable equivalence `e : G × Y ≃ᵐ Ω` with
`e (g * h, y) = g • e (h, y)`. The base coordinate `basePart` is then a maximal invariant, the
group coordinate `groupPart` is equivariant, and every equivariant map is determined by its
values on the cross-section. Images of `ρ.withDensity χ ⊗ τ` integrate along orbits
(`CrossSectionEquiv.hasOrbitIntegral`); this is the input to Wijsman's representation and to the
minimum risk equivariant estimator.

Free actions with a cross-section usually live on an invariant conull subset of the sample space
(`ℝⁿ ∖ {0}`). The last section transfers group transformation families and integrals to such
subsets.

## Main definitions

* `CrossSectionEquiv G Y Ω`: a measurable equivalence `G × Y ≃ᵐ Ω` compatible with the action.
* `CrossSectionEquiv.groupPart`, `CrossSectionEquiv.basePart`, `CrossSectionEquiv.sec`: the two
  coordinates of a point and the cross-section `y ↦ e (1, y)`.
* `subMulActionOfInvariant`: an invariant set as a `SubMulAction`.

## Main statements

* `CrossSectionEquiv.groupPart_smul_sec`: `x = groupPart x • sec (basePart x)`.
* `CrossSectionEquiv.isMaximalInvariant_basePart`: the base coordinate is a maximal invariant.
* `CrossSectionEquiv.eq_groupPart_smul`, `CrossSectionEquiv.isEquivariantMap_groupPart_smul`:
  equivariant maps are exactly `x ↦ groupPart x • a (basePart x)`.
* `CrossSectionEquiv.hasOrbitIntegral`: the image of `ρ.withDensity χ ⊗ τ` integrates along
  orbits.
* `IsEquivariantFamily.comap_subtypeVal`, `lintegral_eq_lintegral_subtype_comap_of_ae_mem`:
  restriction of a group
  transformation family to an invariant conull set.

## References

* R. A. Wijsman, Cross-sections of orbits and their application to densities of maximal
  invariants, *Proc. Fifth Berkeley Symp.* 1 (1967).
* R. A. Wijsman, *Invariant Measures on Groups and Their Use in Statistics*, IMS (1990).
* M. L. Eaton, *Group Invariance Applications in Statistics*, IMS/ASA (1989), Chapter 5.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace ProbabilityTheory

/-- A *global cross-section* for a free additive action: a measurable equivalence
`e : G × Y ≃ᵐ Ω` with `e (g + h, y) = g +ᵥ e (h, y)`. -/
structure AddCrossSectionEquiv (G Y Ω : Type*) [AddGroup G] [AddAction G Ω] [MeasurableSpace G]
    [MeasurableSpace Y] [MeasurableSpace Ω] where
  /-- The underlying measurable equivalence. -/
  equiv : G × Y ≃ᵐ Ω
  /-- Compatibility with the action. -/
  equiv_add : ∀ (g h : G) (y : Y), equiv (g + h, y) = g +ᵥ equiv (h, y)

/-- A *global cross-section* for a free action: a measurable equivalence `e : G × Y ≃ᵐ Ω` with
`e (g * h, y) = g • e (h, y)`. Every point is `x = g • e (1, y)` for a unique `(g, y)`. -/
@[to_additive existing AddCrossSectionEquiv]
structure CrossSectionEquiv (G Y Ω : Type*) [Group G] [MulAction G Ω] [MeasurableSpace G]
    [MeasurableSpace Y] [MeasurableSpace Ω] where
  /-- The underlying measurable equivalence. -/
  equiv : G × Y ≃ᵐ Ω
  /-- Compatibility with the action. -/
  equiv_mul : ∀ (g h : G) (y : Y), equiv (g * h, y) = g • equiv (h, y)

namespace CrossSectionEquiv

variable {G Y Ω : Type*} [Group G] [MulAction G Ω] [MeasurableSpace G] [MeasurableSpace Y]
  [MeasurableSpace Ω] (e : CrossSectionEquiv G Y Ω)

/-- The group coordinate of a point. -/
@[to_additive groupPart /-- The group coordinate of a point. -/]
def groupPart (x : Ω) : G := (e.equiv.symm x).1

/-- The base coordinate of a point: its position on the cross-section. -/
@[to_additive /-- The base coordinate of a point: its position on the cross-section. -/]
def basePart (x : Ω) : Y := (e.equiv.symm x).2

/-- The cross-section `y ↦ e (1, y)`. -/
@[to_additive /-- The cross-section `y ↦ e (0, y)`. -/]
def sec (y : Y) : Ω := e.equiv (1, y)

@[to_additive]
theorem equiv_apply (g : G) (y : Y) : e.equiv (g, y) = g • e.sec y := by
  rw [sec, ← e.equiv_mul, mul_one]

/-- Every point is its group coordinate applied to its point on the cross-section. -/
@[to_additive groupPart_vadd_sec /-- Every point is its group coordinate applied to its point on the
cross-section. -/]
theorem groupPart_smul_sec (x : Ω) : e.groupPart x • e.sec (e.basePart x) = x := by
  rw [← equiv_apply, groupPart, basePart, Prod.mk.eta, MeasurableEquiv.apply_symm_apply]

@[to_additive]
theorem equiv_symm_smul (g : G) (x : Ω) :
    e.equiv.symm (g • x) = (g * e.groupPart x, e.basePart x) := by
  conv_lhs => rw [← e.groupPart_smul_sec x]
  rw [smul_smul, ← equiv_apply, MeasurableEquiv.symm_apply_apply]

/-- The base coordinate is invariant. -/
@[to_additive /-- The base coordinate is invariant. -/]
theorem basePart_smul (g : G) (x : Ω) : e.basePart (g • x) = e.basePart x := by
  rw [basePart, equiv_symm_smul]

/-- The group coordinate is equivariant for left multiplication. -/
@[to_additive groupPart_vadd /-- The group coordinate is equivariant for left addition. -/]
theorem groupPart_smul (g : G) (x : Ω) : e.groupPart (g • x) = g * e.groupPart x := by
  rw [groupPart, equiv_symm_smul]

@[to_additive (attr := simp)]
theorem basePart_sec (y : Y) : e.basePart (e.sec y) = y := by
  rw [basePart, sec, MeasurableEquiv.symm_apply_apply]

@[to_additive (attr := simp) groupPart_sec]
theorem groupPart_sec (y : Y) : e.groupPart (e.sec y) = 1 := by
  rw [groupPart, sec, MeasurableEquiv.symm_apply_apply]

@[to_additive (attr := fun_prop) measurable_groupPart]
theorem measurable_groupPart : Measurable e.groupPart :=
  measurable_fst.comp e.equiv.symm.measurable

@[to_additive (attr := fun_prop)]
theorem measurable_basePart : Measurable e.basePart :=
  measurable_snd.comp e.equiv.symm.measurable

@[to_additive (attr := fun_prop)]
theorem measurable_sec : Measurable e.sec :=
  e.equiv.measurable.comp measurable_prodMk_left

/-- The base coordinate is a maximal invariant. -/
@[to_additive isAddMaximalInvariant_basePart
/-- The base coordinate is an additive maximal invariant. -/]
theorem isMaximalInvariant_basePart : IsMaximalInvariant G e.basePart where
  invariant := e.basePart_smul
  exists_smul_eq x y hxy := by
    refine ⟨e.groupPart y * (e.groupPart x)⁻¹, ?_⟩
    calc (e.groupPart y * (e.groupPart x)⁻¹) • x
        = (e.groupPart y * (e.groupPart x)⁻¹) • (e.groupPart x • e.sec (e.basePart x)) := by
          rw [e.groupPart_smul_sec]
      _ = e.groupPart y • e.sec (e.basePart y) := by rw [smul_smul, inv_mul_cancel_right, hxy]
      _ = y := e.groupPart_smul_sec y

/-- An equivariant map is determined by its values on the cross-section:
`d x = groupPart x • d (sec (basePart x))`. -/
@[to_additive eq_groupPart_vadd
/-- An equivariant map is determined by its values on the cross-section. -/]
theorem eq_groupPart_smul {𝓨 : Type*} [MulAction G 𝓨] {d : Ω → 𝓨} (hd : IsEquivariantMap G d)
    (x : Ω) : d x = e.groupPart x • d (e.sec (e.basePart x)) := by
  conv_lhs => rw [← e.groupPart_smul_sec x]
  exact hd _ _

/-- Conversely, any map on the cross-section extends to the equivariant map
`x ↦ groupPart x • a (basePart x)`. -/
@[to_additive isAddEquivariantMap_groupPart_vadd
/-- Any map on the cross-section extends to an equivariant map. -/]
theorem isEquivariantMap_groupPart_smul {𝓨 : Type*} [MulAction G 𝓨] (a : Y → 𝓨) :
    IsEquivariantMap G (fun x ↦ e.groupPart x • a (e.basePart x)) := fun g x ↦ by
  simp only [e.groupPart_smul, e.basePart_smul, mul_smul]

/-- **Orbit integrals from a cross-section.** The image of `ρ.withDensity χ ⊗ τ` under the
cross-section equivalence integrates along orbits, with group measure `ρ`, weight `χ` and base
measure `τ`. -/
@[to_additive hasAddOrbitIntegral
/-- **Orbit integrals from a cross-section**, additive version. -/]
theorem hasOrbitIntegral {ρ : Measure G} [SFinite ρ] {χ : G → ℝ≥0∞} (hχ : Measurable χ)
    {τ : Measure Y} [SFinite τ] :
    HasOrbitIntegral ρ χ (((ρ.withDensity χ).prod τ).map e.equiv) τ e.sec e.basePart where
  measurable_section := e.measurable_sec
  measurable_base := e.measurable_basePart
  base_smul := e.basePart_smul
  base_section := e.basePart_sec
  lintegral_eq f hf := by
    rw [lintegral_map_equiv, lintegral_prod_symm (fun z ↦ f (e.equiv z))
      (hf.comp e.equiv.measurable).aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    have hm : Measurable fun g : G ↦ f (e.equiv (g, y)) :=
      hf.comp (e.equiv.measurable.comp measurable_prodMk_right)
    rw [lintegral_withDensity_eq_lintegral_mul _ hχ hm]
    refine lintegral_congr fun g ↦ ?_
    simp only [Pi.mul_apply, equiv_apply, mul_comm]

end CrossSectionEquiv

/-! ### Restriction to an invariant conull set -/

section Subtype

variable {G Ω : Type*} [Group G] [MulAction G Ω] [MeasurableSpace Ω]

/-- An invariant set, as a `SubMulAction`. -/
@[to_additive /-- An invariant set, as a `SubAddAction`. -/]
def subMulActionOfInvariant (Ω₀ : Set Ω) (h₀ : ∀ (g : G) x, x ∈ Ω₀ → g • x ∈ Ω₀) :
    SubMulAction G Ω where
  carrier := Ω₀
  smul_mem' g _ hx := h₀ g _ hx

variable (S : SubMulAction G Ω)

@[to_additive]
instance [MeasurableConstSMul G Ω] : MeasurableConstSMul G S where
  measurable_const_smul g :=
    ((measurable_const_smul g).comp measurable_subtypeVal).subtype_mk

variable {S}

omit [MeasurableSpace Ω] in
@[to_additive]
theorem image_val_preimage_smul (g : G) (A : Set S) :
    (Subtype.val : S → Ω) '' ((fun x ↦ g • x) ⁻¹' A) =
      (fun x ↦ g • x) ⁻¹' ((Subtype.val : S → Ω) '' A) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g • y, hy, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have hx : x ∈ S := by
      have := S.smul_mem g⁻¹ y.property
      rwa [hyx, inv_smul_smul] at this
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change g • (⟨x, hx⟩ : S) ∈ A
    convert hy using 1
    exact Subtype.ext hyx.symm

/-- **Restriction to an invariant set.** A group transformation family restricts to a group
transformation family on any measurable invariant set. -/
@[to_additive /-- An additive group transformation family restricts to any measurable invariant
set. -/]
theorem IsEquivariantFamily.comap_subtypeVal [MeasurableConstSMul G Ω] {Θ : Type*} [MulAction G Θ]
    {P : Θ → Measure Ω} (hP : IsEquivariantFamily G P) (hS : MeasurableSet (S : Set Ω)) :
    IsEquivariantFamily G (fun θ ↦ (P θ).comap (Subtype.val : S → Ω)) := fun g θ ↦ by
  have he : MeasurableEmbedding (Subtype.val : S → Ω) := MeasurableEmbedding.subtypeVal hS
  ext A hA
  dsimp only
  rw [map_apply (measurable_const_smul g) hA, he.comap_apply, he.comap_apply, hP g θ,
    map_apply (measurable_const_smul g) (he.measurableSet_image' hA),
    image_val_preimage_smul]

/-- Integrals against a measure carried by a measurable set can be computed on that set. -/
theorem lintegral_eq_lintegral_subtype_comap_of_ae_mem {Ω₀ : Set Ω} (hΩ₀ : MeasurableSet Ω₀)
    {μ : Measure Ω}
    (hμ : ∀ᵐ x ∂μ, x ∈ Ω₀) (f : Ω → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∫⁻ x : Ω₀, f x ∂(μ.comap Subtype.val) := by
  rw [lintegral_subtype_comap hΩ₀, restrict_eq_self_of_ae_mem hμ]

/-- A measure carried by a measurable set is the image of its restriction to that set. -/
theorem map_comap_subtypeVal_of_ae_mem {Ω₀ : Set Ω} (hΩ₀ : MeasurableSet Ω₀) {μ : Measure Ω}
    (hμ : ∀ᵐ x ∂μ, x ∈ Ω₀) : (μ.comap (Subtype.val : Ω₀ → Ω)).map Subtype.val = μ := by
  rw [map_comap_subtypeVal hΩ₀, restrict_eq_self_of_ae_mem hμ]

end Subtype

end ProbabilityTheory
