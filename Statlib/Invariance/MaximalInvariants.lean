/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.TransformationFamilies

/-!
# Maximal invariants

A statistic `T` is a *maximal invariant* for an action of a group `G` on a set `X` if it is
invariant and separates orbits: `T x = T y` holds exactly when `y = g • x` for some `g`. Every
invariant statistic is then a function of `T` (Lehmann–Romano, Theorem 6.2.1), and this is how
invariance reduces the data in testing and estimation problems.

## Main definitions

* `IsMaximalInvariant G T`: `T` is invariant and `T x = T y` implies `y = g • x` for some `g`.

## Main statements

* `IsMaximalInvariant.factorsThrough`, `IsMaximalInvariant.exists_eq_comp`: every invariant
  statistic is a function of a maximal invariant.
* `isMaximalInvariant_quotientMk`: the projection onto the orbit space is a maximal invariant.
* `IsInvariantStatistic.measurable_quotientLift`, `measurable_and_isInvariantStatistic_iff`:
  the measurable invariant statistics are exactly the measurable functions of the orbit.
* `IsMaximalInvariant.eq_comp_section`: given a section of a maximal invariant, every invariant
  statistic `S` equals `(S ∘ s) ∘ T`, with `S ∘ s` measurable when `S` and `s` are.
* `IsMaximalInvariant.comp_of_isEquivariantMap` (invariance by stages, Lehmann–Romano Thm 6.2.2):
  a maximal invariant for an induced action, composed with a maximal invariant for a subgroup,
  is a maximal invariant for the whole group.
* `IsEquivariantFamily.map_invariant_eq_of_isMaximalInvariant` (Lehmann–Romano, Section 6.3): in a
  group transformation family, the law of an invariant statistic depends on the parameter only
  through a maximal invariant of the action on the parameter space.

## Implementation notes

The factor map of an invariant statistic through an arbitrary maximal invariant need not be
measurable. Measurability is obtained in two standard ways:
* through the orbit space `MulAction.orbitRel.Quotient G X` with its quotient σ-algebra, which
  needs no extra hypotheses;
* through a measurable section of the maximal invariant, which concrete examples supply.

## References

* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer (2005),
  Sections 6.2–6.3.
* M. L. Eaton, *Group Invariance Applications in Statistics*, IMS/ASA (1989), Chapter 2.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable (G : Type*) {X 𝓣 𝓤 : Type*} [Group G] [MulAction G X]

/-- A statistic `T : X → 𝓣` is a *maximal invariant* for the additive action of `G` on `X` if
it is invariant and separates orbits: `T x = T y` implies `g +ᵥ x = y` for some `g`. -/
structure IsAddMaximalInvariant (G : Type*) {X 𝓣 : Type*} [AddGroup G] [AddAction G X]
    (T : X → 𝓣) : Prop where
  /-- A maximal invariant is invariant. -/
  invariant : IsAddInvariantStatistic G T
  /-- A maximal invariant separates orbits. -/
  exists_vadd_eq : ∀ x y, T x = T y → ∃ g : G, g +ᵥ x = y

/-- A statistic `T : X → 𝓣` is a *maximal invariant* for the action of `G` on `X` if it is
invariant and separates orbits: `T x = T y` implies `g • x = y` for some `g`. -/
@[to_additive existing IsAddMaximalInvariant]
structure IsMaximalInvariant (T : X → 𝓣) : Prop where
  /-- A maximal invariant is invariant. -/
  invariant : IsInvariantStatistic G T
  /-- A maximal invariant separates orbits. -/
  exists_smul_eq : ∀ x y, T x = T y → ∃ g : G, g • x = y

variable {G}

namespace IsMaximalInvariant

variable {T : X → 𝓣}

/-- A maximal invariant takes the same value at two points exactly when they lie in the same
orbit. -/
@[to_additive /-- An additive maximal invariant takes the same value at two points exactly when
they lie in the same orbit. -/]
theorem eq_iff (hT : IsMaximalInvariant G T) {x y : X} :
    T x = T y ↔ ∃ g : G, g • x = y :=
  ⟨hT.exists_smul_eq x y, fun ⟨g, hg⟩ ↦ hg ▸ (hT.invariant g x).symm⟩

/-- Every invariant statistic factors through a maximal invariant. -/
@[to_additive /-- Every invariant statistic factors through an additive maximal invariant. -/]
theorem factorsThrough (hT : IsMaximalInvariant G T) {S : X → 𝓤}
    (hS : IsInvariantStatistic G S) : S.FactorsThrough T := fun x y hxy ↦ by
  obtain ⟨g, rfl⟩ := hT.exists_smul_eq x y hxy
  exact (hS g x).symm

/-- **Lehmann–Romano, Theorem 6.2.1.** Every invariant statistic is a function of a maximal
invariant. -/
@[to_additive /-- Every invariant statistic is a function of an additive maximal invariant. -/]
theorem exists_eq_comp [Nonempty 𝓤] (hT : IsMaximalInvariant G T) {S : X → 𝓤}
    (hS : IsInvariantStatistic G S) : ∃ h : 𝓣 → 𝓤, S = h ∘ T := by
  classical
  refine ⟨Function.extend T S (fun _ ↦ Classical.arbitrary 𝓤), funext fun x ↦ ?_⟩
  exact ((hT.factorsThrough hS).extend_apply _ x).symm

/-- If `s` is a section of a maximal invariant `T` (that is, `T (s t) = t`), then every invariant
statistic `S` satisfies `S = (S ∘ s) ∘ T`. When `S` and `s` are measurable, so is the factor
`S ∘ s`. -/
@[to_additive /-- If `s` is a section of an additive maximal invariant `T`, then every invariant
statistic `S` satisfies `S = (S ∘ s) ∘ T`. -/]
theorem eq_comp_section (hT : IsMaximalInvariant G T) {s : 𝓣 → X}
    (hs : ∀ t, T (s t) = t) {S : X → 𝓤} (hS : IsInvariantStatistic G S) :
    S = (S ∘ s) ∘ T :=
  funext fun x ↦ hT.factorsThrough hS (hs (T x)).symm

/-- The composition of a maximal invariant with an injective map is a maximal invariant. -/
@[to_additive /-- The composition of an additive maximal invariant with an injective map is an
additive maximal invariant. -/]
theorem comp_injective (hT : IsMaximalInvariant G T) {u : 𝓣 → 𝓤} (hu : Function.Injective u) :
    IsMaximalInvariant G (u ∘ T) where
  invariant := hT.invariant.comp_left u
  exists_smul_eq x y hxy := hT.exists_smul_eq x y (hu hxy)

end IsMaximalInvariant

/-! ### The orbit space -/

section Quotient

/-- The projection onto the orbit space is a maximal invariant. -/
@[to_additive isAddMaximalInvariant_quotientMk
/-- The projection onto the orbit space is an additive maximal invariant. -/]
theorem isMaximalInvariant_quotientMk :
    IsMaximalInvariant G (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X) where
  invariant g x := Quotient.sound' (MulAction.mem_orbit_iff.2 ⟨g, rfl⟩)
  exists_smul_eq x y hxy := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact' hxy))
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

/-- An invariant statistic, as a function on the orbit space. -/
@[to_additive /-- An invariant statistic, as a function on the orbit space. -/]
def IsInvariantStatistic.quotientLift {S : X → 𝓤} (hS : IsInvariantStatistic G S) :
    MulAction.orbitRel.Quotient G X → 𝓤 :=
  Quotient.lift S fun x y hxy ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hxy)
    exact hS g y

@[to_additive (attr := simp)]
theorem IsInvariantStatistic.quotientLift_mk {S : X → 𝓤} (hS : IsInvariantStatistic G S)
    (x : X) : hS.quotientLift (Quotient.mk'' x) = S x := rfl

@[to_additive]
theorem IsInvariantStatistic.quotientLift_comp_mk {S : X → 𝓤} (hS : IsInvariantStatistic G S) :
    hS.quotientLift ∘ Quotient.mk'' = S := rfl

variable [MeasurableSpace X] [MeasurableSpace 𝓤]

/-- A measurable invariant statistic is a measurable function of the orbit. -/
@[to_additive /-- A measurable invariant statistic is a measurable function of the orbit. -/]
theorem IsInvariantStatistic.measurable_quotientLift {S : X → 𝓤}
    (hS : IsInvariantStatistic G S) (hSm : Measurable S) : Measurable hS.quotientLift :=
  measurable_from_quotient.2 hSm

/-- The measurable invariant statistics are exactly the measurable functions of the orbit. -/
@[to_additive measurable_and_isAddInvariantStatistic_iff
/-- The measurable invariant statistics are exactly the measurable functions of the
orbit. -/]
theorem measurable_and_isInvariantStatistic_iff {S : X → 𝓤} :
    (Measurable S ∧ IsInvariantStatistic G S) ↔
      ∃ h : MulAction.orbitRel.Quotient G X → 𝓤, Measurable h ∧ S = h ∘ Quotient.mk'' := by
  refine ⟨fun ⟨hSm, hS⟩ ↦ ⟨hS.quotientLift, hS.measurable_quotientLift hSm, rfl⟩, ?_⟩
  rintro ⟨h, hh, rfl⟩
  exact ⟨hh.comp measurable_quotient_mk'', isMaximalInvariant_quotientMk.invariant.comp_left h⟩

end Quotient

/-! ### Invariance by stages -/

section Stages

/-- If `T` is a maximal invariant for a normal subgroup `H`, then the value of `T` at `g • x`
depends only on the value of `T` at `x`. This is what makes the action of `G` descend to the
values of `T`. -/
@[to_additive /-- If `T` is an additive maximal invariant for a normal subgroup `H`, then the value
of `T` at `g +ᵥ x` depends only on the value of `T` at `x`. -/]
theorem IsMaximalInvariant.apply_smul_eq_of_normal {H : Subgroup G} [H.Normal] {T : X → 𝓣}
    (hT : IsMaximalInvariant H T) (g : G) {x y : X} (hxy : T x = T y) :
    T (g • x) = T (g • y) := by
  obtain ⟨⟨h, hH⟩, rfl⟩ := hT.exists_smul_eq x y hxy
  have hconj : g * h * g⁻¹ ∈ H := Subgroup.Normal.conj_mem h hH g
  have : g • (h • x) = (g * h * g⁻¹) • (g • x) := by
    simp [mul_smul, inv_smul_smul]
  rw [Subgroup.mk_smul, this]
  exact (hT.invariant ⟨_, hconj⟩ (g • x)).symm

/-- **Invariance by stages (Lehmann–Romano, Theorem 6.2.2).** Let `T` be a maximal invariant for a
subgroup `H ≤ G`, and suppose `G` acts on the values of `T` so that `T` is equivariant. If `V` is
a maximal invariant for that action, then `V ∘ T` is a maximal invariant for `G`. -/
@[to_additive IsAddMaximalInvariant.comp_of_isAddEquivariantMap
/-- **Invariance by stages.** Let `T` be an additive maximal invariant for a subgroup
`H ≤ G`, and suppose `G` acts on the values of `T` so that `T` is equivariant. If `V` is a maximal
invariant for that action, then `V ∘ T` is a maximal invariant for `G`. -/]
theorem IsMaximalInvariant.comp_of_isEquivariantMap [MulAction G 𝓣] {H : Subgroup G}
    {T : X → 𝓣} (hT : IsMaximalInvariant H T) (hTe : IsEquivariantMap G T) {V : 𝓣 → 𝓤}
    (hV : IsMaximalInvariant G V) : IsMaximalInvariant G (V ∘ T) where
  invariant := hV.invariant.comp_isEquivariantMap hTe
  exists_smul_eq x y hxy := by
    obtain ⟨g, hg⟩ := hV.exists_smul_eq (T x) (T y) hxy
    rw [← hTe g x] at hg
    obtain ⟨h, rfl⟩ := hT.exists_smul_eq (g • x) y hg
    exact ⟨h * g, by rw [mul_smul]; rfl⟩

end Stages

/-! ### Laws of invariant statistics -/

section Laws

variable {Ω Θ 𝓥 : Type*} [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω]
  [MulAction G Θ] [MeasurableSpace 𝓣] {P : Θ → Measure Ω}

/-- **Lehmann–Romano, Section 6.3.** In a group transformation family, the law of a measurable
invariant statistic depends on the parameter only through a maximal invariant `v` of the action
on the parameter space. -/
@[to_additive IsAddEquivariantFamily.map_invariant_eq_of_isAddMaximalInvariant
/-- In an additive group transformation family, the law of a measurable invariant
statistic depends on the parameter only through an additive maximal invariant of the action on
the parameter space. -/]
theorem IsEquivariantFamily.map_invariant_eq_of_isMaximalInvariant (hP : IsEquivariantFamily G P)
    {T : Ω → 𝓣} (hT : IsInvariantStatistic G T) (hTm : Measurable T) {v : Θ → 𝓥}
    (hv : IsMaximalInvariant G v) {θ θ' : Θ} (h : v θ = v θ') :
    (P θ).map T = (P θ').map T := by
  obtain ⟨g, rfl⟩ := hv.exists_smul_eq θ θ' h
  exact (hP.map_invariant hT hTm g θ).symm

/-- In a group transformation family, the law of a measurable invariant statistic is a function
of a maximal invariant of the parameter: `(P θ).map T = h (v θ)`. -/
@[to_additive /-- In an additive group transformation family, the law of a measurable invariant
statistic is a function of an additive maximal invariant of the parameter. -/]
theorem IsEquivariantFamily.exists_map_invariant_eq_comp (hP : IsEquivariantFamily G P)
    {T : Ω → 𝓣} (hT : IsInvariantStatistic G T) (hTm : Measurable T) {v : Θ → 𝓥}
    (hv : IsMaximalInvariant G v) : ∃ h : 𝓥 → Measure 𝓣, ∀ θ, (P θ).map T = h (v θ) := by
  classical
  have hf : (fun θ ↦ (P θ).map T).FactorsThrough v := fun θ θ' h ↦
    hP.map_invariant_eq_of_isMaximalInvariant hT hTm hv h
  exact ⟨Function.extend v (fun θ ↦ (P θ).map T) (fun _ ↦ 0),
    fun θ ↦ (hf.extend_apply _ θ).symm⟩

/-- If the group acts transitively on the parameter space, the law of a maximal invariant (indeed
of any measurable invariant statistic) does not depend on the parameter. -/
@[to_additive /-- If the group acts transitively on the parameter space, the law of an additive
maximal invariant does not depend on the parameter. -/]
theorem IsMaximalInvariant.map_eq_of_isPretransitive [MulAction.IsPretransitive G Θ]
    (hP : IsEquivariantFamily G P) {T : Ω → 𝓣} (hT : IsMaximalInvariant G T)
    (hTm : Measurable T) (θ θ' : Θ) : (P θ).map T = (P θ').map T :=
  hP.map_invariant_eq_of_isPretransitive hT.invariant hTm θ θ'

end Laws

end ProbabilityTheory
