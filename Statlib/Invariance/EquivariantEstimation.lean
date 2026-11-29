/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.TransformationFamilies
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.Probability.Kernel.Composition.CompNotation

/-!
# Equivariant estimation

An *invariant decision problem* consists of a group transformation family `θ ↦ P θ` and a loss
`ℓ θ a` that is invariant under the group acting on parameters and actions:
`ℓ (g • θ) (g • a) = ℓ θ a`. For such problems one restricts attention to *equivariant* decision
rules, `d (g • x) = g • d x`.

The central fact is that **the risk of an equivariant rule is constant on parameter orbits**, and
hence constant when the group acts transitively on the parameter space. Equivariant rules can then
be compared by a single number, and a *minimum risk equivariant* (MRE) rule is one minimizing it.

## Main definitions

* `IsInvariantLoss G ℓ`: `ℓ (g • θ) (g • a) = ℓ θ a`.
* `IsInvariantDecisionProblem G P ℓ`: an equivariant family together with an invariant loss.
* `risk ℓ P d θ`: the risk `∫⁻ x, ℓ θ (d x) ∂P θ` of a (non-randomized) rule `d`, and
  `kernelRisk ℓ P κ θ` for a randomized rule `κ : Kernel Ω 𝓨`.
* `IsEquivariantKernel G κ`: `κ (g • x) = (κ x).map (g • ·)`.
* `IsMRE G ℓ P d`: `d` is a measurable equivariant rule whose risk is no larger than that of any
  other measurable equivariant rule.

## Main statements

* `IsInvariantDecisionProblem.risk_smul`, `IsInvariantDecisionProblem.risk_eq_of_isPretransitive`:
  the risk of an equivariant rule is constant on orbits, and constant under a transitive action.
* `IsInvariantDecisionProblem.kernelRisk_smul`: the same for randomized equivariant rules.
* `IsInvariantDecisionProblem.comp_smul_const`, `isMRE_comp_smul_const_iff`: a problem with a
  transitive parameter space
  can be lifted to one whose parameter space is the group itself, without changing risks or MRE
  rules.
* `isEquivariantMap_of_isMLE`: under Eaton's density rule, a unique maximum likelihood estimator
  is equivariant.

## Implementation notes

Losses take values in `ℝ≥0∞`, as in Mathlib's `ProbabilityTheory.avgRisk`. No measurability of the
loss or of the rule is needed for the constant-risk theorem: the change of variables is along the
measurable equivalence `x ↦ g • x`.

## References

* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer (1998),
  Sections 3.1–3.2.
* M. L. Eaton, *Group Invariance Applications in Statistics*, IMS/ASA (1989), Chapter 6.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable (G : Type*) {Θ Ω 𝓨 : Type*} [Group G] [MulAction G Θ] [MeasurableSpace Ω]
  [MulAction G Ω]

/-- A loss `ℓ : Θ → 𝓨 → ℝ≥0∞` is *invariant* if `ℓ (g • θ) (g • a) = ℓ θ a`. -/
@[to_additive IsAddInvariantLoss
/-- A loss is *invariant* if `ℓ (g +ᵥ θ) (g +ᵥ a) = ℓ θ a`. -/]
def IsInvariantLoss [MulAction G 𝓨] (ℓ : Θ → 𝓨 → ℝ≥0∞) : Prop :=
  ∀ (g : G) (θ : Θ) (a : 𝓨), ℓ (g • θ) (g • a) = ℓ θ a

/-- An *invariant decision problem* for an additive group: an additive group transformation family
with an invariant loss. -/
structure IsAddInvariantDecisionProblem (G : Type*) {Θ Ω 𝓨 : Type*} [AddGroup G] [AddAction G Θ]
    [MeasurableSpace Ω] [AddAction G Ω] [AddAction G 𝓨] (P : Θ → Measure Ω)
    (ℓ : Θ → 𝓨 → ℝ≥0∞) : Prop where
  /-- The model is an additive group transformation family. -/
  family : IsAddEquivariantFamily G P
  /-- The loss is invariant. -/
  loss : IsAddInvariantLoss G ℓ

/-- An *invariant decision problem*: a group transformation family with an invariant loss. -/
@[to_additive existing IsAddInvariantDecisionProblem]
structure IsInvariantDecisionProblem [MulAction G 𝓨] (P : Θ → Measure Ω) (ℓ : Θ → 𝓨 → ℝ≥0∞) :
    Prop where
  /-- The model is a group transformation family. -/
  family : IsEquivariantFamily G P
  /-- The loss is invariant. -/
  loss : IsInvariantLoss G ℓ

/-- The risk `∫⁻ x, ℓ θ (d x) ∂P θ` of a non-randomized decision rule `d` at the parameter `θ`. -/
noncomputable def risk (ℓ : Θ → 𝓨 → ℝ≥0∞) (P : Θ → Measure Ω) (d : Ω → 𝓨) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ x, ℓ θ (d x) ∂P θ

/-- The risk `∫⁻ a, ℓ θ a ∂(κ ∘ₘ P θ)` of a randomized decision rule `κ` at the parameter `θ`. -/
noncomputable def kernelRisk [MeasurableSpace 𝓨] (ℓ : Θ → 𝓨 → ℝ≥0∞) (P : Θ → Measure Ω)
    (κ : Kernel Ω 𝓨) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ a, ℓ θ a ∂(κ ∘ₘ P θ)

/-- A randomized decision rule is *equivariant* if `κ (g • x) = (κ x).map (g • ·)`. -/
@[to_additive IsAddEquivariantKernel
/-- A randomized decision rule is *equivariant* if `κ (g +ᵥ x) = (κ x).map (g +ᵥ ·)`. -/]
def IsEquivariantKernel [MeasurableSpace 𝓨] [MulAction G 𝓨] (κ : Kernel Ω 𝓨) : Prop :=
  ∀ (g : G) (x : Ω), κ (g • x) = (κ x).map (fun a ↦ g • a)

variable {G}

/-- The risk of a non-randomized rule is the risk of the corresponding deterministic kernel. -/
theorem kernelRisk_deterministic [MeasurableSpace 𝓨] (ℓ : Θ → 𝓨 → ℝ≥0∞) (P : Θ → Measure Ω)
    {d : Ω → 𝓨} (hd : Measurable d) (hℓ : ∀ θ, Measurable (ℓ θ)) (θ : Θ) :
    kernelRisk ℓ P (Kernel.deterministic d hd) θ = risk ℓ P d θ := by
  rw [kernelRisk, Measure.deterministic_comp_eq_map, lintegral_map (hℓ θ) hd, risk]

namespace IsInvariantDecisionProblem

variable [MulAction G 𝓨] [MeasurableConstSMul G Ω] {P : Θ → Measure Ω} {ℓ : Θ → 𝓨 → ℝ≥0∞}

/-- **The risk of an equivariant rule is constant on parameter orbits.** -/
@[to_additive /-- **The risk of an equivariant rule is constant on parameter orbits.** -/]
theorem risk_smul (hD : IsInvariantDecisionProblem G P ℓ) {d : Ω → 𝓨}
    (hd : IsEquivariantMap G d) (g : G) (θ : Θ) : risk ℓ P d (g • θ) = risk ℓ P d θ := by
  have hmap : (fun x : Ω ↦ g • x) = ⇑(MeasurableEquiv.smul g : Ω ≃ᵐ Ω) := rfl
  rw [risk, hD.family g θ, hmap, lintegral_map_equiv, risk]
  refine lintegral_congr fun x ↦ ?_
  rw [MeasurableEquiv.smul_apply, hd g x, hD.loss]

/-- **The risk of an equivariant rule is constant** when the group acts transitively on the
parameter space. -/
@[to_additive /-- **The risk of an equivariant rule is constant** under a transitive action. -/]
theorem risk_eq_of_isPretransitive [MulAction.IsPretransitive G Θ]
    (hD : IsInvariantDecisionProblem G P ℓ) {d : Ω → 𝓨} (hd : IsEquivariantMap G d)
    (θ θ' : Θ) : risk ℓ P d θ = risk ℓ P d θ' := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G θ' θ
  exact hD.risk_smul hd g θ'

/-- **The risk of a randomized equivariant rule is constant on parameter orbits.** -/
@[to_additive
/-- **The risk of a randomized equivariant rule is constant on parameter orbits.** -/]
theorem kernelRisk_smul [MeasurableSpace 𝓨] [MeasurableConstSMul G 𝓨]
    (hD : IsInvariantDecisionProblem G P ℓ) {κ : Kernel Ω 𝓨} (hκ : IsEquivariantKernel G κ)
    (g : G) (θ : Θ) : kernelRisk ℓ P κ (g • θ) = kernelRisk ℓ P κ θ := by
  have hcomp : κ ∘ₘ P (g • θ) = (κ ∘ₘ P θ).map (fun a ↦ g • a) := by
    rw [hD.family g θ, Measure.bind_map (measurable_const_smul g).aemeasurable
      κ.measurable.aemeasurable, Measure.map_bind κ.measurable.aemeasurable
      (measurable_const_smul g).aemeasurable]
    simp_rw [hκ g]
  have hmap : (fun a : 𝓨 ↦ g • a) = ⇑(MeasurableEquiv.smul g : 𝓨 ≃ᵐ 𝓨) := rfl
  rw [kernelRisk, hcomp, hmap, lintegral_map_equiv, kernelRisk]
  refine lintegral_congr fun a ↦ ?_
  rw [MeasurableEquiv.smul_apply, hD.loss]

end IsInvariantDecisionProblem

/-! ### Minimum risk equivariant rules -/

section MRE

variable [MulAction G 𝓨] [MeasurableSpace 𝓨]

/-- A *minimum risk equivariant* (MRE) rule for an additive group. -/
structure IsAddMRE (G : Type*) {Θ Ω 𝓨 : Type*} [AddGroup G] [MeasurableSpace Ω] [AddAction G Ω]
    [AddAction G 𝓨] [MeasurableSpace 𝓨] (ℓ : Θ → 𝓨 → ℝ≥0∞) (P : Θ → Measure Ω) (d : Ω → 𝓨) :
    Prop where
  /-- An MRE rule is measurable. -/
  measurable : Measurable d
  /-- An MRE rule is equivariant. -/
  equivariant : IsAddEquivariantMap G d
  /-- An MRE rule has minimal risk among measurable equivariant rules. -/
  risk_le : ∀ d' : Ω → 𝓨, Measurable d' → IsAddEquivariantMap G d' → ∀ θ,
    risk ℓ P d θ ≤ risk ℓ P d' θ

variable (G) in
/-- A *minimum risk equivariant* (MRE) rule: a measurable equivariant rule whose risk is no larger,
at every parameter, than that of any other measurable equivariant rule. -/
@[to_additive existing IsAddMRE]
structure IsMRE (ℓ : Θ → 𝓨 → ℝ≥0∞) (P : Θ → Measure Ω) (d : Ω → 𝓨) : Prop where
  /-- An MRE rule is measurable. -/
  measurable : Measurable d
  /-- An MRE rule is equivariant. -/
  equivariant : IsEquivariantMap G d
  /-- An MRE rule has minimal risk among measurable equivariant rules. -/
  risk_le : ∀ d' : Ω → 𝓨, Measurable d' → IsEquivariantMap G d' → ∀ θ,
    risk ℓ P d θ ≤ risk ℓ P d' θ

omit [MulAction G Θ] in
/-- An MRE rule has risk no larger than that of any equivariant estimator, for example the maximum
likelihood estimator when it is equivariant. -/
@[to_additive IsAddMRE.risk_le_of_isAddEquivariantMap
/-- An MRE rule has risk no larger than that of any equivariant estimator. -/]
theorem IsMRE.risk_le_of_isEquivariantMap {ℓ : Θ → 𝓨 → ℝ≥0∞} {P : Θ → Measure Ω}
    {d d' : Ω → 𝓨} (hd : IsMRE G ℓ P d) (hd'm : Measurable d') (hd' : IsEquivariantMap G d')
    (θ : Θ) : risk ℓ P d θ ≤ risk ℓ P d' θ :=
  hd.risk_le d' hd'm hd' θ

end MRE

/-! ### Lifting a transitive problem to the group -/

section Lift

variable [MulAction G 𝓨] {P : Θ → Measure Ω} {ℓ : Θ → 𝓨 → ℝ≥0∞}

/-- **Lifting to the group.** For a base point `θ₀`, the problem with parameter space `G` (acting on
itself by left multiplication), family `g ↦ P (g • θ₀)` and loss `(g, a) ↦ ℓ (g • θ₀) a` is again
an invariant decision problem. -/
@[to_additive /-- **Lifting to the group**, additive version. -/]
theorem IsInvariantDecisionProblem.comp_smul_const (hD : IsInvariantDecisionProblem G P ℓ)
    (θ₀ : Θ) :
    IsInvariantDecisionProblem G (fun g : G ↦ P (g • θ₀)) (fun g a ↦ ℓ (g • θ₀) a) where
  family g h := by simp only [smul_eq_mul, mul_smul, hD.family g (h • θ₀)]
  loss g h a := by
    simp only [smul_eq_mul, mul_smul]
    exact hD.loss g (h • θ₀) a

omit [MulAction G Ω] [MulAction G 𝓨] in
/-- The lifted problem has the same risks: the risk at `g` is the risk at `g • θ₀`. -/
@[to_additive /-- The lifted problem has the same risks. -/]
theorem risk_comp_smul_const (θ₀ : Θ) (d : Ω → 𝓨) (g : G) :
    risk (fun g a ↦ ℓ (g • θ₀) a) (fun g : G ↦ P (g • θ₀)) d g = risk ℓ P d (g • θ₀) := rfl

/-- If the group acts transitively on the parameter space, a rule is MRE for the original problem
exactly when it is MRE for the problem lifted to the group. -/
@[to_additive isAddMRE_comp_vadd_const_iff
/-- A rule is MRE exactly when it is MRE for the problem lifted to the group. -/]
theorem isMRE_comp_smul_const_iff [MeasurableSpace 𝓨] [MulAction.IsPretransitive G Θ] (θ₀ : Θ)
    {d : Ω → 𝓨} :
    IsMRE G (fun g a ↦ ℓ (g • θ₀) a) (fun g : G ↦ P (g • θ₀)) d ↔ IsMRE G ℓ P d := by
  constructor
  · rintro ⟨hm, he, hr⟩
    refine ⟨hm, he, fun d' hd'm hd' θ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G θ₀ θ
    exact hr d' hd'm hd' g
  · rintro ⟨hm, he, hr⟩
    exact ⟨hm, he, fun d' hd'm hd' g ↦ hr d' hd'm hd' (g • θ₀)⟩

end Lift

/-! ### The maximum likelihood estimator is equivariant -/

section MLE

/-- `θhat` is the *(unique) maximum likelihood estimator* for the densities `p`: for every
observation `x`, `θhat x` maximizes the likelihood `θ ↦ p θ x`, and it is the only maximizer. -/
def IsMLE (p : Θ → Ω → ℝ≥0∞) (θhat : Ω → Θ) : Prop :=
  ∀ x, (∀ θ, p θ x ≤ p (θhat x) x) ∧ ∀ θ, (∀ θ', p θ' x ≤ p θ x) → θ = θhat x

omit [MeasurableSpace Ω] in
/-- **The maximum likelihood estimator is equivariant.** Suppose the densities `p θ` transform by a
multiplier `χ` with `χ g ≠ 0` and `χ g ≠ ∞` (Eaton's density rule: `p (g • θ) (g • x) * χ g =
p θ x`). If `θ̂ x` is the unique maximizer of the likelihood `θ ↦ p θ x` for every `x`, then
`θ̂ (g • x) = g • θ̂ x`. -/
@[to_additive isAddEquivariantMap_of_isMLE
/-- **The maximum likelihood estimator is equivariant**, additive version. -/]
theorem isEquivariantMap_of_isMLE {p : Θ → Ω → ℝ≥0∞} {χ : G → ℝ≥0∞}
    (hχ₀ : ∀ g, χ g ≠ 0) (hχ : ∀ g, χ g ≠ ∞)
    (hp : ∀ (g : G) (θ : Θ) (x : Ω), p (g • θ) (g • x) * χ g = p θ x) {θhat : Ω → Θ}
    (hθhat : IsMLE p θhat) : IsEquivariantMap G θhat := fun g x ↦ by
  refine ((hθhat (g • x)).2 (g • θhat x) fun θ' ↦ ?_).symm
  rw [← ENNReal.mul_le_mul_iff_left (hχ₀ g) (hχ g), hp, ← smul_inv_smul g θ', hp]
  exact (hθhat x).1 _

end MLE

end ProbabilityTheory
