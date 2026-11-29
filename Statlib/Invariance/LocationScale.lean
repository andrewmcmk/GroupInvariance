/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.MaximalInvariants
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The location–scale group

The *location–scale group* consists of the increasing affine maps `x ↦ a + b x` of the real line
(`b > 0`), composed as maps:
`(a, b) * (a', b') = (a + b a', b b')`. It acts on `ℝ`, coordinatewise on `ι → ℝ` (so on samples
`ℝⁿ`), and on itself, where it parametrizes location–scale families by `θ = (μ, σ)` with
`σ > 0`. A location–scale family is a group transformation family for this group.

This file sets up the group and its actions. Its topology and its left and right Haar
measures, which differ (the group is not unimodular), are needed only for minimum risk
equivariant estimation in location–scale models.

## Main definitions

* `LocScale`: the group of maps `x ↦ a + b x` with `b > 0`.
* `LocScale.scaleSubgroup`, `LocScale.locSubgroup`: the scalings `x ↦ b x` and the translations
  `x ↦ a + x`. The translations form a normal subgroup.

## Main statements

* `LocScale.smul_def`: `g • x = g.loc + g.scale * x`.
* `LocScale.instMeasurableConstSMul`: the action on `ℝ` is measurable, hence so is the
  coordinatewise action on `ι → ℝ`.

## Implementation notes

The parameter `θ = (μ, σ)` of a location–scale family is itself an element of `LocScale`, acting
on the parameter space by left multiplication. This makes the action on the parameter space free
and transitive, which is the setting of minimum risk equivariant estimation.

## References

* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer (1998),
  Section 3.3.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace ProbabilityTheory

/-- The *location–scale group*: the increasing affine maps `x ↦ loc + scale * x` of the real
line, with `scale > 0`. -/
@[ext]
structure LocScale where
  /-- The location (shift) part `a` of `x ↦ a + b x`. -/
  loc : ℝ
  /-- The scale part `b` of `x ↦ a + b x`. -/
  scale : ℝ
  /-- The scale is positive. -/
  scale_pos : 0 < scale

namespace LocScale

instance : Mul LocScale :=
  ⟨fun g h ↦ ⟨g.loc + g.scale * h.loc, g.scale * h.scale, mul_pos g.scale_pos h.scale_pos⟩⟩

instance : One LocScale := ⟨⟨0, 1, one_pos⟩⟩

instance : Inv LocScale := ⟨fun g ↦ ⟨-g.loc / g.scale, g.scale⁻¹, inv_pos.2 g.scale_pos⟩⟩

@[simp] theorem mul_loc (g h : LocScale) : (g * h).loc = g.loc + g.scale * h.loc := rfl
@[simp] theorem mul_scale (g h : LocScale) : (g * h).scale = g.scale * h.scale := rfl
@[simp] theorem one_loc : (1 : LocScale).loc = 0 := rfl
@[simp] theorem one_scale : (1 : LocScale).scale = 1 := rfl
@[simp] theorem inv_loc (g : LocScale) : g⁻¹.loc = -g.loc / g.scale := rfl
@[simp] theorem inv_scale (g : LocScale) : g⁻¹.scale = g.scale⁻¹ := rfl

instance : Group LocScale where
  mul_assoc g h k := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    have := g.scale_pos.ne'
    ext
    · simp; field_simp; ring
    · simp; field_simp

/-- The location–scale group acts on the real line by `g • x = g.loc + g.scale * x`. -/
instance : MulAction LocScale ℝ where
  smul g x := g.loc + g.scale * x
  one_smul x := by simp [HSMul.hSMul]
  mul_smul g h x := by
    change (g * h).loc + (g * h).scale * x = g.loc + g.scale * (h.loc + h.scale * x)
    simp only [mul_loc, mul_scale]
    ring

theorem smul_def (g : LocScale) (x : ℝ) : g • x = g.loc + g.scale * x := rfl

instance instMeasurableConstSMul : MeasurableConstSMul LocScale ℝ where
  measurable_const_smul g := by
    simp only [smul_def]
    fun_prop

/-- The coordinatewise action on samples: `(g • x) i = g.loc + g.scale * x i`. -/
theorem smul_pi_apply {ι : Type*} (g : LocScale) (x : ι → ℝ) (i : ι) :
    (g • x) i = g.loc + g.scale * x i := rfl

/-- The pure scaling `x ↦ b x` (`b > 0`). -/
def ofScale (b : ℝ) (hb : 0 < b) : LocScale := ⟨0, b, hb⟩

/-- The pure translation `x ↦ a + x`. -/
def ofLoc (a : ℝ) : LocScale := ⟨a, 1, one_pos⟩

/-- The subgroup of scalings `x ↦ b x`, `b > 0`. -/
def scaleSubgroup : Subgroup LocScale where
  carrier := {g | g.loc = 0}
  mul_mem' {g h} hg hh := by simp_all
  one_mem' := rfl
  inv_mem' {g} hg := by simp_all

/-- The subgroup of translations `x ↦ a + x`. -/
def locSubgroup : Subgroup LocScale where
  carrier := {g | g.scale = 1}
  mul_mem' {g h} hg hh := by simp_all
  one_mem' := rfl
  inv_mem' {g} hg := by simp_all

/-- The translations form a normal subgroup. -/
instance : locSubgroup.Normal where
  conj_mem n hn g := by
    change n.scale = 1 at hn
    change (g * n * g⁻¹).scale = 1
    have := g.scale_pos.ne'
    simp [hn]
    field_simp

theorem ofScale_mem_scaleSubgroup (b : ℝ) (hb : 0 < b) : ofScale b hb ∈ scaleSubgroup := rfl

theorem ofLoc_mem_locSubgroup (a : ℝ) : ofLoc a ∈ locSubgroup := rfl

end LocScale

end ProbabilityTheory
