/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.Amenability
public import Statlib.Invariance.RelativeInvariance
public import Statlib.Invariance.LocationScaleHaar

/-!
# Examples: asymptotically right invariant sequences

**Translations of the real line.** The symmetric intervals `[-(k + 1), k + 1]` form a Følner
sequence for the translation group `Multiplicative ℝ` acting on itself, with respect to its Haar
measure `translationHaar` (`isFoelner_Icc`): translating by `c` changes the interval by a set of
length at most `2 |c|`, while its length `2 (k + 1)` tends to infinity. Hence the uniform
distributions on these intervals are asymptotically invariant (`isAsympRightInvariant_cond_Icc`).
This is the sequence used in the Hunt–Stein theorem for location families.

**The location–scale group.** The affine group `x ↦ a + b x` is amenable but not unimodular. In
logarithmic coordinates `(a, log b)` its right Haar measure is Lebesgue measure and right
multiplication by `(c, s)` is the shear `(a, u) ↦ (a + eᵘ c, u + log s)`. The boxes
`|a| ≤ exp (2 K)`, `|log b| ≤ K` form a right Følner sequence (`isFoelner_lsBox`): the log-scale
shift costs two strips of relative size `|log s| / K`, and the location shift `eᵘ c`, at most
`e^K |c|`, costs two strips of relative size `e^K |c| / exp (2 K)`. Hence the normalized right Haar
measures of the boxes are asymptotically right invariant (`isAsympRightInvariant_cond_lsBox`). This
is the sequence used in the Hunt–Stein theorem for location–scale families.

**Strong Følner windows.** The windows `C_m = {|a| ≤ m, |log b| ≤ m}` exhaust the group
(`eventually_mem_lsWindow`), the inner boxes `lsInner m k` satisfy `lsInner m k · C_m⁻¹ ⊆ lsBox k`
(`mul_inv_mem_lsBox`), and they fill out the Følner boxes (`tendsto_rightHaar_lsInner_div`). These
are used for the minimax property of the location–scale Pitman estimator.

**Compact groups.** On a compact group, the (inverted) Haar probability measure is right invariant,
so the constant sequence is asymptotically right invariant (`isAsympRightInvariant_haarProb`):
for compact groups the Hunt–Stein theorem needs no limiting argument.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology Pointwise symmDiff

namespace ProbabilityTheory.AmenabilityExamples

/-- Two intervals differ by a subset of the intervals between their corresponding endpoints. -/
private theorem Icc_symmDiff_Icc_subset {α : Type*} [LinearOrder α] {a b c d : α} :
    Icc a b ∆ Icc c d ⊆ uIcc a c ∪ uIcc b d := by
  rintro x (⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩) <;> rw [mem_Icc, not_and_or, not_le, not_le] at h
  · exact h.imp (fun h ↦ mem_uIcc_of_le h1 h.le) fun h ↦ mem_uIcc_of_ge h.le h2
  · exact h.imp (fun h ↦ mem_uIcc_of_ge h1 h.le) fun h ↦ mem_uIcc_of_le h.le h2

/-! ### Translations of the real line -/

/-- The interval `[-(k + 1), k + 1]`. -/
abbrev symmIcc (k : ℕ) : Set ℝ := Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)

theorem volume_symmIcc (k : ℕ) : volume (symmIcc k) = ENNReal.ofReal (2 * ((k : ℝ) + 1)) := by
  rw [Real.volume_Icc]
  ring_nf

private theorem volume_symmIcc_ne_zero (k : ℕ) : volume (symmIcc k) ≠ 0 := by
  rw [volume_symmIcc]; positivity

/-- Translating `[-r, r]` by `c` changes it by a subset of two intervals of length `|c|`. -/
theorem preimage_sub_symmIcc_symmDiff_subset (c : ℝ) (k : ℕ) :
    ((· - c) ⁻¹' symmIcc k) ∆ symmIcc k ⊆
      uIcc (-((k : ℝ) + 1)) (-((k : ℝ) + 1) + c) ∪ uIcc ((k : ℝ) + 1) ((k : ℝ) + 1 + c) := by
  rw [preimage_sub_const_Icc, symmDiff_comm]
  exact Icc_symmDiff_Icc_subset

/-- The symmetric intervals `[-(k + 1), k + 1]` are a Følner sequence for the right action of the
translation group `Multiplicative ℝ` on itself, with respect to `translationHaar`. -/
theorem isFoelner_Icc :
    IsFoelner (Multiplicative ℝ)ᵐᵒᵖ translationHaar atTop
      fun k ↦ Multiplicative.toAdd ⁻¹' symmIcc k where
  eventually_measurableSet := .of_forall fun _ ↦ measurable_toAdd measurableSet_Icc
  eventually_meas_ne_zero := .of_forall fun k ↦ by
    rw [translationHaar_preimage_toAdd]; exact volume_symmIcc_ne_zero k
  eventually_meas_ne_top := .of_forall fun _ ↦ by
    rw [translationHaar_preimage_toAdd]; exact measure_Icc_lt_top.ne
  tendsto_meas_smul_symmDiff g := by
    -- the right translate of `toAdd ⁻¹' S` by `g` is `toAdd ⁻¹' (S + c)`, `c = toAdd g`
    set c := (MulOpposite.unop g).toAdd
    have hg (S : Set ℝ) :
        g • Multiplicative.toAdd ⁻¹' S = Multiplicative.toAdd ⁻¹' ((· - c) ⁻¹' S) := by
      ext x
      simp [Set.mem_smul_set_iff_inv_smul_mem, MulOpposite.smul_eq_mul_unop, c, sub_eq_add_neg]
    simp_rw [hg, ← preimage_symmDiff, translationHaar_preimage_toAdd]
    -- the symmetric difference has measure at most `2 |c|`, while `volume (symmIcc k) → ∞`
    have hnum (k : ℕ) : volume (((· - c) ⁻¹' symmIcc k) ∆ symmIcc k) ≤
        ENNReal.ofReal |c| + ENNReal.ofReal |c| := by
      refine (measure_mono (preimage_sub_symmIcc_symmDiff_subset c k)).trans
        ((measure_union_le _ _).trans ?_)
      simp [Real.volume_interval]
    have hden : Tendsto (fun k ↦ volume (symmIcc k)) atTop (𝓝 ∞) := by
      simp_rw [volume_symmIcc]
      exact ENNReal.tendsto_ofReal_atTop.comp ((tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
    have hlim := ENNReal.Tendsto.const_div (a := ENNReal.ofReal |c| + ENNReal.ofReal |c|) hden
      (.inr (by simp))
    rw [ENNReal.div_top] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun k ↦ by gcongr; exact hnum k

/-- **The uniform distributions on `[-(k + 1), k + 1]` are asymptotically invariant** under
the translation group `Multiplicative ℝ`. -/
theorem isAsympRightInvariant_cond_Icc :
    IsAsympRightInvariant fun k ↦ translationHaar[|Multiplicative.toAdd ⁻¹' symmIcc k] :=
  isAsympRightInvariant_of_isFoelner isFoelner_Icc
    (fun k ↦ by rw [translationHaar_preimage_toAdd]; exact volume_symmIcc_ne_zero k)
    fun _ ↦ by rw [translationHaar_preimage_toAdd]; exact measure_Icc_lt_top.ne

/-- For `f` with values in `[0, 1]`, the uniform averages of `f (· * h)` and `f` over
`[-(k + 1), k + 1]` become indistinguishable. -/
example {f : Multiplicative ℝ → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ x, f x ≤ 1)
    (h : Multiplicative ℝ) :
    Tendsto (fun k ↦
      (∫⁻ g, f (g * h) ∂translationHaar[|Multiplicative.toAdd ⁻¹' symmIcc k]).toReal -
        (∫⁻ g, f g ∂translationHaar[|Multiplicative.toAdd ⁻¹' symmIcc k]).toReal) atTop (𝓝 0) :=
  isAsympRightInvariant_cond_Icc.tendsto_lintegral_comp_mul_right_sub hf h1 h

/-! ### Compact groups -/

section Compact

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- On a compact group, the constant sequence at the Haar probability measure (which is also
right invariant) is asymptotically right invariant. -/
theorem isAsympRightInvariant_haarProb :
    IsAsympRightInvariant fun _ : ℕ ↦ haarProb G :=
  isAsympRightInvariant_const _

end Compact

/-! ### The location–scale group -/

section LocScale

open LocScale

/-- The half-width `K = k + 1` of the log-scale range of the `k`-th Følner box. -/
abbrev boxK (k : ℕ) : ℝ := (k : ℝ) + 1

/-- The half-width `R = exp (2 K)` of the location range of the `k`-th Følner box. -/
abbrev boxR (k : ℕ) : ℝ := Real.exp (2 * boxK k)

/-- The `k`-th Følner box of the location–scale group, in logarithmic coordinates:
`|a| ≤ exp (2 K)` and `|log b| ≤ K`. The location range must grow much faster than the
log-scale range, because right multiplication by `(c, s)` shifts the location by `b c`. -/
def lsBox (k : ℕ) : Set LocScale :=
  logCoords ⁻¹' (Icc (-boxR k) (boxR k) ×ˢ Icc (-boxK k) (boxK k))

theorem rightHaar_lsBox (k : ℕ) :
    rightHaar (lsBox k) = ENNReal.ofReal (2 * boxR k) * ENNReal.ofReal (2 * boxK k) := by
  rw [rightHaar_apply, lsBox, Equiv.symm_preimage_preimage, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  ring_nf

theorem rightHaar_lsBox_ne_zero (k : ℕ) : rightHaar (lsBox k) ≠ 0 := by
  rw [rightHaar_lsBox]; positivity

theorem rightHaar_lsBox_ne_top (k : ℕ) : rightHaar (lsBox k) ≠ ∞ := by
  rw [rightHaar_lsBox]; finiteness

theorem measurableSet_lsBox (k : ℕ) : MeasurableSet (lsBox k) :=
  (measurableSet_Icc.prod measurableSet_Icc).preimage logCoordsMeasurableEquiv.measurable

private theorem tendsto_boxK : Tendsto boxK atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private theorem boxR_eq (k : ℕ) : boxR k = Real.exp (boxK k) * Real.exp (boxK k) := by
  rw [boxR, two_mul, Real.exp_add]

/-- A right translate of a Følner box differs from it, in logarithmic coordinates, by a subset of
two thin horizontal strips (from the shift `log s` of the log scale) and two thin vertical strips
(from the shift `b c` of the location). -/
theorem logCoords_symm_preimage_symmDiff_subset (g : LocScale) (k : ℕ) :
    logCoords.symm ⁻¹' ((MulOpposite.op g • lsBox k) ∆ lsBox k) ⊆
      Icc (-boxR k - Real.exp (boxK k) * |g.loc|) (boxR k + Real.exp (boxK k) * |g.loc|) ×ˢ
          (uIcc (-boxK k) (-boxK k + Real.log g.scale) ∪
            uIcc (boxK k) (boxK k + Real.log g.scale)) ∪
        (Icc (-boxR k - Real.exp (boxK k) * |g.loc|) (-boxR k + Real.exp (boxK k) * |g.loc|) ∪
          Icc (boxR k - Real.exp (boxK k) * |g.loc|) (boxR k + Real.exp (boxK k) * |g.loc|)) ×ˢ
          Icc (-boxK k) (boxK k) := by
  rintro ⟨a, u⟩ hp
  set K := boxK k
  set R := boxR k
  set t := Real.log g.scale
  set M := Real.exp K * |g.loc|
  set w := Real.exp u * (g.loc / g.scale)
  -- the translate is `{a ∈ [-R + w, R + w], u ∈ [-K + t, K + t]}`
  have hT : logCoords.symm (a, u) ∈ MulOpposite.op g • lsBox k ↔
      a ∈ Icc (-R + w) (R + w) ∧ u ∈ Icc (-K + t) (K + t) := by
    rw [Set.mem_smul_set_iff_inv_smul_mem, ← MulOpposite.op_inv, op_smul_eq_mul,
      logCoords_symm_mul]
    have h1 : a + Real.exp u * g⁻¹.loc = a - w := by
      change a + Real.exp u * (-g.loc / g.scale) = a - w
      ring
    have h2 : u + Real.log g⁻¹.scale = u - t := by
      change u + Real.log g.scale⁻¹ = u - t
      rw [Real.log_inv, sub_eq_add_neg]
    simp only [lsBox, mem_preimage, Equiv.apply_symm_apply, mem_prod, mem_Icc, h1, h2,
      le_sub_iff_add_le, sub_le_iff_le_add]
    exact Iff.rfl
  have hF : logCoords.symm (a, u) ∈ lsBox k ↔ a ∈ Icc (-R) R ∧ u ∈ Icc (-K) K := by
    simp only [lsBox, mem_preimage, Equiv.apply_symm_apply, mem_prod]
    exact Iff.rfl
  -- the location shift `w` is at most `M` while `u ≤ K + t`
  have hw (h : u ∈ Icc (-K + t) (K + t)) : -M ≤ w ∧ w ≤ M := by
    refine abs_le.1 ?_
    rw [show w = Real.exp (u - t) * g.loc by
      simp only [w, t, Real.exp_sub, Real.exp_log g.scale_pos]; ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [h.2])) (abs_nonneg _)
  have hM : 0 ≤ M := by positivity
  rw [mem_preimage, symmDiff_comm, mem_symmDiff, hT, hF] at hp
  by_cases hu : u ∈ Icc (-K) K ∧ u ∈ Icc (-K + t) (K + t)
  · -- a vertical strip, from the location shift
    have ha : a ∈ Icc (-R) R ∆ Icc (-R + w) (R + w) := by rw [mem_symmDiff]; tauto
    obtain ⟨hw1, hw2⟩ := hw hu.2
    refine Or.inr ⟨union_subset_union (uIcc_subset_Icc ?_ ?_) (uIcc_subset_Icc ?_ ?_)
      (Icc_symmDiff_Icc_subset ha), hu.1⟩ <;> constructor <;> linarith
  · -- a horizontal strip, from the log-scale shift
    refine Or.inl ⟨?_, Icc_symmDiff_Icc_subset (by rw [mem_symmDiff]; tauto)⟩
    rcases hp with ⟨⟨⟨ha1, ha2⟩, -⟩, -⟩ | ⟨⟨⟨ha1, ha2⟩, hu'⟩, -⟩
    · constructor <;> linarith
    · obtain ⟨hw1, hw2⟩ := hw hu'
      constructor <;> linarith

/-- **The location–scale group is amenable**: the boxes `|a| ≤ exp (2 K)`, `|log b| ≤ K`, in
logarithmic coordinates, are a Følner sequence for its right action on itself and the right Haar
measure. -/
theorem isFoelner_lsBox : IsFoelner LocScaleᵐᵒᵖ rightHaar atTop lsBox where
  eventually_measurableSet := Eventually.of_forall measurableSet_lsBox
  eventually_meas_ne_zero := Eventually.of_forall rightHaar_lsBox_ne_zero
  eventually_meas_ne_top := Eventually.of_forall rightHaar_lsBox_ne_top
  tendsto_meas_smul_symmDiff g := by
    obtain ⟨g⟩ := g
    set c := |g.loc|
    set t := |Real.log g.scale|
    -- the real bound `X k = t (1 + c exp (-K)) / K + 2 c exp (-K)` tends to `0`
    set X : ℕ → ℝ := fun k ↦
      t * (1 + c * Real.exp (-boxK k)) * (boxK k)⁻¹ + 2 * (c * Real.exp (-boxK k))
    have hX : Tendsto X atTop (𝓝 0) := by
      have he : Tendsto (fun k ↦ c * Real.exp (-boxK k)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_boxK).const_mul c
      simpa only [add_zero, mul_zero, Function.comp_apply] using
        (((he.const_add 1).const_mul t).mul (tendsto_inv_atTop_zero.comp tendsto_boxK)).add
        (he.const_mul 2)
    have hbound (k : ℕ) : rightHaar ((MulOpposite.op g • lsBox k) ∆ lsBox k) /
        rightHaar (lsBox k) ≤ ENNReal.ofReal (X k) := by
      have hRpos : 0 < boxR k := Real.exp_pos _
      have hM : 0 ≤ Real.exp (boxK k) * |g.loc| := by positivity
      have hK0 : 0 < boxK k := by positivity
      rw [rightHaar_lsBox, ← ENNReal.ofReal_mul (by positivity), rightHaar_apply]
      refine ENNReal.div_le_of_le_mul ((measure_mono
        (logCoords_symm_preimage_symmDiff_subset g k)).trans ((measure_union_le _ _).trans ?_))
      rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
      refine (add_le_add (mul_le_mul' le_rfl (measure_union_le _ _))
        (mul_le_mul' (measure_union_le _ _) le_rfl)).trans (le_of_eq ?_)
      simp only [Real.volume_Icc, Real.volume_interval, add_sub_cancel_left]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
        ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity))
          (mul_nonneg (by linarith) (by linarith)),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [X, t, c, Real.exp_neg, boxR_eq]
      field_simp
      ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hX) (fun _ ↦ bot_le) hbound

/-- **The normalized right Haar measures of the boxes are asymptotically right invariant** on the
location–scale group. -/
theorem isAsympRightInvariant_cond_lsBox :
    IsAsympRightInvariant fun k ↦ rightHaar[|lsBox k] :=
  isAsympRightInvariant_of_isFoelner isFoelner_lsBox rightHaar_lsBox_ne_zero rightHaar_lsBox_ne_top

/-! #### Strong Følner windows -/

/-- The window `C_m = {|a| ≤ m, |log b| ≤ m}` of the location–scale group. The windows increase to
the whole group. -/
def lsWindow (m : ℕ) : Set LocScale := logCoords ⁻¹' (Icc (-(m : ℝ)) m ×ˢ Icc (-(m : ℝ)) m)

/-- The inner box `|a| ≤ R - m e^K`, `|log b| ≤ K - m` of the `k`-th Følner box: its right
translates by `C_m⁻¹` stay inside the Følner box. -/
def lsInner (m k : ℕ) : Set LocScale :=
  logCoords ⁻¹' (Icc (-(boxR k - m * Real.exp (boxK k))) (boxR k - m * Real.exp (boxK k)) ×ˢ
    Icc (-(boxK k - m)) (boxK k - m))

theorem measurableSet_lsWindow (m : ℕ) : MeasurableSet (lsWindow m) :=
  (measurableSet_Icc.prod measurableSet_Icc).preimage logCoordsMeasurableEquiv.measurable

theorem measurableSet_lsInner (m k : ℕ) : MeasurableSet (lsInner m k) :=
  (measurableSet_Icc.prod measurableSet_Icc).preimage logCoordsMeasurableEquiv.measurable

/-- Every element lies in the windows `C_m` for `m` large. -/
theorem eventually_mem_lsWindow (g : LocScale) : ∀ᶠ m : ℕ in atTop, g ∈ lsWindow m := by
  filter_upwards [eventually_ge_atTop ⌈max |g.loc| |Real.log g.scale|⌉₊] with m hm
  have h := (Nat.le_ceil _).trans (Nat.cast_le.2 hm)
  simp only [lsWindow, mem_preimage, logCoords_apply, mem_prod, mem_Icc]
  exact ⟨abs_le.1 ((le_max_left _ _).trans h), abs_le.1 ((le_max_right _ _).trans h)⟩

/-- The right translates of the inner box by `C_m⁻¹` lie in the Følner box. -/
theorem mul_inv_mem_lsBox {m k : ℕ} {h c : LocScale} (hh : h ∈ lsInner m k)
    (hc : c ∈ lsWindow m) : h * c⁻¹ ∈ lsBox k := by
  simp only [lsInner, lsWindow, mem_preimage, logCoords_apply, mem_prod, mem_Icc] at hh hc
  obtain ⟨⟨ha1, ha2⟩, hu1, hu2⟩ := hh
  obtain ⟨⟨hc1, hc2⟩, hv1, hv2⟩ := hc
  have hcs := c.scale_pos
  have hhs := h.scale_pos
  have hscale : (h * c⁻¹).scale = h.scale / c.scale := by
    simp [mul_scale, inv_scale, div_eq_mul_inv]
  have hloc : (h * c⁻¹).loc = h.loc - h.scale / c.scale * c.loc := by
    simp [mul_loc, inv_loc]; ring
  have hlog : Real.log (h.scale / c.scale) = Real.log h.scale - Real.log c.scale :=
    Real.log_div hhs.ne' hcs.ne'
  -- the location shift is at most `m e^K`
  have hshift : |h.scale / c.scale * c.loc| ≤ m * Real.exp (boxK k) := by
    rw [abs_mul, abs_of_pos (div_pos hhs hcs), mul_comm]
    refine mul_le_mul (abs_le.2 ⟨by linarith, hc2⟩) ?_ (by positivity) (by positivity)
    rw [← Real.exp_log (div_pos hhs hcs), hlog]
    exact Real.exp_le_exp.2 (by linarith)
  simp only [lsBox, mem_preimage, logCoords_apply, mem_prod, mem_Icc, hscale, hloc, hlog]
  obtain ⟨hs1, hs2⟩ := abs_le.1 hshift
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem rightHaar_lsInner (m k : ℕ) :
    rightHaar (lsInner m k) = ENNReal.ofReal (2 * (boxR k - m * Real.exp (boxK k))) *
      ENNReal.ofReal (2 * (boxK k - m)) := by
  rw [rightHaar_apply, lsInner, Equiv.symm_preimage_preimage, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  ring_nf

/-- **The location–scale group satisfies the strong Følner condition**: the inner boxes fill out
the Følner boxes, `ρ_R(inner box) / ρ_R(box) → 1`. -/
theorem tendsto_rightHaar_lsInner_div (m : ℕ) :
    Tendsto (fun k ↦ rightHaar (lsInner m k) / rightHaar (lsBox k)) atTop (𝓝 1) := by
  -- the real ratio `(1 - m e^(-K)) (1 - m / K)` tends to `1`
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_boxK).const_mul (m : ℝ)
  have hi := (tendsto_inv_atTop_zero.comp tendsto_boxK).const_mul (m : ℝ)
  have hX := ENNReal.tendsto_ofReal ((he.const_sub 1).mul (hi.const_sub 1))
  simp only [mul_zero, sub_zero, mul_one, ENNReal.ofReal_one, Function.comp_apply] at hX
  refine hX.congr' ?_
  -- eventually the location half-width `R - m e^K` of the inner box is nonnegative
  filter_upwards [(Real.tendsto_exp_atTop.comp tendsto_boxK).eventually_ge_atTop (m : ℝ)]
    with k hkE
  rw [rightHaar_lsInner, rightHaar_lsBox,
    ← ENNReal.ofReal_mul (mul_nonneg two_pos.le (sub_nonneg.2 ((boxR_eq k) ▸
      mul_le_mul_of_nonneg_right hkE (Real.exp_pos _).le))),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  rw [boxR_eq, Real.exp_neg]
  field_simp

end LocScale

end ProbabilityTheory.AmenabilityExamples
