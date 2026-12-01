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
sequence for `ℝ` acting on itself by translation (`isAddFoelner_Icc`): translating by `c` changes
the interval by a set of length at most `2 |c|`, while its length `2 (k + 1)` tends to infinity.
Hence the uniform distributions on these intervals are asymptotically invariant
(`isAddAsympRightInvariant_cond_Icc`). This is the sequence used in the Hunt–Stein theorem for
location families.

**The location–scale group.** The affine group `x ↦ a + b x` is amenable but not unimodular. In
logarithmic coordinates `(a, log b)` its right Haar measure is Lebesgue measure and right
multiplication by `(c, s)` is the shear `(a, u) ↦ (a + eᵘ c, u + log s)`. The boxes
`|a| ≤ exp (2 K)`, `|log b| ≤ K` form a right Følner sequence (`isFoelner_lsBox`): the log-scale
shift costs two strips of relative size `|log s| / K`, and the location shift `eᵘ c`, at most
`e^K |c|`, costs two strips of relative size `e^K |c| / exp (2 K)`. Hence the normalized right Haar
measures of the boxes are asymptotically right invariant (`isAsympRightInvariant_cond_lsBox`). This
is the sequence used in the Hunt–Stein theorem for location–scale families.

**Compact groups.** On a compact group, the (inverted) Haar probability measure is right invariant,
so the constant sequence is asymptotically right invariant (`isAsympRightInvariant_haarProb_inv`):
for compact groups the Hunt–Stein theorem needs no limiting argument.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology Pointwise symmDiff

namespace ProbabilityTheory.AmenabilityExamples

/-! ### Translations of the real line -/

/-- The interval `[-(k + 1), k + 1]`. -/
abbrev symmIcc (k : ℕ) : Set ℝ := Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)

theorem volume_symmIcc (k : ℕ) : volume (symmIcc k) = ENNReal.ofReal (2 * ((k : ℝ) + 1)) := by
  rw [Real.volume_Icc]
  ring_nf

/-- Translating `[-r, r]` by `c` changes it by a subset of two intervals of length `|c|`. -/
theorem vadd_symmIcc_symmDiff_subset (c : ℝ) (k : ℕ) :
    (AddOpposite.op c +ᵥ symmIcc k) ∆ symmIcc k ⊆
      uIcc (-((k : ℝ) + 1)) (-((k : ℝ) + 1) + c) ∪ uIcc ((k : ℝ) + 1) ((k : ℝ) + 1 + c) := by
  intro x hx
  have hmem (y : ℝ) : y ∈ AddOpposite.op c +ᵥ symmIcc k ↔ y - c ∈ symmIcc k := by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, ← AddOpposite.op_neg, op_vadd_eq_add,
      sub_eq_add_neg]
  rcases hx with ⟨hA, hF⟩ | ⟨hF, hA⟩
  · rw [hmem, mem_Icc] at hA
    rw [mem_Icc, not_and_or, not_le, not_le] at hF
    rcases hF with h | h
    · exact Or.inl (mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))
    · exact Or.inr (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩))
  · rw [hmem, mem_Icc, not_and_or, not_le, not_le] at hA
    rw [mem_Icc] at hF
    rcases hA with h | h
    · exact Or.inl (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩))
    · exact Or.inr (mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))

/-- The symmetric intervals `[-(k + 1), k + 1]` are a Følner sequence for translations of `ℝ`. -/
theorem isAddFoelner_Icc : IsAddFoelner ℝᵃᵒᵖ (volume : Measure ℝ) atTop symmIcc where
  eventually_measurableSet := Eventually.of_forall fun _ ↦ measurableSet_Icc
  eventually_meas_ne_zero := Eventually.of_forall fun k ↦ by
    rw [volume_symmIcc, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  eventually_meas_ne_top := Eventually.of_forall fun k ↦ by
    rw [volume_symmIcc]; exact ENNReal.ofReal_ne_top
  tendsto_meas_vadd_symmDiff g := by
    obtain ⟨c⟩ := g
    have hbound (k : ℕ) : volume ((AddOpposite.op c +ᵥ symmIcc k) ∆ symmIcc k) / volume (symmIcc k)
        ≤ ENNReal.ofReal (|c| * (1 / ((k : ℝ) + 1))) := by
      have hk : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
      calc _ ≤ (ENNReal.ofReal |c| + ENNReal.ofReal |c|) / ENNReal.ofReal (2 * ((k : ℝ) + 1)) := by
            rw [volume_symmIcc]
            gcongr
            refine (measure_mono (vadd_symmIcc_symmDiff_subset c k)).trans
              ((measure_union_le _ _).trans ?_)
            rw [Real.volume_interval, Real.volume_interval]
            simp
        _ = ENNReal.ofReal (|c| * (1 / ((k : ℝ) + 1))) := by
            rw [← ENNReal.ofReal_add (abs_nonneg c) (abs_nonneg c),
              ← ENNReal.ofReal_div_of_pos hk]
            congr 1
            field_simp
            ring
    have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (|c| * (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |c|)
      rw [mul_zero] at this
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      hbound

/-- **The uniform distributions on `[-(k + 1), k + 1]` are asymptotically invariant** under
translations of `ℝ`. -/
theorem isAddAsympRightInvariant_cond_Icc :
    IsAddAsympRightInvariant fun k ↦ (volume : Measure ℝ)[|symmIcc k] :=
  isAddAsympRightInvariant_of_isAddFoelner isAddFoelner_Icc
    (fun k ↦ by rw [volume_symmIcc, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)
    (fun k ↦ by rw [volume_symmIcc]; exact ENNReal.ofReal_ne_top)

/-- For `f` with values in `[0, 1]`, the uniform averages of `f (· + c)` and `f` over
`[-(k + 1), k + 1]` become indistinguishable. -/
example {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ x, f x ≤ 1) (c : ℝ) :
    Tendsto (fun k ↦ (∫⁻ x, f (x + c) ∂volume[|symmIcc k]).toReal -
      (∫⁻ x, f x ∂volume[|symmIcc k]).toReal) atTop (𝓝 0) :=
  isAddAsympRightInvariant_cond_Icc.tendsto_lintegral_comp_add_right_sub hf h1 c

/-! ### Compact groups -/

section Compact

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- On a compact group, the constant sequence at the inverted Haar probability measure is
asymptotically right invariant. -/
theorem isAsympRightInvariant_haarProb_inv :
    IsAsympRightInvariant fun _ : ℕ ↦ (haarProb G).inv := by
  have : IsProbabilityMeasure (haarProb G).inv := by unfold Measure.inv; infer_instance
  exact isAsympRightInvariant_const _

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

theorem rightHaar_apply (S : Set LocScale) : rightHaar S = volume (logCoords.symm ⁻¹' S) := by
  rw [rightHaar, MeasurableEquiv.map_apply, coe_logCoordsMeasurableEquiv_symm]

theorem rightHaar_lsBox (k : ℕ) :
    rightHaar (lsBox k) = ENNReal.ofReal (2 * boxR k) * ENNReal.ofReal (2 * boxK k) := by
  rw [rightHaar_apply, lsBox, Equiv.symm_preimage_preimage, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  ring_nf

theorem rightHaar_lsBox_ne_zero (k : ℕ) : rightHaar (lsBox k) ≠ 0 := by
  rw [rightHaar_lsBox]
  exact mul_ne_zero (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)
    (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)

theorem rightHaar_lsBox_ne_top (k : ℕ) : rightHaar (lsBox k) ≠ ∞ := by
  rw [rightHaar_lsBox]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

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
  have hs : g.scale = Real.exp t := (Real.exp_log g.scale_pos).symm
  -- membership in the translate: `|a - w| ≤ R` and `|u - t| ≤ K`
  have hT : logCoords.symm (a, u) ∈ MulOpposite.op g • lsBox k ↔
      (-R ≤ a - w ∧ a - w ≤ R) ∧ (-K ≤ u - t ∧ u - t ≤ K) := by
    rw [Set.mem_smul_set_iff_inv_smul_mem, ← MulOpposite.op_inv, op_smul_eq_mul,
      logCoords_symm_mul]
    simp only [lsBox, mem_preimage, Equiv.apply_symm_apply, mem_prod, mem_Icc]
    have h1 : a + Real.exp u * g⁻¹.loc = a - w := by
      change a + Real.exp u * (-g.loc / g.scale) = a - w
      simp only [w]; ring
    have h2 : u + Real.log g⁻¹.scale = u - t := by
      change u + Real.log g.scale⁻¹ = u - t
      rw [Real.log_inv]; ring
    rw [h1, h2]
  have hF : logCoords.symm (a, u) ∈ lsBox k ↔ (-R ≤ a ∧ a ≤ R) ∧ (-K ≤ u ∧ u ≤ K) := by
    simp only [lsBox, mem_preimage, Equiv.apply_symm_apply, mem_prod, mem_Icc]
    exact Iff.rfl
  -- the location shift is at most `M` while `|u - t| ≤ K`
  have hw (h : u - t ≤ K) : -M ≤ w ∧ w ≤ M := by
    have hw' : w = Real.exp (u - t) * g.loc := by
      simp only [w, hs, Real.exp_sub]; ring
    have habs : |w| ≤ M := by
      rw [hw', abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) (abs_nonneg _)
    exact abs_le.1 habs
  have hM : 0 ≤ M := by positivity
  simp only [mem_preimage, mem_symmDiff] at hp
  rw [hT, hF] at hp
  simp only [mem_union, mem_prod, mem_Icc, mem_uIcc]
  rcases hp with ⟨⟨⟨ha1, ha2⟩, hu1, hu2⟩, hnot⟩ | ⟨⟨⟨ha1, ha2⟩, hu1, hu2⟩, hnot⟩
  · obtain ⟨hw1, hw2⟩ := hw hu2
    by_cases hu : -K ≤ u ∧ u ≤ K
    · right
      refine ⟨?_, hu⟩
      have : ¬(-R ≤ a ∧ a ≤ R) := fun h ↦ hnot ⟨h, hu⟩
      rw [not_and_or, not_le, not_le] at this
      rcases this with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    · left
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [not_and_or, not_le, not_le] at hu
      rcases hu with h | h
      · left
        rcases le_total t 0 with ht | ht
        · right; constructor <;> linarith
        · exact absurd h (by linarith)
      · right
        rcases le_total t 0 with ht | ht
        · exact absurd h (by linarith)
        · left; constructor <;> linarith
  · by_cases hut : -K ≤ u - t ∧ u - t ≤ K
    · obtain ⟨hw1, hw2⟩ := hw hut.2
      right
      refine ⟨?_, hu1, hu2⟩
      have : ¬(-R ≤ a - w ∧ a - w ≤ R) := fun h ↦ hnot ⟨h, hut⟩
      rw [not_and_or, not_le, not_le] at this
      rcases this with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    · left
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [not_and_or, not_le, not_le] at hut
      rcases hut with h | h
      · left
        rcases le_total t 0 with ht | ht
        · exact absurd h (by linarith)
        · left; constructor <;> linarith
      · right
        rcases le_total t 0 with ht | ht
        · right; constructor <;> linarith
        · exact absurd h (by linarith)

/-- **The location–scale group is amenable**: the boxes `|a| ≤ exp (2 K)`, `|log b| ≤ K`, in
logarithmic coordinates, are a Følner sequence for its right action on itself and the right Haar
measure. -/
theorem isFoelner_lsBox : IsFoelner LocScaleᵐᵒᵖ rightHaar atTop lsBox where
  eventually_measurableSet := Eventually.of_forall fun k ↦
    (measurableSet_Icc.prod measurableSet_Icc).preimage logCoordsMeasurableEquiv.measurable
  eventually_meas_ne_zero := Eventually.of_forall rightHaar_lsBox_ne_zero
  eventually_meas_ne_top := Eventually.of_forall rightHaar_lsBox_ne_top
  tendsto_meas_smul_symmDiff g := by
    obtain ⟨g⟩ := g
    set c := |g.loc|
    set t := |Real.log g.scale|
    -- the real bound `X k = t (1 + c exp (-K)) / K + 2 c exp (-K)` tends to `0`
    set X : ℕ → ℝ := fun k ↦
      t * (1 + c * Real.exp (-boxK k)) * (boxK k)⁻¹ + 2 * (c * Real.exp (-boxK k))
    have hK : Tendsto boxK atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hX : Tendsto X atTop (𝓝 0) := by
      have he : Tendsto (fun k ↦ c * Real.exp (-boxK k)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hK).const_mul c
      have hi : Tendsto (fun k ↦ (boxK k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hK
      have h := (((tendsto_const_nhds (x := t)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add he)).mul hi).add (he.const_mul 2)
      rw [show (0 : ℝ) = t * (1 + 0) * 0 + 2 * 0 by ring]
      exact h
    have hbound (k : ℕ) : rightHaar ((MulOpposite.op g • lsBox k) ∆ lsBox k) /
        rightHaar (lsBox k) ≤ ENNReal.ofReal (X k) := by
      have hKpos : 0 < boxK k := by positivity
      have hRpos : 0 < boxR k := Real.exp_pos _
      set M := Real.exp (boxK k) * c
      have hM : 0 ≤ M := by positivity
      have hnum : rightHaar ((MulOpposite.op g • lsBox k) ∆ lsBox k) ≤
          ENNReal.ofReal (2 * (boxR k + M) * (2 * t) + 4 * M * (2 * boxK k)) := by
        rw [rightHaar_apply]
        refine (measure_mono (logCoords_symm_preimage_symmDiff_subset g k)).trans
          ((measure_union_le _ _).trans ?_)
        rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
        refine (add_le_add (mul_le_mul' le_rfl (measure_union_le _ _))
          (mul_le_mul' (measure_union_le _ _) le_rfl)).trans (le_of_eq ?_)
        have e1 : volume (Icc (-boxR k - Real.exp (boxK k) * |g.loc|)
            (boxR k + Real.exp (boxK k) * |g.loc|)) = ENNReal.ofReal (2 * (boxR k + M)) := by
          rw [Real.volume_Icc]; congr 1; simp only [M, c]; ring
        have e2 : volume (uIcc (-boxK k) (-boxK k + Real.log g.scale)) = ENNReal.ofReal t := by
          rw [Real.volume_interval]; congr 1; simp only [t]; ring_nf
        have e3 : volume (uIcc (boxK k) (boxK k + Real.log g.scale)) = ENNReal.ofReal t := by
          rw [Real.volume_interval]; congr 1; simp only [t]; ring_nf
        have e4 : volume (Icc (-boxR k - Real.exp (boxK k) * |g.loc|)
            (-boxR k + Real.exp (boxK k) * |g.loc|)) = ENNReal.ofReal (2 * M) := by
          rw [Real.volume_Icc]; congr 1; simp only [M, c]; ring
        have e5 : volume (Icc (boxR k - Real.exp (boxK k) * |g.loc|)
            (boxR k + Real.exp (boxK k) * |g.loc|)) = ENNReal.ofReal (2 * M) := by
          rw [Real.volume_Icc]; congr 1; simp only [M, c]; ring
        have e6 : volume (Icc (-boxK k) (boxK k)) = ENNReal.ofReal (2 * boxK k) := by
          rw [Real.volume_Icc]; congr 1; ring
        have ht : 0 ≤ t := abs_nonneg _
        rw [e1, e2, e3, e4, e5, e6, ← ENNReal.ofReal_add ht ht,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      have hden : rightHaar (lsBox k) = ENNReal.ofReal (2 * boxR k * (2 * boxK k)) := by
        rw [rightHaar_lsBox, ← ENNReal.ofReal_mul (by positivity)]
      rw [hden]
      refine ENNReal.div_le_of_le_mul (hnum.trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_mul (by
        simp only [X]; positivity)]
      congr 1
      have hMR : M / boxR k = c * Real.exp (-boxK k) := by
        simp only [M, boxR]
        rw [div_eq_iff (Real.exp_pos _).ne', mul_assoc, ← Real.exp_add,
          show -boxK k + 2 * boxK k = boxK k by ring]
        ring
      simp only [X]
      rw [← hMR]
      field_simp
      ring
    have hlim : Tendsto (fun k ↦ ENNReal.ofReal (X k)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hX
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      hbound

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

theorem measurableSet_lsBox (k : ℕ) : MeasurableSet (lsBox k) :=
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
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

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
  have hK : Tendsto boxK atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  -- the real ratio `(1 - m e^(-K)) (1 - m / K)` tends to `1`
  have hX : Tendsto (fun k ↦ (1 - m * Real.exp (-boxK k)) * (1 - m * (boxK k)⁻¹)) atTop
      (𝓝 1) := by
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hK).const_mul (m : ℝ)
    have hi := (tendsto_inv_atTop_zero.comp hK).const_mul (m : ℝ)
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub he).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hi)
    simpa using h
  have h' := (ENNReal.continuous_ofReal.tendsto 1).comp hX
  rw [ENNReal.ofReal_one] at h'
  refine h'.congr' ?_
  -- eventually both half-widths of the inner box are nonnegative
  have hev : ∀ᶠ k : ℕ in atTop, (m : ℝ) ≤ boxK k := hK.eventually_ge_atTop _
  have hev2 : ∀ᶠ k : ℕ in atTop, (m : ℝ) * Real.exp (-boxK k) ≤ 1 := by
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hK).const_mul (m : ℝ)
    rw [mul_zero] at he
    exact he.eventually_le_const one_pos
  filter_upwards [hev, hev2] with k hk hk2
  have hKpos : 0 < boxK k := by positivity
  have hRpos : 0 < boxR k := Real.exp_pos _
  have hRK : boxR k = Real.exp (boxK k) * Real.exp (boxK k) := by
    simp only [boxR, two_mul, Real.exp_add]
  have hexp : Real.exp (-boxK k) * Real.exp (boxK k) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [Function.comp_apply]
  rw [rightHaar_lsInner, rightHaar_lsBox,
    ← ENNReal.ofReal_mul (by nlinarith [Real.exp_pos (boxK k)]),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  rw [hRK]
  field_simp
  have : (m : ℝ) * Real.exp (-boxK k) * Real.exp (boxK k) = m := by
    rw [mul_assoc, hexp, mul_one]
  nlinarith [this]

end LocScale

end ProbabilityTheory.AmenabilityExamples
