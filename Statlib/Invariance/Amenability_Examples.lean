/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.Amenability
public import Statlib.Invariance.RelativeInvariance

/-!
# Examples: asymptotically right invariant sequences

**Translations of the real line.** The symmetric intervals `[-(k + 1), k + 1]` form a Følner
sequence for `ℝ` acting on itself by translation (`isAddFoelner_Icc`): translating by `c` changes
the interval by a set of length at most `2 |c|`, while its length `2 (k + 1)` tends to infinity.
Hence the uniform distributions on these intervals are asymptotically invariant
(`isAddAsympRightInvariant_cond_Icc`). This is the sequence used in the Hunt–Stein theorem for
location families.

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

end ProbabilityTheory.AmenabilityExamples
