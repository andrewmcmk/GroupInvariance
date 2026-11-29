/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.OrbitDecomposition
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Basic.Real.Sign

/-!
# Examples: symmetric and rotation-invariant distributions

**Sign symmetry.** The group `{±1} = ℤˣ` acts on `ℝ`; a distribution is invariant if and only if it
is symmetric about `0`. For a symmetric `X`:
* `X =ᵈ ε |X|` with `ε` uniform on `{±1}` and independent of `|X|` (`eq_map_smul_abs`);
* if `P {0} = 0`, the sign of `X` is uniform on `{±1}` and independent of `|X|`
  (`map_sign_prod_abs`), and the uniform distribution gives mass `1/2` to `+1`
  (`orbitKernel_units_int_one`).

**Rotations of the plane.** The circle group acts on `ℂ` by multiplication. For a
rotation-invariant `Z` with `P {0} = 0`, the direction `Z / |Z|` is uniformly distributed on the
unit circle and independent of the radius `|Z|` (`map_direction_prod_norm`). This is the
two-dimensional case of the argument for spheres and Stiefel manifolds.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace ProbabilityTheory.OrbitDecompositionExamples

/-! ### Sign symmetry -/

instance : DiscreteMeasurableSpace ℤˣ :=
  ⟨fun s ↦ ⟨Units.val '' s, MeasurableSet.of_discrete, Units.val_injective.preimage_image s⟩⟩

instance : BorelSpace ℤˣ :=
  ⟨MeasurableSpace.ext fun s ↦ by
    rw [borel_eq_top_of_discrete]
    exact ⟨fun _ ↦ MeasurableSpace.measurableSet_top, fun _ ↦ MeasurableSet.of_discrete⟩⟩

instance : MeasurableSMul₂ ℤˣ ℝ :=
  ⟨measurable_from_prod_countable_right fun u ↦ measurable_const_smul (u : ℤˣ)⟩

theorem units_int_smul (u : ℤˣ) (x : ℝ) : u • x = (u : ℤ) * x := by
  rw [Units.smul_def, zsmul_eq_mul]

theorem abs_mem_orbit (x : ℝ) : |x| ∈ MulAction.orbit ℤˣ x := by
  rcases le_total 0 x with hx | hx
  · exact MulAction.mem_orbit_iff.2 ⟨1, by rw [one_smul, abs_of_nonneg hx]⟩
  · exact MulAction.mem_orbit_iff.2 ⟨-1, by rw [units_int_smul, abs_of_nonpos hx]; simp⟩

/-- **A symmetric distribution is a random sign times its absolute value**: `X =ᵈ ε |X|`, with `ε`
uniform on `{±1}` and independent of `|X|`. -/
theorem eq_map_smul_abs (P : Measure ℝ) [SFinite P] [SMulInvariantMeasure ℤˣ ℝ P] :
    P = ((haarProb ℤˣ).prod (P.map fun x ↦ |x|)).map (fun p ↦ p.1 • p.2) :=
  eq_map_prod_haarProb ℤˣ P continuous_abs.measurable measurable_id abs_mem_orbit

/-- The Haar probability of `{±1}` gives mass `1/2` to each point. -/
theorem haarProb_units_int_one : haarProb ℤˣ {1} = 2⁻¹ := by
  have h1 : haarProb ℤˣ {-1} = haarProb ℤˣ {1} := by
    rw [show ({-1} : Set ℤˣ) = (fun u ↦ -1 * u) ⁻¹' {1} by ext u; simp [neg_mul],
      measure_preimage_mul]
  have h2 : haarProb ℤˣ {1} + haarProb ℤˣ {-1} = 1 := by
    rw [← measure_union (by simp) (measurableSet_singleton _),
      show ({1} ∪ {-1} : Set ℤˣ) = Set.univ by
        ext u; rcases Int.units_eq_one_or u with h | h <;> simp [h], measure_univ]
  rw [h1, ← two_mul] at h2
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at h2)

/-- The uniform distribution on the orbit `{±1}` of `1` gives mass `1/2` to `+1`. -/
theorem orbitKernel_units_int_one : orbitKernel ℤˣ (1 : ℝ) {1} = 2⁻¹ := by
  rw [orbitKernel_apply, map_apply (measurable_smul_const _) (measurableSet_singleton _),
    show ((fun u : ℤˣ ↦ u • (1 : ℝ)) ⁻¹' {1}) = {1} by
      ext u; rcases Int.units_eq_one_or u with h | h <;> norm_num [h, units_int_smul],
    haarProb_units_int_one]

theorem measurable_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem sign_smul (u : ℤˣ) (x : ℝ) : Real.sign (u • x) = u • Real.sign x := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, Real.sign_neg]

theorem sign_mem_orbit {x : ℝ} (hx : x ≠ 0) : Real.sign x ∈ MulAction.orbit ℤˣ (1 : ℝ) := by
  rcases hx.lt_or_gt with h | h
  · exact MulAction.mem_orbit_iff.2 ⟨-1, by rw [Real.sign_of_neg h, units_int_smul]; simp⟩
  · exact MulAction.mem_orbit_iff.2 ⟨1, by rw [Real.sign_of_pos h, one_smul]⟩

/-- **The sign of a symmetric random variable is uniform on `{±1}` and independent of its absolute
value**, if `X ≠ 0` almost surely. -/
theorem map_sign_prod_abs (P : Measure ℝ) [IsProbabilityMeasure P] [SMulInvariantMeasure ℤˣ ℝ P]
    (h0 : P {0} = 0) :
    P.map (fun x ↦ (Real.sign x, |x|)) = (orbitKernel ℤˣ (1 : ℝ)).prod (P.map fun x ↦ |x|) := by
  refine map_prod_eq_of_ae_mem_orbit ℤˣ P measurable_sign sign_smul ?_ continuous_abs.measurable
    fun u x ↦ ?_
  · filter_upwards [compl_mem_ae_iff.2 h0] with x hx
    exact sign_mem_orbit hx
  · rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-! ### Rotations of the plane -/

/-- The circle group carries its Borel σ-algebra. -/
instance instMeasurableSpaceCircle : MeasurableSpace Circle := borel Circle

instance : BorelSpace Circle := ⟨rfl⟩

theorem norm_circle_smul (u : Circle) (z : ℂ) : ‖u • z‖ = ‖z‖ := by
  rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]

/-- The direction `z / |z|` of a complex number (and `0` at `0`). -/
def direction (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem direction_smul (u : Circle) (z : ℂ) : direction (u • z) = u • direction z := by
  rw [direction, direction, norm_circle_smul, Circle.smul_def, smul_eq_mul, Circle.smul_def,
    smul_eq_mul, mul_div_assoc]

theorem direction_mem_orbit {z : ℂ} (hz : z ≠ 0) :
    direction z ∈ MulAction.orbit Circle (1 : ℂ) := by
  have hn : ‖direction z‖ = 1 := by
    rw [direction, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.2 hz)]
  exact MulAction.mem_orbit_iff.2
    ⟨(⟨direction z, by simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hn⟩ : Circle),
      mul_one (direction z)⟩

/-- **The direction of a rotation-invariant random vector in the plane is uniformly distributed
on the unit circle, and independent of its length**, if `Z ≠ 0` almost surely. -/
theorem map_direction_prod_norm (P : Measure ℂ) [IsProbabilityMeasure P]
    [SMulInvariantMeasure Circle ℂ P] (h0 : P {0} = 0) :
    P.map (fun z ↦ (direction z, ‖z‖)) = (orbitKernel Circle (1 : ℂ)).prod (P.map fun z ↦ ‖z‖) := by
  refine map_prod_eq_of_ae_mem_orbit Circle P (by unfold direction; fun_prop) direction_smul ?_
    measurable_norm norm_circle_smul
  filter_upwards [compl_mem_ae_iff.2 h0] with z hz
  exact direction_mem_orbit hz

end ProbabilityTheory.OrbitDecompositionExamples
