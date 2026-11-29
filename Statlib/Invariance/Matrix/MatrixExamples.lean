/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.Matrix.OrthogonalGroup

/-!
# Multivariate examples: uniform distributions on spheres (fork-only)

Following Eaton (*Multivariate Statistics*, Chapters 6–7), uniform distributions on homogeneous
spaces of `O(n)` are obtained from an invariant distribution and an equivariant map, with no
explicit formula for the uniform measure: if `X` has an `O(n)`-invariant distribution and `h` is
equivariant with `h X` almost surely in one orbit, then `h X` is uniform on that orbit and
independent of every invariant statistic (`map_prod_eq_of_ae_mem_orbit`).

* **The sphere.** For `X ∼ N(0, Iₙ)`, the direction `X / ‖X‖` is uniformly distributed on the unit
  sphere and independent of `‖X‖` (`map_direction_prod_norm`).
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace ProbabilityTheory.OrthogonalGroup

variable {n : ℕ}

/-! ### The uniform distribution on the sphere -/

/-- The direction `x / ‖x‖` of a vector (and `0` at `0`). -/
def direction (x : E n) : E n := ‖x‖⁻¹ • x

theorem direction_smul (Q : O n) (x : E n) : direction (Q • x) = Q • direction x := by
  rw [direction, direction, norm_smul, smul_def, smul_def, map_smul]

theorem norm_direction {x : E n} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, _root_.norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem direction_mem_orbit [NeZero n] {x : E n} (hx : x ≠ 0) :
    direction x ∈ MulAction.orbit (O n) (stdVec 0) := by
  have hp : 1 ≤ n := NeZero.one_le
  have hv : Orthonormal ℝ (fun _ : Fin 1 ↦ direction x) := by
    refine ⟨fun _ ↦ norm_direction hx, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨Q, hQ⟩ := exists_smul_frame_eq hp hv
  refine MulAction.mem_orbit_iff.2 ⟨Q, ?_⟩
  have h0 : Fin.castLE hp (0 : Fin 1) = 0 := Fin.ext rfl
  simpa [h0] using hQ 0

/-- **The direction of a standard Gaussian vector is uniformly distributed on the unit sphere and
independent of its length.** -/
theorem map_direction_prod_norm [NeZero n] :
    (stdGaussian (E n)).map (fun x ↦ (direction x, ‖x‖)) =
      (orbitKernel (O n) (stdVec 0)).prod ((stdGaussian (E n)).map fun x ↦ ‖x‖) := by
  refine map_prod_eq_of_ae_mem_orbit (O n) _ (by unfold direction; fun_prop) direction_smul ?_
    measurable_norm norm_smul
  filter_upwards [compl_mem_ae_iff.2 stdGaussian_singleton_zero] with x hx
  exact direction_mem_orbit hx

end ProbabilityTheory.OrthogonalGroup
