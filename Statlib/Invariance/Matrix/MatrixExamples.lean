/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.Matrix.OrthogonalGroup
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Multivariate examples: uniform distributions on spheres (fork-only)

Following Eaton (*Multivariate Statistics*, Chapters 6–7), uniform distributions on homogeneous
spaces of `O(n)` are obtained from an invariant distribution and an equivariant map, with no
explicit formula for the uniform measure: if `X` has an `O(n)`-invariant distribution and `h` is
equivariant with `h X` almost surely in one orbit, then `h X` is uniform on that orbit and
independent of every invariant statistic (`map_prod_eq_of_ae_mem_orbit`).

* **The sphere.** For `X ∼ N(0, Iₙ)`, the direction `X / ‖X‖` is uniformly distributed on the unit
  sphere and independent of `‖X‖` (`map_direction_prod_norm`).
* **The Stiefel manifold (singular value decomposition in law).** For an `n × p` Gaussian matrix
  `Z` (`p ≤ n`, independent `N(0, Iₙ)` columns):
  - the columns are almost surely linearly independent, by Eaton's column argument
    (`ae_linearIndependent_gaussianFrame`);
  - the polar factor `Z (ZᵀZ)^(-1/2)` is equivariant and has orthonormal columns
    (`polar_smul`, `orthonormal_polar`);
  - hence **it is uniformly distributed on the Stiefel manifold of orthonormal `p`-frames and
    independent of `ZᵀZ`** (`map_polar_prod_gram`). Writing `Z = polar(Z) (ZᵀZ)^(1/2)`, this is the
    singular value decomposition in law.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory.OrthogonalGroup

variable {n p : ℕ}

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

/-! ### Gaussian matrices -/

/-- The law of an `n × p` Gaussian matrix, as `p` independent `N(0, Iₙ)` columns. -/
abbrev gaussianFrame (n p : ℕ) : Measure (Fin p → E n) := Measure.pi fun _ ↦ stdGaussian (E n)

instance : MeasurableSMul₂ (O n) (Fin p → E n) := ContinuousSMul.measurableSMul₂

/-- **A Gaussian matrix is left `O(n)`-invariant.** -/
instance smulInvariantMeasure_gaussianFrame :
    SMulInvariantMeasure (O n) (Fin p → E n) (gaussianFrame n p) :=
  ⟨fun Q s hs ↦ by
    have h : (gaussianFrame n p).map (fun Z ↦ Q • Z) = gaussianFrame n p := by
      have := Measure.pi_map_pi (μ := fun _ : Fin p ↦ stdGaussian (E n))
        (f := fun _ (x : E n) ↦ Q • x) (fun _ ↦ (measurable_const_smul Q).aemeasurable)
      simp only [MeasureTheory.map_smul] at this
      exact this
    conv_rhs => rw [← h]
    rw [Measure.map_apply (measurable_const_smul Q) hs]⟩

theorem linearIndependent_iff_det_gram_ne_zero {Z : Fin p → E n} :
    LinearIndependent ℝ Z ↔ (gram ℝ Z).det ≠ 0 :=
  ⟨fun h ↦ (posDef_gram_of_linearIndependent h).det_pos.ne', linearIndependent_of_det_gram_ne_zero⟩

theorem continuous_gram : Continuous fun Z : Fin p → E n ↦ gram ℝ Z :=
  continuous_matrix fun i j ↦ by simp only [gram, Matrix.of_apply]; fun_prop

theorem measurableSet_not_linearIndependent :
    MeasurableSet {Z : Fin p → E n | ¬ LinearIndependent ℝ Z} := by
  have : {Z : Fin p → E n | ¬ LinearIndependent ℝ Z} = {Z | (gram ℝ Z).det = 0} := by
    ext Z; simp [linearIndependent_iff_det_gram_ne_zero]
  rw [this]
  exact (isClosed_eq continuous_gram.matrix_det continuous_const).measurableSet

/-- **The columns of a Gaussian matrix are almost surely linearly independent** when `p ≤ n`
(Eaton's column argument): given the first `p` columns, which are independent by induction, the
last column falls in their span, a proper subspace, with probability `0`. -/
theorem ae_linearIndependent_gaussianFrame : ∀ p, p ≤ n →
    ∀ᵐ Z ∂gaussianFrame n p, LinearIndependent ℝ Z
  | 0, _ => Filter.Eventually.of_forall fun Z ↦ linearIndependent_empty_type
  | p + 1, hp => by
    have ih := ae_linearIndependent_gaussianFrame p (by omega)
    rw [ae_iff]
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ E n) (Fin.last p)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) ↦ stdGaussian (E n))
      (Fin.last p)
    set B' : Set (E n × (Fin p → E n)) := {q | ¬ LinearIndependent ℝ (Fin.snoc q.2 q.1 :
      Fin (p + 1) → E n)}
    have hB' : MeasurableSet B' := by
      have : B' = e.symm ⁻¹' {Z | ¬ LinearIndependent ℝ Z} := by
        ext q
        simp only [B', Set.mem_preimage, Set.mem_ofPred_eq]
        congr! 2
        funext i
        simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [this]
      exact e.symm.measurable measurableSet_not_linearIndependent
    have hB : {Z : Fin (p + 1) → E n | ¬ LinearIndependent ℝ Z} = e ⁻¹' B' := by
      ext Z
      simp only [B', Set.mem_preimage, Set.mem_ofPred_eq]
      congr! 2
      funext i
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc_init_self]
    rw [hB, hmp.measure_preimage hB'.nullMeasurableSet, Measure.prod_apply_symm hB']
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ih] with Z' hZ'
    have hspan : Submodule.span ℝ (Set.range Z') ≠ ⊤ := by
      intro htop
      have h1 := finrank_range_le_card (R := ℝ) Z'
      rw [Set.finrank, htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
      omega
    have hslice : (fun z ↦ (z, Z')) ⁻¹' B' = (Submodule.span ℝ (Set.range Z') : Set (E n)) := by
      ext z
      simp [B', linearIndependent_finSnoc, hZ']
    rw [hslice]
    exact stdGaussian_submodule_eq_zero _ hspan

/-! ### The polar factor -/

/-- The inverse square root `G^(-1/2)` of a positive definite matrix. -/
def invSqrt (G : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ := (CFC.sqrt G)⁻¹

/-- The **polar factor** `Z (ZᵀZ)^(-1/2)` of the matrix with columns `Z j`. -/
def polar (Z : Fin p → E n) : Fin p → E n := fun j ↦ ∑ k, invSqrt (gram ℝ Z) k j • Z k

theorem gram_smul (Q : O n) (Z : Fin p → E n) : gram ℝ (Q • Z) = gram ℝ Z := by
  ext i j
  simp [gram, inner_smul_smul]

theorem smul_sum_smul (Q : O n) (c : Fin p → ℝ) (Z : Fin p → E n) :
    Q • ∑ k, c k • Z k = ∑ k, c k • (Q • Z k) := by
  simp [smul_def, _root_.map_sum, map_smul]

/-- The polar factor is equivariant: `polar (Q Z) = Q polar Z`. -/
theorem polar_smul (Q : O n) (Z : Fin p → E n) : polar (Q • Z) = Q • polar Z := by
  funext j
  simp only [polar, gram_smul, Pi.smul_apply]
  rw [smul_sum_smul]

/-- If the columns are linearly independent, the polar factor has orthonormal columns:
`(G^(-1/2))ᵀ G G^(-1/2) = I` for the Gram matrix `G = ZᵀZ`. -/
theorem orthonormal_polar {Z : Fin p → E n} (hZ : LinearIndependent ℝ Z) :
    Orthonormal ℝ (polar Z) := by
  have hG := posDef_gram_of_linearIndependent hZ
  set G := gram ℝ Z with hGdef
  set S := CFC.sqrt G
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg G
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hSsym : Sᵀ = S := by
    have := hS0.posSemidef.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hdet : S.det ≠ 0 := by
    intro h
    have := congrArg det hSS
    rw [det_mul, h, zero_mul] at this
    exact hG.det_pos.ne' this.symm
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.2 hdet
  have key : (S⁻¹)ᵀ * G * S⁻¹ = 1 := by
    rw [transpose_nonsing_inv, hSsym, ← hSS, ← mul_assoc, nonsing_inv_mul S hunit, one_mul,
      mul_nonsing_inv S hunit]
  rw [orthonormal_iff_ite]
  intro i j
  have h := congrFun (congrFun key i) j
  rw [Matrix.one_apply] at h
  rw [← h]
  have hc : invSqrt (gram ℝ Z) = S⁻¹ := rfl
  have hGkl (k l : Fin p) : G k l = inner ℝ (Z k) (Z l) := rfl
  simp only [polar, hc, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply, Matrix.transpose_apply, hGkl, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

theorem measurable_matrix_inv : Measurable fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹ := by
  have : (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [this]
  exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable

theorem measurable_polar : Measurable (polar : (Fin p → E n) → Fin p → E n) := by
  have hM : Measurable fun Z : Fin p → E n ↦ invSqrt (gram ℝ Z) :=
    measurable_matrix_inv.comp (CFC.measurable_sqrt.comp continuous_gram.measurable)
  refine measurable_pi_iff.2 fun j ↦ ?_
  exact Finset.measurable_sum _ fun k _ ↦ (hM.eval_matrix (i := k) (j := j)).smul
    (measurable_pi_apply k)

/-- The first `p` standard basis vectors of `ℝⁿ`: the base point of the Stiefel manifold. -/
def stdFrame (hp : p ≤ n) : Fin p → E n := fun j ↦ stdVec (Fin.castLE hp j)

theorem polar_mem_orbit (hp : p ≤ n) {Z : Fin p → E n} (hZ : LinearIndependent ℝ Z) :
    polar Z ∈ MulAction.orbit (O n) (stdFrame hp) := by
  obtain ⟨Q, hQ⟩ := exists_smul_frame_eq hp (orthonormal_polar hZ)
  exact MulAction.mem_orbit_iff.2 ⟨Q, funext hQ⟩

/-- **The polar factor of a Gaussian matrix is uniformly distributed on the Stiefel manifold and
independent of `ZᵀZ`** (`p ≤ n`). With `Z = polar(Z) (ZᵀZ)^(1/2)` this is the singular value
decomposition in law. -/
theorem map_polar_prod_gram (hp : p ≤ n) :
    (gaussianFrame n p).map (fun Z ↦ (polar Z, gram ℝ Z)) =
      (orbitKernel (O n) (stdFrame hp)).prod ((gaussianFrame n p).map (gram ℝ)) := by
  refine map_prod_eq_of_ae_mem_orbit (O n) _ measurable_polar polar_smul ?_
    continuous_gram.measurable gram_smul
  filter_upwards [ae_linearIndependent_gaussianFrame p hp] with Z hZ
  exact polar_mem_orbit hp hZ

end ProbabilityTheory.OrthogonalGroup
