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
* **Eigenvectors of a Gaussian sample covariance matrix.** The sample covariance matrix
  `S = ∑ᵢ rᵢ rᵢᵀ` of `n` independent `N(0, Iₚ)` observations has a conjugation-invariant law
  (`wishart`). Given its conjugation orbit, that is, its eigenvalues, `S` is uniform on the orbit
  (`condDistrib_wishart`), and by the spectral theorem the uniform distribution on the orbit is the
  law of `U Λ Uᵀ` with `U` Haar distributed on `O(p)` (`orbitSpaceKernel_sampleCov`): the
  eigenvector matrix is uniformly distributed, with no measurable choice of eigenvectors needed.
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

/-! ### Eigenvectors of a Gaussian sample covariance matrix -/

/-- `p × p` real matrices, on which `O(p)` acts by conjugation `A ↦ Q A Qᵀ`. (A type synonym, since
`O(p)` already acts on matrices by left multiplication.) -/
def ConjMatrix (p : ℕ) : Type := Matrix (Fin p) (Fin p) ℝ

namespace ConjMatrix

/-- The underlying matrix. -/
def toMatrix : ConjMatrix p ≃ Matrix (Fin p) (Fin p) ℝ := Equiv.refl _

instance : TopologicalSpace (ConjMatrix p) :=
  inferInstanceAs (TopologicalSpace (Matrix (Fin p) (Fin p) ℝ))
instance : MeasurableSpace (ConjMatrix p) :=
  inferInstanceAs (MeasurableSpace (Matrix (Fin p) (Fin p) ℝ))
instance : BorelSpace (ConjMatrix p) := inferInstanceAs (BorelSpace (Fin p → Fin p → ℝ))
instance : PolishSpace (ConjMatrix p) := inferInstanceAs (PolishSpace (Fin p → Fin p → ℝ))
instance : Nonempty (ConjMatrix p) := ⟨toMatrix.symm 0⟩

/-- `O(p)` acts by conjugation. -/
instance instMulAction : MulAction (O p) (ConjMatrix p) where
  smul Q A := toMatrix.symm ((Q : Matrix (Fin p) (Fin p) ℝ) * toMatrix A *
    star (Q : Matrix (Fin p) (Fin p) ℝ))
  one_smul A := by
    change toMatrix.symm (((1 : O p) : Matrix (Fin p) (Fin p) ℝ) * toMatrix A *
      star ((1 : O p) : Matrix (Fin p) (Fin p) ℝ)) = A
    simp [toMatrix]
    rfl
  mul_smul Q R A := by
    change toMatrix.symm (((Q * R : O p) : Matrix (Fin p) (Fin p) ℝ) * toMatrix A *
      star ((Q * R : O p) : Matrix (Fin p) (Fin p) ℝ)) = toMatrix.symm
      ((Q : Matrix (Fin p) (Fin p) ℝ) * toMatrix (toMatrix.symm ((R : Matrix (Fin p) (Fin p) ℝ) *
        toMatrix A * star (R : Matrix (Fin p) (Fin p) ℝ))) * star (Q : Matrix (Fin p) (Fin p) ℝ))
    simp only [Submonoid.coe_mul, star_mul, Equiv.apply_symm_apply, Matrix.mul_assoc]

theorem toMatrix_smul (Q : O p) (A : ConjMatrix p) :
    toMatrix (Q • A) = (Q : Matrix (Fin p) (Fin p) ℝ) * toMatrix A *
      (Q : Matrix (Fin p) (Fin p) ℝ)ᵀ := rfl

instance : ContinuousSMul (O p) (ConjMatrix p) where
  continuous_smul := by
    change Continuous fun q : O p × Matrix (Fin p) (Fin p) ℝ ↦
      (q.1 : Matrix (Fin p) (Fin p) ℝ) * q.2 * star (q.1 : Matrix (Fin p) (Fin p) ℝ)
    fun_prop

instance : MeasurableSMul₂ (O p) (ConjMatrix p) := ContinuousSMul.measurableSMul₂

end ConjMatrix

open ConjMatrix

/-- The (unnormalized) **sample covariance matrix** `∑ᵢ rᵢ rᵢᵀ` of `n` observations in `ℝᵖ`. -/
def sampleCov (R : Fin n → E p) : ConjMatrix p :=
  toMatrix.symm (∑ i, vecMulVec (WithLp.ofLp (R i)) (WithLp.ofLp (R i)))

theorem measurable_sampleCov : Measurable (sampleCov : (Fin n → E p) → ConjMatrix p) := by
  change Measurable fun R : Fin n → E p ↦
    (∑ i, vecMulVec (WithLp.ofLp (R i)) (WithLp.ofLp (R i)) : Matrix (Fin p) (Fin p) ℝ)
  refine Continuous.measurable ?_
  refine continuous_finsetSum _ fun i _ ↦ continuous_matrix fun a b ↦ ?_
  simp only [vecMulVec_apply]
  fun_prop

/-- The sample covariance matrix is equivariant: rotating the observations conjugates it. -/
theorem sampleCov_smul (Q : O p) (R : Fin n → E p) : sampleCov (Q • R) = Q • sampleCov R := by
  apply toMatrix.injective
  rw [toMatrix_smul]
  simp only [sampleCov, Equiv.apply_symm_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  rfl

/-- The law of the sample covariance matrix of `n` independent `N(0, Iₚ)` observations (the
Wishart distribution `W_p(n, I)`). -/
def wishart (n p : ℕ) : Measure (ConjMatrix p) := (gaussianFrame p n).map sampleCov

instance : IsProbabilityMeasure (wishart n p) := by
  unfold wishart; infer_instance

/-- The Wishart distribution with identity scale is invariant under conjugation. -/
instance : SMulInvariantMeasure (O p) (ConjMatrix p) (wishart n p) :=
  smulInvariantMeasure_map (O p) (gaussianFrame p n) measurable_sampleCov sampleCov_smul

/-- **Given its conjugation orbit (equivalently, its eigenvalues), a Wishart matrix is uniformly
distributed on the orbit.** -/
theorem condDistrib_wishart :
    condDistrib id (Quotient.mk'' : ConjMatrix p → MulAction.orbitRel.Quotient (O p) (ConjMatrix p))
      (wishart n p) =ᵐ[(wishart n p).map Quotient.mk''] orbitSpaceKernel (O p) :=
  condDistrib_ae_eq_orbitSpaceKernel (O p) (wishart n p)

/-- **The uniform distribution on the orbit of a symmetric matrix `A` is the law of `U Λ Uᵀ`**,
where `Λ` is the diagonal matrix of eigenvalues of `A` and `U` is Haar distributed on `O(p)`: the
eigenvector matrix is uniform. -/
theorem orbitKernel_eq_map_eigen (A : ConjMatrix p) (hA : (toMatrix A).IsHermitian) :
    orbitKernel (O p) A =
      (haarProb (O p)).map fun U ↦ U • toMatrix.symm (diagonal hA.eigenvalues) := by
  have hdiag : toMatrix.symm (diagonal hA.eigenvalues) ∈ MulAction.orbit (O p) A := by
    refine MulAction.mem_orbit_iff.2 ⟨hA.eigenvectorUnitary⁻¹, ?_⟩
    apply toMatrix.injective
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h
    set U : Matrix (Fin p) (Fin p) ℝ := (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    have hinv : ((hA.eigenvectorUnitary⁻¹ : O p) : Matrix (Fin p) (Fin p) ℝ) = star U := rfl
    have hU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.property
    have hT : (star U)ᵀ = U := by
      rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    rw [toMatrix_smul, Equiv.apply_symm_apply, hinv, hT]
    conv_lhs => rw [h]
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [← orbitKernel_eq_of_mem_orbit (O p) hdiag, orbitKernel_apply]

/-- The sample covariance matrix is symmetric. -/
theorem isHermitian_sampleCov (R : Fin n → E p) : (toMatrix (sampleCov R)).IsHermitian := by
  simp only [sampleCov, Equiv.apply_symm_apply, IsHermitian, conjTranspose_eq_transpose_of_trivial,
    transpose_sum, transpose_vecMulVec]

/-- **The eigenvectors of a Gaussian sample covariance matrix are uniformly distributed**: given
the orbit of `S` (its eigenvalues `Λ`), the conditional distribution of `S` is the law of `U Λ Uᵀ`
with `U` Haar distributed on `O(p)`. -/
theorem orbitSpaceKernel_sampleCov (R : Fin n → E p) :
    orbitSpaceKernel (O p) (Quotient.mk'' (sampleCov R)) =
      (haarProb (O p)).map fun U ↦
        U • toMatrix.symm (diagonal (isHermitian_sampleCov R).eigenvalues) :=
  orbitKernel_eq_map_eigen _ _

end ProbabilityTheory.OrthogonalGroup
