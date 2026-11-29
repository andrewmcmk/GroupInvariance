/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.OrbitDecomposition
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The orthogonal group (example support; fork-only)

Matrix-group objects used by the multivariate examples, collected in one file as the support for
`Statlib.Invariance.Matrix.MatrixExamples`. This file is not intended for upstream Statlib and is
curated only lightly.

* `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ`, a compact topological group with its Borel
  σ-algebra (`isCompact_orthogonalGroup`).
* It acts on `ℝⁿ = EuclideanSpace ℝ (Fin n)` by isometries (`toLinearIsometryEquiv`), and the
  standard Gaussian distribution is invariant (`smulInvariantMeasure_stdGaussian`).
* It acts transitively on orthonormal `p`-frames (`exists_smul_frame_eq`), via extension to an
  orthonormal basis.
* Proper subspaces have standard Gaussian measure `0` (`stdGaussian_submodule_eq_zero`).
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Matrix

namespace ProbabilityTheory.OrthogonalGroup

variable {n : ℕ}

/-- The orthogonal group `O(n)`. -/
abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

instance : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))

instance : SecondCountableTopology (O n) := TopologicalSpace.Subtype.secondCountableTopology _

theorem abs_apply_le_one (Q : O n) (i j : Fin n) : |(Q : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 Q.property) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply_eq] at h
  have hle : (Q : Matrix (Fin n) (Fin n) ℝ) i j ^ 2 ≤ ∑ k, (Q : Matrix (Fin n) (Fin n) ℝ) i k ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ (Q : Matrix (Fin n) (Fin n) ℝ) i k ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have : ∑ k, (Q : Matrix (Fin n) (Fin n) ℝ) i k ^ 2 = 1 := by
    rw [← h]; congr 1; funext k; ring
  rw [this] at hle
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem isCompact_orthogonalGroup :
    IsCompact (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have hcl : IsClosed (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
        {A | star A * A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff'
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_const
  have hK : IsCompact
      (Set.univ.pi fun _ : Fin n ↦ Set.univ.pi fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hK.of_isClosed_subset hcl fun A hA ↦ ?_
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro i j
  exact abs_le.1 (abs_apply_le_one ⟨A, hA⟩ i j)

instance : CompactSpace (O n) := isCompact_iff_compactSpace.1 isCompact_orthogonalGroup

example : BorelSpace (O n) := inferInstance

/-! ### The action on `ℝⁿ` -/

/-- `O(n)` acts on `ℝⁿ` by matrix multiplication (Mathlib's action of matrices on
`EuclideanSpace`, restricted to the orthogonal group). -/
instance instMulActionO : MulAction (O n) (E n) where
  toSMul := inferInstance
  one_smul x := by
    change Matrix.toEuclideanLin ((1 : O n) : Matrix (Fin n) (Fin n) ℝ) x = x
    simp
  mul_smul Q R x := by
    change Matrix.toEuclideanLin ((Q * R : O n) : Matrix (Fin n) (Fin n) ℝ) x =
      Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ)
        (Matrix.toEuclideanLin (R : Matrix (Fin n) (Fin n) ℝ) x)
    rw [show ((Q * R : O n) : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * (R : Matrix (Fin n) (Fin n) ℝ) from rfl,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]

theorem smul_def (Q : O n) (x : E n) :
    Q • x = Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) x := rfl

theorem star_mul_self (Q : O n) :
    star (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 Q.property

theorem inner_smul_smul (Q : O n) (x y : E n) : inner ℝ (Q • x) (Q • y) = inner ℝ x y := by
  rw [smul_def, smul_def, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, ← Matrix.star_eq_conjTranspose, star_mul_self, Matrix.toLpLin_one,
    LinearMap.id_apply]

theorem norm_smul (Q : O n) (x : E n) : ‖Q • x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), norm_eq_sqrt_re_inner (𝕜 := ℝ), inner_smul_smul]

/-- An orthogonal matrix as a linear isometry of `ℝⁿ`. -/
def toLinearIsometryEquiv (Q : O n) : E n ≃ₗᵢ[ℝ] E n where
  toFun x := Q • x
  invFun x := Q⁻¹ • x
  map_add' x y := by simp [smul_def]
  map_smul' c x := by simp [smul_def]
  left_inv x := inv_smul_smul Q x
  right_inv x := smul_inv_smul Q x
  norm_map' x := norm_smul Q x

@[simp] theorem toLinearIsometryEquiv_apply (Q : O n) (x : E n) :
    toLinearIsometryEquiv Q x = Q • x := rfl

instance : ContinuousSMul (O n) (E n) where
  continuous_smul := by
    have : (fun p : O n × E n ↦ p.1 • p.2) = fun p ↦
        (WithLp.toLp 2 ((p.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ WithLp.ofLp p.2) : E n) := rfl
    rw [this]
    fun_prop

instance : MeasurableSMul₂ (O n) (E n) := ContinuousSMul.measurableSMul₂

/-- **The standard Gaussian distribution on `ℝⁿ` is invariant under `O(n)`.** -/
instance smulInvariantMeasure_stdGaussian : SMulInvariantMeasure (O n) (E n) (stdGaussian (E n)) :=
  ⟨fun Q s hs ↦ by
    have h := stdGaussian_map (toLinearIsometryEquiv Q)
    conv_rhs => rw [← h]
    rw [Measure.map_apply (toLinearIsometryEquiv Q).continuous.measurable hs]
    rfl⟩

/-! ### Transitivity on orthonormal frames -/

/-- The standard basis vector `eᵢ`. -/
def stdVec (i : Fin n) : E n := EuclideanSpace.single i 1

/-- The matrix whose columns are an orthonormal basis is orthogonal, and maps `eᵢ` to the `i`-th
basis vector. -/
theorem exists_smul_stdVec_eq (b : OrthonormalBasis (Fin n) ℝ (E n)) :
    ∃ Q : O n, ∀ i, Q • stdVec i = b i := by
  refine ⟨⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _⟩, fun i ↦ ?_⟩
  ext j
  simp [stdVec, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, Pi.single_apply]

/-- **`O(n)` acts transitively on orthonormal `p`-frames**: every orthonormal family
`v₀, …, v_{p-1}` is the image of the first `p` standard basis vectors. -/
theorem exists_smul_frame_eq {p : ℕ} (hp : p ≤ n) {v : Fin p → E n} (hv : Orthonormal ℝ v) :
    ∃ Q : O n, ∀ j, Q • stdVec (Fin.castLE hp j) = v j := by
  classical
  -- extend `v`, placed on the first `p` indices, to an orthonormal basis
  let w : Fin n → E n := fun i ↦ if h : (i : ℕ) < p then v ⟨i, h⟩ else 0
  let s : Set (Fin n) := {i | (i : ℕ) < p}
  have hw : Orthonormal ℝ (s.domRestrict w) := by
    have hinj : Function.Injective (fun x : s ↦ (⟨(x : Fin n), x.property⟩ : Fin p)) := by
      intro x y hxy
      apply Subtype.ext
      apply Fin.ext
      simpa using congrArg Fin.val hxy
    convert hv.comp _ hinj using 1
    funext x
    simp [w, Set.domRestrict, show ((x : Fin n) : ℕ) < p from x.property]
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (by simp)
  obtain ⟨Q, hQ⟩ := exists_smul_stdVec_eq b
  refine ⟨Q, fun j ↦ ?_⟩
  rw [hQ, hb _ (show ((Fin.castLE hp j : Fin n) : ℕ) < p by simp)]
  simp [w]

/-! ### Proper subspaces are null for the standard Gaussian -/

/-- **A proper subspace of `ℝⁿ` has standard Gaussian measure `0`.** Choose a unit vector `u`
orthogonal to the subspace and an orthonormal basis starting with `u`: in its coordinates the
Gaussian has independent `N(0, 1)` coordinates, and the subspace lies in the hyperplane where the
first coordinate vanishes. -/
theorem stdGaussian_submodule_eq_zero (V : Submodule ℝ (E n)) (hV : V ≠ ⊤) :
    stdGaussian (E n) V = 0 := by
  classical
  -- a unit vector orthogonal to `V`
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ Vᗮ, w ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hV (Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 h))
  have hn : 0 < n := by
    by_contra h0
    simp only [not_lt] at h0
    obtain rfl : n = 0 := by omega
    exact hw0 (Subsingleton.elim _ _)
  set i₀ : Fin n := ⟨0, hn⟩
  set u : E n := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [_root_.norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  have huV : u ∈ Vᗮ := Vᗮ.smul_mem _ hw
  -- an orthonormal basis starting with `u`
  have horth : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ u) := by
    refine ⟨fun i ↦ hu, fun i j hij ↦ ?_⟩
    exact absurd (Subtype.ext ((Set.mem_singleton_iff.1 i.property).trans
      (Set.mem_singleton_iff.1 j.property).symm)) hij
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b i₀ = u := hb i₀ rfl
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    Measure.map_apply (by fun_prop) (Submodule.isClosed_of_finiteDimensional V).measurableSet]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  refine measure_mono_null (fun y hy ↦ ?_) ((measurePreserving_eval _ i₀).measure_preimage
    (measurableSet_singleton 0).nullMeasurableSet |>.trans (measure_singleton 0))
  simp only [Set.mem_preimage, SetLike.mem_coe] at hy
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  have h1 : inner ℝ (b i₀) (∑ i, y i • b i) = 0 := by
    rw [hb0, real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal hy huV
  rw [b.sum_repr_symm (WithLp.toLp 2 y), ← b.repr_apply_apply] at h1
  simpa using h1

theorem stdGaussian_singleton_zero [NeZero n] : stdGaussian (E n) {0} = 0 := by
  have h := stdGaussian_submodule_eq_zero (⊥ : Submodule ℝ (E n)) (by
    intro h
    have : (EuclideanSpace.single (0 : Fin n) (1 : ℝ) : E n) ∈ (⊥ : Submodule ℝ (E n)) := by
      rw [h]; trivial
    simp at this)
  simpa using h

end ProbabilityTheory.OrthogonalGroup
