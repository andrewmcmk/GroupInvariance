/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.Matrix.MatrixExamples
public import Statlib.Invariance.PitmanEstimator_Examples
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Minimum risk equivariant estimation of a covariance matrix (fork-only)

Observe `n ≥ p` independent `N(0, Σ)` vectors in `ℝᵖ`, written as the rows of an `n × p` data
matrix `X = Z Aᵀ` with `Z` a Gaussian matrix and `Σ = A Aᵀ`. The group `O(n) × GL(p)` acts on data
by `X ↦ Q X Bᵀ`, on the parameter `A ∈ GL(p)` by `A ↦ B A`, and on covariance estimates by
congruence `M ↦ B M Bᵀ`. The loss is `‖A⁻¹ M A⁻ᵀ - I‖²` (for symmetric `M`, `tr ((M Σ⁻¹ - I)²)`),
which is invariant.

* **Equivariant estimators are multiples of `S = XᵀX`** on data of full column rank, which is almost
  every data set (`eq_smul_gram_of_isEquivariantMap`): at the standard frame the estimate commutes
  with `O(p)` and so is scalar (`eq_smul_one_of_forall_conj`), and every full-rank `X` is the image
  of the standard frame under some `(Q, S^(1/2))`. This is Eaton's argument, with no reduction by
  sufficiency.
* **Moments.** From the coordinates of the standard Gaussian (`E Z⁴ = 3`, via the Gamma function),
  `E tr S = n p` and `E ∑ᵢⱼ Sᵢⱼ² = n p (n + p + 1)`.
* Hence the risk of `c S` is `c² n p (n + p + 1) - 2 c n p + p` (`risk_scaledGram`), and
  **`S / (n + p + 1)` is minimum risk equivariant** (`isMRE_scaledGram`), with risk
  `p (p + 1) / (n + p + 1)`, **strictly smaller than the risk `p (p + 1) / n` of the usual estimator
  `S / n`** (`risk_mre_lt_risk_div`).

## References

* M. L. Eaton, *Multivariate Statistics: A Vector Space Approach*, Wiley (1983), Chapter 6.
* W. James and C. Stein, *Estimation with quadratic loss*, Proc. Fourth Berkeley Symp. (1961).
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Matrix Real
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory.OrthogonalGroup

variable {n p : ℕ}

/-! ### Moments of the standard normal distribution -/

/-- Even moments of `N(0, 1)` as integrals over `(0, ∞)`. -/
theorem integral_pow_two_mul_gaussianReal (m : ℕ) :
    ∫ x, x ^ (2 * m) ∂gaussianReal 0 1 =
      2 * (√(2 * π))⁻¹ * ∫ x in Set.Ioi 0, x ^ (2 * m) * exp (-(1 / 2) * x ^ 2) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • x ^ (2 * m)) =
      fun x ↦ (fun t : ℝ ↦ (√(2 * π))⁻¹ * (t ^ (2 * m) * exp (-(1 / 2) * t ^ 2))) |x| := by
    funext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [pow_mul, pow_mul, sq_abs]
    ring_nf
  rw [h, integral_comp_abs (f := fun t : ℝ ↦ (√(2 * π))⁻¹ * (t ^ (2 * m) *
    exp (-(1 / 2) * t ^ 2))), integral_const_mul]
  ring

theorem integral_sq_gaussianReal : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h0 : ∫ x, x ^ (2 * 0) ∂gaussianReal 0 1 = 1 := by simp
  have h2 := integral_pow_two_mul_gaussianReal 1
  rw [integral_pow_two_mul_gaussianReal 0] at h0
  rw [show 2 * 1 = 0 + 2 by rfl, PitmanEstimatorExamples.integral_pow_add_two_mul_exp] at h2
  simp only [Nat.cast_zero, zero_add, one_mul, mul_zero] at h0 h2 ⊢
  rw [h2, h0]

theorem integral_pow_four_gaussianReal : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h2 := integral_pow_two_mul_gaussianReal 1
  have h4 := integral_pow_two_mul_gaussianReal 2
  have hrec := PitmanEstimatorExamples.integral_pow_add_two_mul_exp 2
  norm_num at h2 h4 hrec
  rw [integral_sq_gaussianReal] at h2
  rw [h4, hrec]
  linear_combination (-3) * h2

theorem integral_id_gaussianReal_zero : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal

theorem integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) k).integrable_norm_pow hk.ne'
  refine this.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Real.norm_eq_abs]

/-! ### Moments of the standard Gaussian on `ℝⁿ`, through its coordinates -/

/-- `n` independent standard normal coordinates. -/
abbrev coordGaussian (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1

theorem integral_coord_comp (i : Fin n) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal 0 1)) :
    ∫ y, f (y i) ∂coordGaussian n = ∫ x, f x ∂gaussianReal 0 1 := by
  have h := (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq
  rw [← h, integral_map (measurable_pi_apply i).aemeasurable]
  rwa [h]

theorem integrable_coord_comp (i : Fin n) {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun y ↦ f (y i)) (coordGaussian n) := by
  rw [← (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq] at hf
  exact hf.comp_measurable (measurable_pi_apply i)

theorem indepFun_coord {i j : Fin n} (hij : i ≠ j) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) : IndepFun (fun y ↦ f (y i)) (fun y ↦ g (y j)) (coordGaussian n) := by
  have h := iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
    (fun _ ↦ aemeasurable_id)
  exact (h.indepFun hij).comp hf hg

theorem integral_coord_mul_coord (i j : Fin n) :
    ∫ y, y i * y j ∂coordGaussian n = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    simp_rw [← sq]
    rw [integral_coord_comp i (f := fun x ↦ x ^ 2) (by fun_prop), integral_sq_gaussianReal]
  · have := (indepFun_coord hij measurable_id measurable_id).integral_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
    simp only [Pi.mul_apply, id] at this
    have h1 := integral_coord_comp (n := n) i (f := fun x ↦ x) aestronglyMeasurable_id
    rw [this, h1, integral_id_gaussianReal_zero, zero_mul]

theorem integral_coord_sq_mul_coord_sq (i j : Fin n) :
    ∫ y, y i ^ 2 * y j ^ 2 ∂coordGaussian n = if i = j then 3 else 1 := by
  split_ifs with hij
  · subst hij
    simp_rw [← pow_add]
    rw [integral_coord_comp i (f := fun x ↦ x ^ (2 + 2)) (by fun_prop)]
    exact integral_pow_four_gaussianReal
  · have := (indepFun_coord hij (f := fun x ↦ x ^ 2) (g := fun x ↦ x ^ 2) (by fun_prop)
      (by fun_prop)).integral_mul_eq_mul_integral
      ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
      ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, integral_coord_comp i (f := fun x ↦ x ^ 2) (by fun_prop),
      integral_coord_comp j (f := fun x ↦ x ^ 2) (by fun_prop), integral_sq_gaussianReal, one_mul]

theorem integrable_coord_mul (i j : Fin n) {a b : ℕ} :
    Integrable (fun y ↦ y i ^ a * y j ^ b) (coordGaussian n) := by
  have hi := integrable_coord_comp (n := n) i (integrable_pow_gaussianReal (2 * a))
  have hj := integrable_coord_comp (n := n) j (integrable_pow_gaussianReal (2 * b))
  refine ((hi.add hj).div_const 2).mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have h1 : 0 ≤ (|y i| ^ a - |y j| ^ b) ^ 2 := sq_nonneg _
  have h2 : y i ^ (2 * a) = (|y i| ^ a) ^ 2 := by rw [pow_mul, ← sq_abs, ← pow_mul, ← pow_mul,
    mul_comm]
  have h3 : y j ^ (2 * b) = (|y j| ^ b) ^ 2 := by rw [pow_mul, ← sq_abs, ← pow_mul, ← pow_mul,
    mul_comm]
  simp only [Pi.add_apply]
  rw [h2, h3]
  nlinarith

theorem integral_stdGaussian {f : E n → ℝ} (hf : AEStronglyMeasurable f (stdGaussian (E n))) :
    ∫ x, f x ∂stdGaussian (E n) = ∫ y, f (WithLp.toLp 2 y) ∂coordGaussian n := by
  rw [← map_pi_eq_stdGaussian] at hf ⊢
  exact integral_map (by fun_prop) hf

theorem integrable_stdGaussian_iff {f : E n → ℝ} (hf : AEStronglyMeasurable f (stdGaussian (E n))) :
    Integrable f (stdGaussian (E n)) ↔
      Integrable (fun y ↦ f (WithLp.toLp 2 y)) (coordGaussian n) := by
  rw [← map_pi_eq_stdGaussian] at hf ⊢
  exact integrable_map_measure hf (by fun_prop)

theorem inner_toLp (y : Fin n → ℝ) (u : E n) :
    inner ℝ (WithLp.toLp 2 y : E n) u = ∑ i, y i * u i := by
  simp [PiLp.inner_apply, mul_comm]

theorem norm_sq_toLp (y : Fin n → ℝ) : ‖(WithLp.toLp 2 y : E n)‖ ^ 2 = ∑ i, y i ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

/-- `E ⟪X, u⟫² = ‖u‖²` for `X ∼ N(0, Iₙ)`. -/
theorem integral_inner_sq_stdGaussian (u : E n) :
    ∫ x, inner ℝ x u ^ 2 ∂stdGaussian (E n) = ‖u‖ ^ 2 := by
  rw [integral_stdGaussian (by fun_prop)]
  have hexp (y : Fin n → ℝ) : inner ℝ (WithLp.toLp 2 y : E n) u ^ 2 =
      ∑ i, ∑ j, u i * u j * (y i * y j) := by
    rw [inner_toLp, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint (i j : Fin n) : Integrable (fun y : Fin n → ℝ ↦ u i * u j * (y i * y j))
      (coordGaussian n) :=
    ((integrable_coord_mul (a := 1) (b := 1) i j).const_mul (u i * u j)).congr
      (Filter.Eventually.of_forall fun y ↦ by simp)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  rw [Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_const_mul, integral_coord_mul_coord, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [EuclideanSpace.norm_sq_eq]
  simp [sq]

/-- `E ‖X‖² = n` for `X ∼ N(0, Iₙ)`. -/
theorem integral_norm_sq_stdGaussian : ∫ x, ‖x‖ ^ 2 ∂stdGaussian (E n) = n := by
  rw [integral_stdGaussian (by fun_prop)]
  simp_rw [norm_sq_toLp]
  rw [integral_finsetSum _ fun i _ ↦ by
    simpa using integrable_coord_mul (n := n) (a := 2) (b := 0) i i]
  simp_rw [show ∀ (y : Fin n → ℝ) (i : Fin n), y i ^ 2 = y i * y i from fun y i ↦ sq _,
    integral_coord_mul_coord, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- `E ‖X‖⁴ = n (n + 2)` for `X ∼ N(0, Iₙ)`. -/
theorem integral_norm_pow_four_stdGaussian :
    ∫ x, ‖x‖ ^ 4 ∂stdGaussian (E n) = n * (n + 2) := by
  rw [integral_stdGaussian (by fun_prop)]
  simp_rw [show ∀ x : E n, ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 from fun x ↦ by ring, norm_sq_toLp, sq,
    Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_coord_mul (a := 2) (b := 2) i j).congr
      (Filter.Eventually.of_forall fun y ↦ by simp [sq])]
  rw [Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦
    (integrable_coord_mul (a := 2) (b := 2) i j).congr
      (Filter.Eventually.of_forall fun y ↦ by simp [sq])]
  simp_rw [show ∀ (y : Fin n → ℝ) (i j : Fin n), y i * y i * (y j * y j) = y i ^ 2 * y j ^ 2
    from fun y i j ↦ by ring, integral_coord_sq_mul_coord_sq]
  have (i : Fin n) : ∑ j, (if i = j then (3 : ℝ) else 1) = n + 2 := by
    have h : ∀ j, (if i = j then (3 : ℝ) else 1) = 1 + if i = j then 2 else 0 := by
      intro j; split_ifs <;> norm_num
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Matrices commuting with the orthogonal group are scalar -/

/-- The sign flip of the `k`-th coordinate, an orthogonal matrix. -/
def signFlip (k : Fin p) : O p :=
  ⟨diagonal fun i ↦ if i = k then -1 else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    by_cases h : i = k <;> simp [h]⟩

/-- The permutation matrix of `σ`, an orthogonal matrix. -/
def permOrth (σ : Equiv.Perm (Fin p)) : O p :=
  ⟨σ.toPEquiv.toMatrix, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [PEquiv.toMatrix_apply, Matrix.one_apply]⟩

theorem conj_permOrth (σ : Equiv.Perm (Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) :
    ((permOrth σ : O p) : Matrix (Fin p) (Fin p) ℝ) * M *
      ((permOrth σ : O p) : Matrix (Fin p) (Fin p) ℝ)ᵀ = M.submatrix σ σ := by
  change σ.toPEquiv.toMatrix * M * (σ.toPEquiv.toMatrix)ᵀ = _
  rw [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp

/-- **A matrix invariant under conjugation by every orthogonal matrix is scalar.** -/
theorem eq_smul_one_of_forall_conj {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : ∀ R : O p, (R : Matrix (Fin p) (Fin p) ℝ) * M * (R : Matrix (Fin p) (Fin p) ℝ)ᵀ = M)
    (i₀ : Fin p) : M = M i₀ i₀ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have h := congrFun (congrFun (hM (permOrth (Equiv.swap i i₀))) i) i
    rw [conj_permOrth, submatrix_apply, Equiv.swap_apply_left] at h
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, h]
  · have h := congrFun (congrFun (hM (signFlip i)) i) j
    simp [signFlip, diagonal_transpose, diagonal_mul, mul_diagonal, Ne.symm hij] at h
    rw [Matrix.smul_apply, one_apply_ne hij, smul_zero]
    linarith

/-! ### The covariance estimation problem -/

/-- The group `O(n) × GL(p)` acting on `n × p` data matrices by `X ↦ Q X Bᵀ`. -/
abbrev CovGroup (n p : ℕ) := O n × GL (Fin p) ℝ

theorem smul_add' (Q : O n) (x y : E n) : Q • (x + y) = Q • x + Q • y := by
  simp [smul_def]

theorem smul_smul' (Q : O n) (c : ℝ) (x : E n) : Q • (c • x) = c • (Q • x) := by
  simp [smul_def]

/-- `O(n) × GL(p)` acts on data matrices (columns `X j`) by `(Q, B) • X = Q X Bᵀ`. -/
instance instMulActionCovGroup : MulAction (CovGroup n p) (Fin p → E n) where
  smul g X := fun j ↦ g.1 • ∑ k, (g.2 : Matrix (Fin p) (Fin p) ℝ) j k • X k
  one_smul X := by
    funext j
    change (1 : O n) • ∑ k, (1 : Matrix (Fin p) (Fin p) ℝ) j k • X k = X j
    simp [Matrix.one_apply]
  mul_smul g h X := by
    funext j
    change (g.1 * h.1) • ∑ k, ((g.2 : Matrix (Fin p) (Fin p) ℝ) * (h.2 : Matrix (Fin p) (Fin p) ℝ))
      j k • X k = g.1 • ∑ k, (g.2 : Matrix (Fin p) (Fin p) ℝ) j k •
        (h.1 • ∑ l, (h.2 : Matrix (Fin p) (Fin p) ℝ) k l • X l)
    rw [mul_smul]
    congr 1
    simp_rw [smul_sum_smul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]

theorem covGroup_smul_apply (g : CovGroup n p) (X : Fin p → E n) (j : Fin p) :
    (g • X) j = g.1 • ∑ k, (g.2 : Matrix (Fin p) (Fin p) ℝ) j k • X k := rfl

theorem gram_covGroup_smul (g : CovGroup n p) (X : Fin p → E n) :
    gram ℝ (g • X) = (g.2 : Matrix (Fin p) (Fin p) ℝ) * gram ℝ X *
      (g.2 : Matrix (Fin p) (Fin p) ℝ)ᵀ := by
  ext i j
  simp only [gram, of_apply, covGroup_smul_apply, inner_smul_smul, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_comm (X k)]
  ring

instance : MeasurableConstSMul (CovGroup n p) (Fin p → E n) where
  measurable_const_smul g := by
    refine Continuous.measurable ?_
    refine continuous_pi fun j ↦ ?_
    simp only [covGroup_smul_apply]
    exact (continuous_const_smul g.1).comp (continuous_finsetSum _ fun k _ ↦ by fun_prop)

/-- `p × p` matrices, on which `O(n) × GL(p)` acts through `GL(p)` by congruence `M ↦ B M Bᵀ`:
the space of covariance estimates. -/
def CovMatrix (p : ℕ) : Type := Matrix (Fin p) (Fin p) ℝ

namespace CovMatrix

/-- The underlying matrix. -/
def toMatrix : CovMatrix p ≃ Matrix (Fin p) (Fin p) ℝ := Equiv.refl _

instance : MeasurableSpace (CovMatrix p) :=
  inferInstanceAs (MeasurableSpace (Matrix (Fin p) (Fin p) ℝ))

/-- `O(n) × GL(p)` acts on covariance estimates by congruence. -/
instance instMulAction : MulAction (CovGroup n p) (CovMatrix p) where
  smul g M := toMatrix.symm ((g.2 : Matrix (Fin p) (Fin p) ℝ) * toMatrix M *
    (g.2 : Matrix (Fin p) (Fin p) ℝ)ᵀ)
  one_smul M := by
    change toMatrix.symm (((1 : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) * toMatrix M *
      ((1 : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ)ᵀ) = M
    simp [toMatrix]
    rfl
  mul_smul g h M := by
    change toMatrix.symm (((g.2 * h.2 : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) * toMatrix M *
      ((g.2 * h.2 : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ)ᵀ) = toMatrix.symm
      ((g.2 : Matrix (Fin p) (Fin p) ℝ) * toMatrix (toMatrix.symm
        ((h.2 : Matrix (Fin p) (Fin p) ℝ) * toMatrix M * (h.2 : Matrix (Fin p) (Fin p) ℝ)ᵀ)) *
        (g.2 : Matrix (Fin p) (Fin p) ℝ)ᵀ)
    simp only [Units.val_mul, transpose_mul, Equiv.apply_symm_apply, Matrix.mul_assoc]

theorem toMatrix_smul (g : CovGroup n p) (M : CovMatrix p) :
    toMatrix (g • M) = (g.2 : Matrix (Fin p) (Fin p) ℝ) * toMatrix M *
      (g.2 : Matrix (Fin p) (Fin p) ℝ)ᵀ := rfl

end CovMatrix

open CovMatrix

/-- The parameter `A ∈ GL(p)` (with covariance `Σ = A Aᵀ`), acted on by `(Q, B) • A = B A`. -/
instance instMulActionCovGroupGL : MulAction (CovGroup n p) (GL (Fin p) ℝ) :=
  MulAction.compHom _ (MonoidHom.snd (O n) (GL (Fin p) ℝ))

theorem covGroup_smul_GL (g : CovGroup n p) (A : GL (Fin p) ℝ) : g • A = g.2 * A := rfl

instance : MulAction.IsPretransitive (CovGroup n p) (GL (Fin p) ℝ) :=
  ⟨fun A B ↦ ⟨((1 : O n), B * A⁻¹), by rw [covGroup_smul_GL, inv_mul_cancel_right]⟩⟩

/-- **The loss** `‖A⁻¹ M A⁻ᵀ - I‖²` (sum of squared entries) for estimating `Σ = A Aᵀ` by `M`. For a
symmetric `M` this is `tr ((M Σ⁻¹ - I)²)`. -/
def covLoss (A : GL (Fin p) ℝ) (M : CovMatrix p) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ i, ∑ j, ((((A⁻¹ : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) * toMatrix M *
    ((A⁻¹ : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ)ᵀ - 1) i j) ^ 2)

theorem isInvariantLoss_covLoss : IsInvariantLoss (CovGroup n p) (covLoss (p := p)) :=
  fun g A M ↦ by
    have h1 : ((g.2⁻¹ : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) *
        (g.2 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h2 : (g.2 : Matrix (Fin p) (Fin p) ℝ)ᵀ *
        ((g.2⁻¹ : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ)ᵀ = 1 := by
      rw [← transpose_mul, h1, transpose_one]
    have key : (((g • A)⁻¹ : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) * toMatrix (g • M) *
        (((g • A)⁻¹ : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ)ᵀ =
        ((A⁻¹ : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) * toMatrix M *
          ((A⁻¹ : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ)ᵀ := by
      rw [covGroup_smul_GL, toMatrix_smul, _root_.mul_inv_rev, Units.val_mul, transpose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((g.2⁻¹ : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ), h1,
        Matrix.one_mul, ← Matrix.mul_assoc (g.2 : Matrix (Fin p) (Fin p) ℝ)ᵀ, h2, Matrix.one_mul]
    simp only [covLoss]
    rw [key]

/-- **The model**: the data matrix is `X = Z Aᵀ` with `Z` an `n × p` Gaussian matrix, so that the
rows of `X` are independent `N(0, A Aᵀ)` observations. -/
def covFamily (A : GL (Fin p) ℝ) : Measure (Fin p → E n) :=
  (gaussianFrame n p).map fun Z ↦ ((1 : O n), A) • Z

theorem covGroup_smul_fst_one (Q : O n) (Z : Fin p → E n) :
    ((Q, (1 : GL (Fin p) ℝ)) : CovGroup n p) • Z = Q • Z := by
  funext j
  simp [covGroup_smul_apply, Matrix.one_apply]

theorem isEquivariantFamily_covFamily :
    IsEquivariantFamily (CovGroup n p) (covFamily (n := n) (p := p)) := fun g A ↦ by
  rw [covFamily, covFamily, Measure.map_map (measurable_const_smul g) (measurable_const_smul _)]
  have h : ((fun Z : Fin p → E n ↦ g • Z) ∘ fun Z ↦ ((1 : O n), A) • Z) =
      (fun Z ↦ ((1 : O n), g • A) • Z) ∘
        (fun Z ↦ ((g.1, (1 : GL (Fin p) ℝ)) : CovGroup n p) • Z) := by
    funext Z
    simp only [Function.comp_apply, smul_smul, covGroup_smul_GL]
    congr 1
    ext <;> simp
  rw [h, ← Measure.map_map (measurable_const_smul _) (measurable_const_smul _)]
  simp_rw [covGroup_smul_fst_one]
  rw [MeasureTheory.map_smul g.1]

theorem isInvariantDecisionProblem_cov :
    IsInvariantDecisionProblem (CovGroup n p) (covFamily (n := n) (p := p)) covLoss :=
  ⟨isEquivariantFamily_covFamily, isInvariantLoss_covLoss⟩

theorem covFamily_one : covFamily (n := n) (p := p) 1 = gaussianFrame n p := by
  have h : (fun Z : Fin p → E n ↦ (((1 : O n), (1 : GL (Fin p) ℝ)) : CovGroup n p) • Z) = id := by
    funext Z
    exact one_smul (CovGroup n p) Z
  rw [covFamily, h, Measure.map_id]

/-! ### Equivariant estimators are multiples of `XᵀX` -/

theorem orthonormal_stdFrame (hp : p ≤ n) : Orthonormal ℝ (stdFrame (n := n) hp) := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp _ (Fin.castLE_injective hp)
  convert h using 1
  funext j
  simp [stdFrame, stdVec, EuclideanSpace.basisFun_apply]

theorem gram_stdFrame (hp : p ≤ n) : gram ℝ (stdFrame (n := n) hp) = 1 := by
  ext i j
  simp [gram, orthonormal_iff_ite.1 (orthonormal_stdFrame hp), Matrix.one_apply]

/-- An orthogonal `p × p` matrix as an element of `GL(p)`. -/
def orthToGL (R : O p) : GL (Fin p) ℝ := Unitary.toUnits R

theorem coe_orthToGL (R : O p) : ((orthToGL R : GL (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) = R :=
  rfl

/-- Every `R ∈ O(p)` is paired with some `Q ∈ O(n)` so that `(Q, R)` fixes the standard frame:
`Q E₀ Rᵀ = E₀`. -/
theorem exists_smul_stdFrame_eq (hp : p ≤ n) (R : O p) :
    ∃ Q : O n, ((Q, orthToGL R) : CovGroup n p) • stdFrame hp = stdFrame hp := by
  set F : Fin p → E n := fun j ↦ ∑ k, (R : Matrix (Fin p) (Fin p) ℝ) j k • stdFrame hp k
  have hF : Orthonormal ℝ F := by
    rw [orthonormal_iff_ite]
    intro i j
    have hR := congrFun (congrFun (mem_unitaryGroup_iff.1 R.property) i) j
    simp only [Matrix.mul_apply, star_apply, star_trivial, Matrix.one_apply] at hR
    simp only [F, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.1 (orthonormal_stdFrame hp), mul_ite, mul_one, mul_zero]
    rw [← hR]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  obtain ⟨Q₁, hQ₁⟩ := exists_smul_frame_eq hp hF
  refine ⟨Q₁⁻¹, funext fun j ↦ ?_⟩
  rw [covGroup_smul_apply, coe_orthToGL]
  change Q₁⁻¹ • F j = stdFrame hp j
  rw [← hQ₁ j, inv_smul_smul]
  rfl

/-- The value of an equivariant estimator at the standard frame commutes with `O(p)`. -/
theorem conj_eq_of_isEquivariantMap (hp : p ≤ n) {δ : (Fin p → E n) → CovMatrix p}
    (hδ : IsEquivariantMap (CovGroup n p) δ) (R : O p) :
    (R : Matrix (Fin p) (Fin p) ℝ) * toMatrix (δ (stdFrame hp)) *
      (R : Matrix (Fin p) (Fin p) ℝ)ᵀ = toMatrix (δ (stdFrame hp)) := by
  obtain ⟨Q, hQ⟩ := exists_smul_stdFrame_eq hp R
  have h := congrArg toMatrix (hδ (Q, orthToGL R) (stdFrame hp))
  rw [hQ, toMatrix_smul, coe_orthToGL] at h
  exact h.symm

/-- **Every equivariant estimator is a multiple of `XᵀX`** on data of full column rank:
`δ X = c XᵀX` with `c` the diagonal entry of `δ` at the standard frame. -/
theorem eq_smul_gram_of_isEquivariantMap (hp : p ≤ n) (hp0 : 0 < p)
    {δ : (Fin p → E n) → CovMatrix p} (hδ : IsEquivariantMap (CovGroup n p) δ)
    {X : Fin p → E n} (hX : LinearIndependent ℝ X) :
    toMatrix (δ X) = toMatrix (δ (stdFrame hp)) ⟨0, hp0⟩ ⟨0, hp0⟩ • gram ℝ X := by
  have hM := eq_smul_one_of_forall_conj (conj_eq_of_isEquivariantMap hp hδ) ⟨0, hp0⟩
  -- the square root of the Gram matrix
  have hG := posDef_gram_of_linearIndependent hX
  set G := gram ℝ X with hGdef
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
  set S' : GL (Fin p) ℝ := Matrix.nonsingInvUnit S hunit
  have hS' : (S' : Matrix (Fin p) (Fin p) ℝ) = S := rfl
  -- `X = Q E₀ Sᵀ` with `Q` from the polar factor
  obtain ⟨Q, hQ⟩ := exists_smul_frame_eq hp (orthonormal_polar hX)
  have hXeq : X = ((Q, S') : CovGroup n p) • stdFrame hp := by
    funext j
    rw [covGroup_smul_apply, hS', smul_sum_smul]
    have hQk (k : Fin p) : Q • stdFrame hp k = polar X k := hQ k
    have hinv : invSqrt (gram ℝ X) = S⁻¹ := rfl
    simp_rw [hQk, polar, hinv, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcoef (l : Fin p) : ∑ k, S j k * S⁻¹ l k = if l = j then 1 else 0 := by
      have h1 := congrFun (congrFun (nonsing_inv_mul S hunit) l) j
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, ← Matrix.transpose_apply S k j, hSsym]
    simp_rw [← Finset.sum_smul, hcoef, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  conv_lhs => rw [hXeq, hδ, toMatrix_smul, hM]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  change _ • ((S' : Matrix (Fin p) (Fin p) ℝ) * (S' : Matrix (Fin p) (Fin p) ℝ)ᵀ) = _
  rw [hS', hSsym, hSS]

/-! ### Moments of the Gram matrix of a Gaussian matrix -/

theorem integrable_norm_sq_stdGaussian :
    Integrable (fun x : E n ↦ ‖x‖ ^ 2) (stdGaussian (E n)) := by
  rw [integrable_stdGaussian_iff (by fun_prop)]
  simp_rw [norm_sq_toLp]
  exact integrable_finsetSum _ fun i _ ↦ by
    simpa using integrable_coord_mul (n := n) (a := 2) (b := 0) i i

theorem integrable_norm_pow_four_stdGaussian :
    Integrable (fun x : E n ↦ ‖x‖ ^ 4) (stdGaussian (E n)) := by
  rw [integrable_stdGaussian_iff (by fun_prop)]
  simp_rw [show ∀ x : E n, ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 from fun x ↦ by ring, norm_sq_toLp, sq,
    Finset.sum_mul_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_coord_mul (a := 2) (b := 2) i j).congr
      (Filter.Eventually.of_forall fun y ↦ by simp [sq])

theorem integral_frame_comp (i : Fin p) {f : E n → ℝ}
    (hf : AEStronglyMeasurable f (stdGaussian (E n))) :
    ∫ Z, f (Z i) ∂gaussianFrame n p = ∫ x, f x ∂stdGaussian (E n) := by
  have h := (measurePreserving_eval (fun _ : Fin p ↦ stdGaussian (E n)) i).map_eq
  rw [← h, integral_map (measurable_pi_apply i).aemeasurable]
  rwa [h]

theorem integrable_frame_comp (i : Fin p) {f : E n → ℝ} (hf : Integrable f (stdGaussian (E n))) :
    Integrable (fun Z ↦ f (Z i)) (gaussianFrame n p) := by
  rw [← (measurePreserving_eval (fun _ : Fin p ↦ stdGaussian (E n)) i).map_eq] at hf
  exact hf.comp_measurable (measurable_pi_apply i)

/-- Two distinct columns of a Gaussian matrix are independent. -/
theorem map_pair_gaussianFrame {i j : Fin p} (hij : i ≠ j) :
    (gaussianFrame n p).map (fun Z ↦ (Z i, Z j)) =
      (stdGaussian (E n)).prod (stdGaussian (E n)) := by
  have h := iIndepFun_pi (μ := fun _ : Fin p ↦ stdGaussian (E n)) (X := fun _ x ↦ x)
    (fun _ ↦ aemeasurable_id)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 (h.indepFun hij),
    (measurePreserving_eval (fun _ : Fin p ↦ stdGaussian (E n)) i).map_eq,
    (measurePreserving_eval (fun _ : Fin p ↦ stdGaussian (E n)) j).map_eq]

theorem integrable_inner_sq_prod :
    Integrable (fun q : E n × E n ↦ inner ℝ q.1 q.2 ^ 2)
      ((stdGaussian (E n)).prod (stdGaussian (E n))) := by
  refine (integrable_norm_sq_stdGaussian.mul_prod integrable_norm_sq_stdGaussian).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem integral_inner_sq_gaussianFrame {i j : Fin p} (hij : i ≠ j) :
    ∫ Z, inner ℝ (Z i) (Z j) ^ 2 ∂gaussianFrame n p = n := by
  have hm : AEMeasurable (fun Z : Fin p → E n ↦ (Z i, Z j)) (gaussianFrame n p) := by fun_prop
  rw [← integral_map (φ := fun Z : Fin p → E n ↦ (Z i, Z j)) (f := fun q ↦ inner ℝ q.1 q.2 ^ 2)
    hm (by fun_prop), map_pair_gaussianFrame hij, integral_prod _ integrable_inner_sq_prod]
  have h (x : E n) : ∫ y, inner ℝ x y ^ 2 ∂stdGaussian (E n) = ‖x‖ ^ 2 := by
    rw [← integral_inner_sq_stdGaussian x]
    congr 1
    funext y
    rw [real_inner_comm]
  simp only [h]
  exact integral_norm_sq_stdGaussian

theorem integrable_inner_sq_gaussianFrame (i j : Fin p) :
    Integrable (fun Z : Fin p → E n ↦ inner ℝ (Z i) (Z j) ^ 2) (gaussianFrame n p) := by
  by_cases hij : i = j
  · subst hij
    simp_rw [real_inner_self_eq_norm_sq, ← pow_mul]
    exact integrable_frame_comp i integrable_norm_pow_four_stdGaussian
  · have h := integrable_inner_sq_prod (n := n)
    rw [← map_pair_gaussianFrame hij] at h
    exact h.comp_measurable (by fun_prop)

theorem integral_gram_sq_gaussianFrame (i j : Fin p) :
    ∫ Z, gram ℝ Z i j ^ 2 ∂gaussianFrame n p = if i = j then (n : ℝ) * (n + 2) else (n : ℝ) := by
  simp only [gram, of_apply]
  split_ifs with hij
  · subst hij
    simp_rw [real_inner_self_eq_norm_sq, ← pow_mul]
    rw [integral_frame_comp i (f := fun x ↦ ‖x‖ ^ (2 * 2)) (by fun_prop)]
    exact integral_norm_pow_four_stdGaussian (n := n)
  · exact integral_inner_sq_gaussianFrame hij

theorem integral_gram_diag_gaussianFrame (i : Fin p) :
    ∫ Z, gram ℝ Z i i ∂gaussianFrame n p = n := by
  simp only [gram, of_apply, real_inner_self_eq_norm_sq]
  rw [integral_frame_comp i (f := fun x ↦ ‖x‖ ^ 2) (by fun_prop)]
  exact integral_norm_sq_stdGaussian

theorem integrable_gram_diag_gaussianFrame (i : Fin p) :
    Integrable (fun Z : Fin p → E n ↦ gram ℝ Z i i) (gaussianFrame n p) := by
  simp only [gram, of_apply, real_inner_self_eq_norm_sq]
  exact integrable_frame_comp i integrable_norm_sq_stdGaussian

/-! ### Risks, the minimum risk equivariant estimator, and domination of `S / n` -/

/-- The estimator `c XᵀX` of the covariance matrix. -/
def scaledGram (c : ℝ) (X : Fin p → E n) : CovMatrix p := toMatrix.symm (c • gram ℝ X)

theorem measurable_scaledGram (c : ℝ) : Measurable (scaledGram (n := n) (p := p) c) := by
  change Measurable fun X : Fin p → E n ↦ (c • gram ℝ X : Matrix (Fin p) (Fin p) ℝ)
  exact (continuous_gram.const_smul c).measurable

theorem isEquivariantMap_scaledGram (c : ℝ) :
    IsEquivariantMap (CovGroup n p) (scaledGram (n := n) (p := p) c) := fun g X ↦ by
  apply toMatrix.injective
  rw [toMatrix_smul]
  simp only [scaledGram, Equiv.apply_symm_apply, gram_covGroup_smul, Matrix.mul_smul,
    Matrix.smul_mul]

theorem covLoss_one (M : CovMatrix p) :
    covLoss 1 M = ENNReal.ofReal (∑ i, ∑ j, ((toMatrix M - 1) i j) ^ 2) := by
  simp [covLoss]

/-- The squared error of `c G` is a quadratic in `c`. -/
theorem sum_sq_smul_sub_one (c : ℝ) (G : Matrix (Fin p) (Fin p) ℝ) :
    ∑ i, ∑ j, ((c • G - 1) i j) ^ 2 = c ^ 2 * ∑ i, ∑ j, G i j ^ 2 - 2 * c * ∑ i, G i i + p := by
  have h (i j : Fin p) : ((c • G - 1) i j) ^ 2 = c ^ 2 * G i j ^ 2 -
      2 * c * (if i = j then G i j else 0) + (if i = j then 1 else 0) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

/-- **The risk of `c XᵀX`** is `c² n p (n + p + 1) - 2 c n p + p`, at every parameter. -/
theorem risk_scaledGram (c : ℝ) (A : GL (Fin p) ℝ) :
    risk covLoss covFamily (scaledGram (n := n) c) A =
      ENNReal.ofReal (c ^ 2 * (n * p * (n + p + 1)) - 2 * c * (n * p) + p) := by
  rw [isInvariantDecisionProblem_cov.risk_eq_of_isPretransitive (isEquivariantMap_scaledGram c) A 1,
    risk, covFamily_one]
  simp_rw [covLoss_one, scaledGram, Equiv.apply_symm_apply]
  have hsq (i j : Fin p) :
      Integrable (fun X : Fin p → E n ↦ gram ℝ X i j ^ 2) (gaussianFrame n p) :=
    integrable_inner_sq_gaussianFrame i j
  have hA : Integrable (fun X : Fin p → E n ↦ ∑ i, ∑ j, gram ℝ X i j ^ 2) (gaussianFrame n p) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hsq i j
  have hB : Integrable (fun X : Fin p → E n ↦ ∑ i, gram ℝ X i i) (gaussianFrame n p) :=
    integrable_finsetSum _ fun i _ ↦ integrable_gram_diag_gaussianFrame i
  have hint : Integrable (fun X : Fin p → E n ↦ ∑ i, ∑ j, ((c • gram ℝ X - 1) i j) ^ 2)
      (gaussianFrame n p) := by
    simp_rw [sum_sq_smul_sub_one]
    exact ((hA.const_mul _).sub (hB.const_mul _)).add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun X ↦ by positivity)]
  congr 1
  have hIA : ∫ X, ∑ i, ∑ j, gram ℝ X i j ^ 2 ∂gaussianFrame n p = n * p * (n + p + 1) := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hsq i j]
    rw [Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hsq i j]
    simp_rw [integral_gram_sq_gaussianFrame]
    have hs (i : Fin p) :
        ∑ j, (if i = j then (n : ℝ) * (n + 2) else n) = n * (n + 2) + (p - 1) * n := by
      have h : ∀ j, (if i = j then (n : ℝ) * (n + 2) else n) =
          n + if i = j then (n : ℝ) * (n + 1) else 0 := by
        intro j; split_ifs <;> ring
      simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hIB : ∫ X, ∑ i, gram ℝ X i i ∂gaussianFrame n p = n * p := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_gram_diag_gaussianFrame i]
    simp_rw [integral_gram_diag_gaussianFrame, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [sum_sq_smul_sub_one]
  have h1 : Integrable (fun X : Fin p → E n ↦ c ^ 2 * ∑ i, ∑ j, gram ℝ X i j ^ 2)
      (gaussianFrame n p) := hA.const_mul _
  have h2 : Integrable (fun X : Fin p → E n ↦ 2 * c * ∑ i, gram ℝ X i i) (gaussianFrame n p) :=
    hB.const_mul _
  have h12 : Integrable (fun X : Fin p → E n ↦ c ^ 2 * ∑ i, ∑ j, gram ℝ X i j ^ 2 -
      2 * c * ∑ i, gram ℝ X i i) (gaussianFrame n p) := h1.sub h2
  rw [integral_add h12 (integrable_const _), integral_sub h1 h2, integral_const_mul,
    integral_const_mul, hIA, hIB, integral_const, probReal_univ, one_smul]

/-- The minimum risk is attained by `c = 1 / (n + p + 1)`. -/
theorem quadratic_le (hn : 0 < n) (hp0 : 0 < p) (c : ℝ) :
    (1 / (n + p + 1 : ℝ)) ^ 2 * (n * p * (n + p + 1)) - 2 * (1 / (n + p + 1)) * (n * p) + p ≤
      c ^ 2 * (n * p * (n + p + 1)) - 2 * c * (n * p) + p := by
  have hN : (0 : ℝ) < n + p + 1 := by positivity
  have hnp : (0 : ℝ) < n * p := by positivity
  have key : c ^ 2 * (n * p * (n + p + 1)) - 2 * c * (n * p) + p -
      ((1 / (n + p + 1 : ℝ)) ^ 2 * (n * p * (n + p + 1)) - 2 * (1 / (n + p + 1)) * (n * p) + p) =
      n * p * (n + p + 1) * (c - 1 / (n + p + 1)) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ n * p * (n + p + 1) * (c - 1 / (n + p + 1 : ℝ)) ^ 2 := by positivity
  linarith

/-- **`XᵀX / (n + p + 1)` is the minimum risk equivariant estimator of the covariance matrix**
(Eaton; James and Stein), for the loss `‖Σ^(-1/2) M Σ^(-1/2) - I‖²` and the group `O(n) × GL(p)`,
from `n ≥ p` independent `N(0, Σ)` observations. -/
theorem isMRE_scaledGram (hp : p ≤ n) (hp0 : 0 < p) :
    IsMRE (CovGroup n p) covLoss covFamily (scaledGram (n := n) (p := p) (1 / (n + p + 1))) where
  measurable := measurable_scaledGram _
  equivariant := isEquivariantMap_scaledGram _
  risk_le δ hδm hδe A := by
    set c := toMatrix (δ (stdFrame hp)) ⟨0, hp0⟩ ⟨0, hp0⟩
    have hrisk : risk covLoss covFamily δ A = risk covLoss covFamily (scaledGram (n := n) c) A := by
      rw [isInvariantDecisionProblem_cov.risk_eq_of_isPretransitive hδe A 1,
        isInvariantDecisionProblem_cov.risk_eq_of_isPretransitive (isEquivariantMap_scaledGram c)
          A 1, risk, risk, covFamily_one]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_linearIndependent_gaussianFrame p hp] with X hX
      have h : δ X = scaledGram c X := toMatrix.injective (by
        rw [scaledGram, Equiv.apply_symm_apply]
        exact eq_smul_gram_of_isEquivariantMap hp hp0 hδe hX)
      rw [h]
    rw [hrisk, risk_scaledGram, risk_scaledGram]
    exact ENNReal.ofReal_le_ofReal (quadratic_le (by omega) hp0 c)

/-- The MRE estimator has constant risk `p (p + 1) / (n + p + 1)`. -/
theorem risk_scaledGram_mre (hn : 0 < n) (A : GL (Fin p) ℝ) :
    risk covLoss covFamily (scaledGram (n := n) (p := p) (1 / (n + p + 1))) A =
      ENNReal.ofReal (p * (p + 1) / (n + p + 1)) := by
  rw [risk_scaledGram]
  congr 1
  have hN : (n + p + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The usual estimator `XᵀX / n` (the maximum likelihood estimator of `Σ`) has constant risk
`p (p + 1) / n`. -/
theorem risk_scaledGram_div (hn : 0 < n) (A : GL (Fin p) ℝ) :
    risk covLoss covFamily (scaledGram (n := n) (p := p) (1 / n)) A =
      ENNReal.ofReal (p * (p + 1) / n) := by
  rw [risk_scaledGram]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- **The MRE estimator strictly dominates `XᵀX / n`**: `p (p + 1) / (n + p + 1) < p (p + 1) / n`
at every parameter. -/
theorem risk_mre_lt_risk_div (hp : p ≤ n) (hp0 : 0 < p) (A : GL (Fin p) ℝ) :
    risk covLoss covFamily (scaledGram (n := n) (p := p) (1 / (n + p + 1))) A <
      risk covLoss covFamily (scaledGram (n := n) (p := p) (1 / n)) A := by
  have hn : 0 < n := by omega
  rw [risk_scaledGram_mre hn, risk_scaledGram_div hn, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have hpp : (0 : ℝ) < p * (p + 1) := by positivity
  have : (0 : ℝ) < p := by positivity
  exact div_lt_div_of_pos_left hpp (by positivity) (by linarith)

end ProbabilityTheory.OrthogonalGroup
