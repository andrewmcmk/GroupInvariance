/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.Amenability
public import Statlib.Invariance.TransformationFamilies
public import Statlib.ForMathlib.MeasureTheory.Komlos
public import Mathlib.Topology.EMetricSpace.Weak

/-!
# The Hunt–Stein theorem

Let `G` act on the sample space `Ω` and the parameter space `Θ`, and let `P : Θ → Measure Ω` be a
group transformation family of probability measures, dominated by an s-finite measure `μ`. If `G`
carries an asymptotically right invariant sequence of probability measures `νₖ` (as amenable
groups such as `ℝⁿ`, the affine group, or any compact group do), then

**for every critical function `φ` (measurable, with values in `[0, 1]`) there is an almost
invariant critical function `ψ` with**

  `inf_g E_{g θ} φ ≤ E_θ ψ ≤ sup_g E_{g θ} φ`   for every `θ`.

This is the Hunt–Stein theorem in the form of Lehmann, *Testing Statistical Hypotheses* (1959),
§8.5 (quoted in Eaton and George, *Charles Stein and invariance*, 2021, Thm 2.1). In particular, if
the hypothesis `Θ₀` and the alternative `Θ₁` are invariant, then `ψ` has the same size as `φ` or
smaller, and minimum power over `Θ₁` at least that of `φ`: in an invariant testing problem nothing
is lost by restricting to (almost) invariant tests, and a maximin invariant test is maximin.

Only critical functions appear: the theorem does not use the Neyman–Pearson lemma or any other
testing theory.

## Proof

* **Averaging.** `ψₖ x = ∫ φ (g • x) dνₖ(g)` is a critical function, and by Tonelli and
  equivariance `E_θ ψₖ = ∫ E_{g θ} φ dνₖ(g)`, which lies between the infimum and the supremum of
  `E_{g θ} φ` over the orbit.
* **Near invariance.** `ψₖ (h • x) - ψₖ x → 0` for every `x` and `h`, by asymptotic right
  invariance applied to the function `g ↦ φ (g • x)`.
* **Limit.** Lehmann takes a weak* limit point of `ψₖ`. We use instead the Komlós lemma
  (`komlos_ennreal`): forward convex combinations `Yₙ` of the `ψₖ` converge `μ`-almost everywhere.
  The two properties above are preserved by convex combinations, and pass to the limit by
  dominated convergence; no separability of the σ-algebra is needed.
* **Almost invariance.** Off a `μ`-null set `N` the limit exists; since `P θ (h⁻¹ • N) =
  P (h • θ) N = 0`, no quasi-invariance of `μ` is needed.

## Main definitions

* `IsAlmostInvariant G P ψ`: for every `g` and `θ`, `ψ (g • x) = ψ x` for `P θ`-almost every `x`.

## Main statements

* `exists_isAlmostInvariant_iInf_le_lintegral_le_iSup`: the Hunt–Stein theorem, orbitwise form.
* `exists_isAlmostInvariant_of_smul_mem`: the form for invariant hypotheses and alternatives:
  the size does not increase and the minimum power does not decrease.
* `iInf_lintegral_le_of_forall_isAlmostInvariant`: a test that is maximin among almost invariant
  tests is maximin among all tests.
* `IsAlmostInvariant.exists_isInvariantStatistic_ae_eq`: if right translations preserve the null
  sets of a probability measure on `G` (for example one equivalent to a Haar measure), every almost
  invariant function agrees `P θ`-a.e., for all `θ`, with an invariant one (Lehmann and Romano,
  Thm 6.5.1).
* `exists_isInvariantStatistic_iInf_le_lintegral_le_iSup`: hence, for groups with a nonzero
  s-finite left invariant measure, the Hunt–Stein test can be taken exactly invariant;
  `exists_isInvariantStatistic_of_smul_mem` is the corresponding form for invariant testing
  problems.

Location families are covered by the translation group `Multiplicative ℝ`.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable (G : Type*) {Θ Ω : Type*} [MeasurableSpace Ω]

/-- A function `ψ` on the sample space is *almost invariant* for the family `P` under the action
of `G` if for every `g` and `θ`, `ψ (g • x) = ψ x` for `P θ`-almost every `x`. The null sets are
those of the family, not of a dominating measure. -/
def IsAlmostInvariant [Group G] [MulAction G Ω] (P : Θ → Measure Ω) (ψ : Ω → ℝ≥0∞) : Prop :=
  ∀ (g : G) (θ : Θ), (fun x ↦ ψ (g • x)) =ᵐ[P θ] ψ

variable {G} [Group G] [MeasurableSpace G] [MulAction G Ω] [MulAction G Θ]

section Averaging

variable [MeasurableSMul₂ G Ω]

/-- The average `x ↦ ∫ φ (g • x) dν(g)` of a measurable function over the orbit is measurable. -/
theorem measurable_lintegral_smul (ν : Measure G) [SFinite ν] {φ : Ω → ℝ≥0∞}
    (hφ : Measurable φ) : Measurable fun x ↦ ∫⁻ g, φ (g • x) ∂ν :=
  (hφ.comp (measurable_snd.smul measurable_fst)).lintegral_prod_right'

/-- **Averaging over the group.** In a group transformation family, the expectation of the
average `∫ φ (g • x) dν(g)` is the average over `ν` of the expectations `E_{g θ} φ`. -/
theorem IsEquivariantFamily.lintegral_lintegral_smul {P : Θ → Measure Ω}
    (hP : IsEquivariantFamily G P) [∀ θ, SFinite (P θ)] (ν : Measure G) [SFinite ν]
    {φ : Ω → ℝ≥0∞} (hφ : Measurable φ) (θ : Θ) :
    ∫⁻ x, ∫⁻ g, φ (g • x) ∂ν ∂P θ = ∫⁻ g, ∫⁻ x, φ x ∂P (g • θ) ∂ν := by
  have hm : Measurable (Function.uncurry fun x (g : G) ↦ φ (g • x)) :=
    hφ.comp (measurable_snd.smul measurable_fst)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun g ↦ ?_
  rw [hP g θ, lintegral_map hφ (measurable_const_smul g)]

end Averaging

theorem _root_.ENNReal.le_add_ofReal_abs_sub {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    a ≤ b + ENNReal.ofReal |a.toReal - b.toReal| := by
  lift a to NNReal using ha; lift b to NNReal using hb
  simpa [edist_dist, NNReal.dist_eq] using ENNReal.le_add_edist (a : ℝ≥0∞) b

section HuntStein

variable [MeasurableMul G] [MeasurableSMul₂ G Ω]

/-- **The Hunt–Stein theorem** (Lehmann's form). Let `P` be a group transformation family of
probability measures dominated by an s-finite measure, and let `G` carry an asymptotically right
invariant sequence of probability measures. Then for every critical function `φ` there is an almost
invariant critical function `ψ` with `inf_g E_{g θ} φ ≤ E_θ ψ ≤ sup_g E_{g θ} φ` for every `θ`. -/
theorem exists_isAlmostInvariant_iInf_le_lintegral_le_iSup {P : Θ → Measure Ω}
    (hP : IsEquivariantFamily G P) [∀ θ, IsProbabilityMeasure (P θ)] (μ : Measure Ω) [SFinite μ]
    (hPμ : ∀ θ, P θ ≪ μ) {ν : ℕ → Measure G} (hν : IsAsympRightInvariant ν)
    {φ : Ω → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1) :
    ∃ ψ : Ω → ℝ≥0∞, Measurable ψ ∧ (∀ x, ψ x ≤ 1) ∧ IsAlmostInvariant G P ψ ∧
      ∀ θ, (⨅ g : G, ∫⁻ x, φ x ∂P (g • θ)) ≤ ∫⁻ x, ψ x ∂P θ ∧
        ∫⁻ x, ψ x ∂P θ ≤ ⨆ g : G, ∫⁻ x, φ x ∂P (g • θ) := by
  have : ∀ k, IsProbabilityMeasure (ν k) := hν.isProbabilityMeasure
  set lo : Θ → ℝ≥0∞ := fun θ ↦ ⨅ g : G, ∫⁻ x, φ x ∂P (g • θ)
  set hi : Θ → ℝ≥0∞ := fun θ ↦ ⨆ g : G, ∫⁻ x, φ x ∂P (g • θ)
  /- Step 1: the averages `avg k x = ∫ φ (g • x) dνₖ(g)` are critical functions whose expectations
  lie between `lo` and `hi`. -/
  set avg : ℕ → Ω → ℝ≥0∞ := fun k x ↦ ∫⁻ g, φ (g • x) ∂ν k
  have havg_m (k : ℕ) : Measurable (avg k) := measurable_lintegral_smul _ hφ
  have havg_1 (k : ℕ) (x : Ω) : avg k x ≤ 1 :=
    (lintegral_mono fun g ↦ hφ1 _).trans_eq (by simp)
  have havg_E (k : ℕ) (θ : Θ) : lo θ ≤ ∫⁻ x, avg k x ∂P θ ∧ ∫⁻ x, avg k x ∂P θ ≤ hi θ := by
    simp only [avg]
    rw [hP.lintegral_lintegral_smul _ hφ]
    exact ⟨iInf_le_lintegral _, lintegral_le_iSup _⟩
  /- Step 2: near invariance. `d j x h = |avg j (h • x) - avg j x| → 0`, hence so does its tail
  supremum `ε n x h`. -/
  set d : ℕ → Ω → G → ℝ≥0∞ := fun j x h ↦
    ENNReal.ofReal |(avg j (h • x)).toReal - (avg j x).toReal|
  set ε : ℕ → Ω → G → ℝ≥0∞ := fun n x h ↦ ⨆ (j) (_ : n ≤ j), d j x h
  have hne (j : ℕ) (x : Ω) : avg j x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (havg_1 j x)
  have hd_le (j : ℕ) (x : Ω) (h : G) :
      avg j (h • x) ≤ avg j x + d j x h ∧ avg j x ≤ avg j (h • x) + d j x h := by
    refine ⟨ENNReal.le_add_ofReal_abs_sub (hne _ _) (hne _ _), ?_⟩
    simp only [d]
    rw [abs_sub_comm]
    exact ENNReal.le_add_ofReal_abs_sub (hne _ _) (hne _ _)
  have hd_tendsto (x : Ω) (h : G) : Tendsto (fun j ↦ d j x h) atTop (𝓝 0) := by
    have key := hν.tendsto_lintegral_comp_mul_right_sub (f := fun g ↦ φ (g • x))
      (hφ.comp (measurable_smul_const x)) (fun g ↦ hφ1 _) h
    simpa [d, avg, mul_smul] using ENNReal.tendsto_ofReal key.abs
  have hε_tendsto (x : Ω) (h : G) : Tendsto (fun n ↦ ε n x h) atTop (𝓝 0) := by
    have hanti : Antitone fun n ↦ ε n x h := fun n m hnm ↦
      iSup₂_mono' fun j hj ↦ ⟨j, hnm.trans hj, le_rfl⟩
    have hlim : ⨅ n, ε n x h = 0 := by
      rw [← (hd_tendsto x h).limsup_eq, limsup_eq_iInf_iSup_of_nat]
    exact hlim ▸ tendsto_atTop_iInf hanti
  have hd_le_ε (j n : ℕ) (x : Ω) (h : G) (hnj : n ≤ j) : d j x h ≤ ε n x h :=
    le_iSup₂ (f := fun j (_ : n ≤ j) ↦ d j x h) j hnj
  /- Step 3: the Komlós lemma, with the convex sets `C n` of critical functions that satisfy the
  bounds of step 1 and the near invariance of step 2 up to `ε n`. -/
  obtain ⟨Y, Ylim, hY_mem, hYlim_m, hY_conv⟩ := komlos_ennreal havg_m μ
  set C : ℕ → Set (Ω → ℝ≥0∞) := fun n ↦ {Z | Measurable Z ∧ (∀ x, Z x ≤ 1) ∧
    (∀ θ, lo θ ≤ ∫⁻ x, Z x ∂P θ ∧ ∫⁻ x, Z x ∂P θ ≤ hi θ) ∧
    ∀ x h, Z (h • x) ≤ Z x + ε n x h ∧ Z x ≤ Z (h • x) + ε n x h}
  have hC (n : ℕ) : Convex ℝ≥0∞ (C n) := by
    intro Z₁ ⟨m₁, b₁, E₁, I₁⟩ Z₂ ⟨m₂, b₂, E₂, I₂⟩ a b _ _ hab
    have hpt (x : Ω) : (a • Z₁ + b • Z₂) x = a * Z₁ x + b * Z₂ x := rfl
    have hab' (u : ℝ≥0∞) : a * u + b * u = u := by rw [← add_mul, hab, one_mul]
    have hcomb {u₁ u₂ v₁ v₂ e : ℝ≥0∞} (h₁ : u₁ ≤ v₁ + e) (h₂ : u₂ ≤ v₂ + e) :
        a * u₁ + b * u₂ ≤ a * v₁ + b * v₂ + e :=
      calc a * u₁ + b * u₂ ≤ a * (v₁ + e) + b * (v₂ + e) := by gcongr
        _ = a * v₁ + b * v₂ + e := by rw [mul_add, mul_add, add_add_add_comm, hab']
    refine ⟨(m₁.const_smul a).add (m₂.const_smul b), fun x ↦ ?_, fun θ ↦ ?_, fun x h ↦ ?_⟩
    · rw [hpt, ← hab' 1]
      gcongr
      exacts [b₁ x, b₂ x]
    · simp only [hpt]
      rw [lintegral_add_left (m₁.const_mul a), lintegral_const_mul _ m₁,
        lintegral_const_mul _ m₂, ← hab' (lo θ), ← hab' (hi θ)]
      constructor <;> gcongr
      exacts [(E₁ θ).1, (E₂ θ).1, (E₁ θ).2, (E₂ θ).2]
    · simp only [hpt]
      exact ⟨hcomb (I₁ x h).1 (I₂ x h).1, hcomb (I₁ x h).2 (I₂ x h).2⟩
  have hgen (n : ℕ) : range (fun m ↦ avg (n + m)) ⊆ C n := by
    rintro _ ⟨m, rfl⟩
    refine ⟨havg_m _, havg_1 _, havg_E _, fun x h ↦ ?_⟩
    have := hd_le_ε (n + m) n x h (by omega)
    exact ⟨(hd_le _ x h).1.trans (by gcongr), (hd_le _ x h).2.trans (by gcongr)⟩
  have hYC (n : ℕ) : Y n ∈ C n := convexHull_min (hgen n) (hC n) (hY_mem n)
  /- Step 4: the limit `ψ = min Ylim 1` is a critical function, `Yₙ → ψ` almost everywhere for
  every `P θ`, and the bounds pass to the limit by dominated convergence. -/
  set ψ : Ω → ℝ≥0∞ := fun x ↦ min (Ylim x) 1
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n ↦ Y n x) atTop (𝓝 (ψ x)) := by
    filter_upwards [hY_conv] with x hx
    have : Ylim x ≤ 1 := le_of_tendsto' hx fun n ↦ (hYC n).2.1 x
    simpa [ψ, min_eq_left this] using hx
  have hconvP (θ : Θ) : ∀ᵐ x ∂P θ, Tendsto (fun n ↦ Y n x) atTop (𝓝 (ψ x)) :=
    (hPμ θ).ae_le hconv
  have hE (θ : Θ) : Tendsto (fun n ↦ ∫⁻ x, Y n x ∂P θ) atTop (𝓝 (∫⁻ x, ψ x ∂P θ)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ (hYC n).1)
      (fun n ↦ Eventually.of_forall fun x ↦ (hYC n).2.1 x) (by simp) (hconvP θ)
  refine ⟨ψ, hYlim_m.min measurable_const, fun x ↦ min_le_right _ _, fun h θ ↦ ?_,
    fun θ ↦ ⟨ge_of_tendsto' (hE θ) fun n ↦ ((hYC n).2.2.1 θ).1,
      le_of_tendsto' (hE θ) fun n ↦ ((hYC n).2.2.1 θ).2⟩⟩
  /- Step 5: almost invariance. Off the null set where `Yₙ` does not converge, and its preimage
  under `h •`, the near invariance passes to the limit. -/
  have h2 : ∀ᵐ x ∂P θ, Tendsto (fun n ↦ Y n (h • x)) atTop (𝓝 (ψ (h • x))) :=
    ae_of_ae_map (measurable_const_smul h).aemeasurable (hP h θ ▸ hconvP (h • θ))
  filter_upwards [hconvP θ, h2] with x hx hhx
  have hε := hε_tendsto x h
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto' hhx (by simpa using hx.add hε)
      fun n ↦ ((hYC n).2.2.2 x h).1
  · exact le_of_tendsto_of_tendsto' hx (by simpa using hhx.add hε)
      fun n ↦ ((hYC n).2.2.2 x h).2

/-- **The Hunt–Stein theorem for invariant testing problems.** If the hypothesis `Θ₀` and the
alternative `Θ₁` are invariant, then every critical function `φ` can be replaced by an almost
invariant critical function `ψ` whose size is at most that of `φ` and whose minimum power over the
alternative is at least that of `φ`. -/
theorem exists_isAlmostInvariant_of_smul_mem {P : Θ → Measure Ω}
    (hP : IsEquivariantFamily G P) [∀ θ, IsProbabilityMeasure (P θ)] (μ : Measure Ω) [SFinite μ]
    (hPμ : ∀ θ, P θ ≪ μ) {ν : ℕ → Measure G} (hν : IsAsympRightInvariant ν)
    {φ : Ω → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1) {Θ₀ Θ₁ : Set Θ}
    (hΘ₀ : ∀ g : G, ∀ θ ∈ Θ₀, g • θ ∈ Θ₀) (hΘ₁ : ∀ g : G, ∀ θ ∈ Θ₁, g • θ ∈ Θ₁) :
    ∃ ψ : Ω → ℝ≥0∞, Measurable ψ ∧ (∀ x, ψ x ≤ 1) ∧ IsAlmostInvariant G P ψ ∧
      (⨆ θ ∈ Θ₀, ∫⁻ x, ψ x ∂P θ) ≤ (⨆ θ ∈ Θ₀, ∫⁻ x, φ x ∂P θ) ∧
      (⨅ θ ∈ Θ₁, ∫⁻ x, φ x ∂P θ) ≤ ⨅ θ ∈ Θ₁, ∫⁻ x, ψ x ∂P θ := by
  obtain ⟨ψ, hψm, hψ1, hψinv, hψ⟩ :=
    exists_isAlmostInvariant_iInf_le_lintegral_le_iSup hP μ hPμ hν hφ hφ1
  refine ⟨ψ, hψm, hψ1, hψinv, iSup₂_le fun θ hθ ↦ (hψ θ).2.trans (iSup_le fun g ↦ ?_),
    le_iInf₂ fun θ hθ ↦ (le_iInf fun g ↦ ?_).trans (hψ θ).1⟩
  · exact le_iSup₂ (f := fun θ (_ : θ ∈ Θ₀) ↦ ∫⁻ x, φ x ∂P θ) (g • θ) (hΘ₀ g θ hθ)
  · exact iInf₂_le (f := fun θ (_ : θ ∈ Θ₁) ↦ ∫⁻ x, φ x ∂P θ) (g • θ) (hΘ₁ g θ hθ)

/-- **Invariant maximin tests are maximin.** In an invariant testing problem, if `ψ₀` is maximin at
level `α` among almost invariant critical functions, then no critical function of level `α`
whatsoever has larger minimum power over the alternative. -/
theorem iInf_lintegral_le_of_forall_isAlmostInvariant {P : Θ → Measure Ω}
    (hP : IsEquivariantFamily G P) [∀ θ, IsProbabilityMeasure (P θ)] (μ : Measure Ω) [SFinite μ]
    (hPμ : ∀ θ, P θ ≪ μ) {ν : ℕ → Measure G} (hν : IsAsympRightInvariant ν) {Θ₀ Θ₁ : Set Θ}
    (hΘ₀ : ∀ g : G, ∀ θ ∈ Θ₀, g • θ ∈ Θ₀) (hΘ₁ : ∀ g : G, ∀ θ ∈ Θ₁, g • θ ∈ Θ₁) {α : ℝ≥0∞}
    {ψ₀ : Ω → ℝ≥0∞} (hψ₀ : ∀ ψ : Ω → ℝ≥0∞, Measurable ψ → (∀ x, ψ x ≤ 1) →
      IsAlmostInvariant G P ψ → (⨆ θ ∈ Θ₀, ∫⁻ x, ψ x ∂P θ) ≤ α →
        (⨅ θ ∈ Θ₁, ∫⁻ x, ψ x ∂P θ) ≤ ⨅ θ ∈ Θ₁, ∫⁻ x, ψ₀ x ∂P θ)
    {φ : Ω → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1)
    (hφα : (⨆ θ ∈ Θ₀, ∫⁻ x, φ x ∂P θ) ≤ α) :
    (⨅ θ ∈ Θ₁, ∫⁻ x, φ x ∂P θ) ≤ ⨅ θ ∈ Θ₁, ∫⁻ x, ψ₀ x ∂P θ := by
  obtain ⟨ψ, hψm, hψ1, hψinv, hsize, hpow⟩ :=
    exists_isAlmostInvariant_of_smul_mem hP μ hPμ hν hφ hφ1 hΘ₀ hΘ₁
  exact hpow.trans (hψ₀ ψ hψm hψ1 hψinv (hsize.trans hφα))

end HuntStein

section Invariant

variable [MeasurableSMul₂ G Ω]

omit [MulAction G Θ] in
/-- **Almost invariant functions are equivalent to invariant ones** (Lehmann and Romano, Thm 6.5.1).
If `λ` is a probability measure on `G` whose null sets are preserved by right translations, then
every measurable almost invariant `φ` agrees `P θ`-almost everywhere, for every `θ`, with a
measurable invariant `φ'`, which inherits every upper bound of `φ`. -/
theorem IsAlmostInvariant.exists_isInvariantStatistic_ae_eq (lam : Measure G)
    [IsProbabilityMeasure lam] (hlam : ∀ h : G, QuasiMeasurePreserving (· * h) lam lam)
    {P : Θ → Measure Ω} [∀ θ, SFinite (P θ)] {φ : Ω → ℝ≥0∞} (hφ : Measurable φ)
    (hinv : IsAlmostInvariant G P φ) :
    ∃ φ' : Ω → ℝ≥0∞, Measurable φ' ∧ IsInvariantStatistic G φ' ∧
      (∀ c, (∀ x, φ x ≤ c) → ∀ x, φ' x ≤ c) ∧ ∀ θ, φ' =ᵐ[P θ] φ := by
  -- the average of `φ` over the orbit, and the set `M` where `g ↦ φ (g • x)` is a.e. constant
  set avg : Ω → ℝ≥0∞ := fun x ↦ ∫⁻ g, φ (g • x) ∂lam
  have havg : Measurable avg := measurable_lintegral_smul lam hφ
  set D : Ω → G → ℝ≥0∞ := fun x g ↦ (φ (g • x) - avg x) + (avg x - φ (g • x))
  have hD (x : Ω) (g : G) : D x g = 0 ↔ φ (g • x) = avg x := by
    simp only [D]
    rw [add_eq_zero, tsub_eq_zero_iff_le, tsub_eq_zero_iff_le, le_antisymm_iff]
  have hφs : Measurable fun p : Ω × G ↦ φ (p.2 • p.1) :=
    hφ.comp (measurable_snd.smul measurable_fst)
  have hDm : Measurable (Function.uncurry D) :=
    (hφs.sub (havg.comp measurable_fst)).add ((havg.comp measurable_fst).sub hφs)
  set M : Set Ω := {x | ∫⁻ g, D x g ∂lam = 0}
  have hMm : MeasurableSet M := hDm.lintegral_prod_right' (measurableSet_singleton 0)
  have hM (x : Ω) : x ∈ M ↔ ∀ᵐ g ∂lam, φ (g • x) = avg x := by
    have hDx : Measurable (D x) := hDm.comp measurable_prodMk_left
    exact (lintegral_eq_zero_iff hDx).trans (eventually_congr (.of_forall (hD x)))
  -- on `M`, translating `x` does not change the a.e. value
  have hshift (x : Ω) (h : G) (hx : x ∈ M) :
      (∀ᵐ g ∂lam, φ (g • h • x) = avg x) ∧ avg (h • x) = avg x := by
    have h1 : ∀ᵐ g ∂lam, φ (g • h • x) = avg x :=
      ((hlam h).ae ((hM x).1 hx)).mono fun g hg ↦ by rwa [smul_smul]
    exact ⟨h1, (lintegral_congr_ae h1).trans (by simp)⟩
  have hMinv (x : Ω) (h : G) : h • x ∈ M ↔ x ∈ M := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ (hM _).2 ?_⟩
    · obtain ⟨h1, h2⟩ := hshift (h • x) h⁻¹ hx
      rw [inv_smul_smul] at h1 h2
      exact (hM x).2 (h1.mono fun g hg ↦ hg.trans h2.symm)
    · exact (hshift x h hx).2 ▸ (hshift x h hx).1
  refine ⟨M.indicator avg, havg.indicator hMm, fun h x ↦ ?_, fun c hc x ↦ ?_, fun θ ↦ ?_⟩
  · by_cases hx : x ∈ M
    · rw [indicator_of_mem ((hMinv x h).2 hx), indicator_of_mem hx, (hshift x h hx).2]
    · rw [indicator_of_notMem (mt (hMinv x h).1 hx), indicator_of_notMem hx]
  · exact indicator_apply_le' (fun _ ↦ (lintegral_mono fun g ↦ hc _).trans_eq (by simp))
      fun _ ↦ bot_le
  · -- for `P θ`-a.e. `x`, `φ (g • x) = φ x` for `λ`-a.e. `g`, so `x ∈ M` and `avg x = φ x`
    have hset : MeasurableSet {p : Ω × G | φ (p.2 • p.1) = φ p.1} :=
      measurableSet_eq_fun hφs (hφ.comp measurable_fst)
    have h2 : ∀ᵐ x ∂P θ, ∀ᵐ g ∂lam, φ (g • x) = φ x :=
      (ae_ae_comm hset).2 (Eventually.of_forall fun g ↦ hinv g θ)
    filter_upwards [h2] with x hx
    have havgx : avg x = φ x := (lintegral_congr_ae hx).trans (by simp)
    rw [indicator_of_mem ((hM x).2 (hx.mono fun g hg ↦ hg.trans havgx.symm)), havgx]

omit [MulAction G Θ] in
/-- **Almost invariant functions are equivalent to invariant ones**, when `G` carries a nonzero
s-finite left invariant measure (for example a Haar measure on a σ-compact locally compact
group): right translations preserve its null sets. -/
theorem IsAlmostInvariant.exists_isInvariantStatistic_ae_eq_of_isMulLeftInvariant
    [MeasurableMul₂ G] [MeasurableInv G] (μG : Measure G) [SFinite μG] [NeZero μG]
    [IsMulLeftInvariant μG]
    {P : Θ → Measure Ω} [∀ θ, SFinite (P θ)] {φ : Ω → ℝ≥0∞} (hφ : Measurable φ)
    (hinv : IsAlmostInvariant G P φ) :
    ∃ φ' : Ω → ℝ≥0∞, Measurable φ' ∧ IsInvariantStatistic G φ' ∧
      (∀ c, (∀ x, φ x ≤ c) → ∀ x, φ' x ≤ c) ∧ ∀ θ, φ' =ᵐ[P θ] φ :=
  hinv.exists_isInvariantStatistic_ae_eq μG.toFinite (fun h ↦
    (quasiMeasurePreserving_mul_right μG h).mono (toFinite_absolutelyContinuous μG)
      (absolutelyContinuous_toFinite μG)) hφ

/-- **The Hunt–Stein theorem with an exactly invariant test.** If moreover `G` carries a nonzero
s-finite left invariant measure, the critical function `ψ` of the Hunt–Stein theorem can be taken
invariant: `ψ (g • x) = ψ x` for all `g` and `x`. -/
theorem exists_isInvariantStatistic_iInf_le_lintegral_le_iSup [MeasurableMul₂ G] [MeasurableInv G]
    (μG : Measure G) [SFinite μG] [NeZero μG] [IsMulLeftInvariant μG] {P : Θ → Measure Ω}
    (hP : IsEquivariantFamily G P) [∀ θ, IsProbabilityMeasure (P θ)] (μ : Measure Ω) [SFinite μ]
    (hPμ : ∀ θ, P θ ≪ μ) {ν : ℕ → Measure G} (hν : IsAsympRightInvariant ν)
    {φ : Ω → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1) :
    ∃ ψ : Ω → ℝ≥0∞, Measurable ψ ∧ (∀ x, ψ x ≤ 1) ∧ IsInvariantStatistic G ψ ∧
      ∀ θ, (⨅ g : G, ∫⁻ x, φ x ∂P (g • θ)) ≤ ∫⁻ x, ψ x ∂P θ ∧
        ∫⁻ x, ψ x ∂P θ ≤ ⨆ g : G, ∫⁻ x, φ x ∂P (g • θ) := by
  obtain ⟨ψ, hψm, hψ1, hψinv, hψ⟩ :=
    exists_isAlmostInvariant_iInf_le_lintegral_le_iSup hP μ hPμ hν hφ hφ1
  obtain ⟨ψ', hψ'm, hψ'inv, hψ'le, hψ'ae⟩ :=
    hψinv.exists_isInvariantStatistic_ae_eq_of_isMulLeftInvariant μG hψm
  simp only [← lintegral_congr_ae (hψ'ae _)] at hψ
  exact ⟨ψ', hψ'm, hψ'le 1 hψ1, hψ'inv, hψ⟩

/-- **The Hunt–Stein theorem for invariant testing problems, with an exactly invariant test.** If
`G` carries a nonzero s-finite left invariant measure and the hypothesis `Θ₀` and the alternative
`Θ₁` are invariant, every critical function `φ` can be replaced by an invariant critical function
with no larger size and no smaller minimum power over the alternative. -/
theorem exists_isInvariantStatistic_of_smul_mem [MeasurableMul₂ G] [MeasurableInv G]
    (μG : Measure G) [SFinite μG] [NeZero μG] [IsMulLeftInvariant μG] {P : Θ → Measure Ω}
    (hP : IsEquivariantFamily G P) [∀ θ, IsProbabilityMeasure (P θ)] (μ : Measure Ω) [SFinite μ]
    (hPμ : ∀ θ, P θ ≪ μ) {ν : ℕ → Measure G} (hν : IsAsympRightInvariant ν)
    {φ : Ω → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1) {Θ₀ Θ₁ : Set Θ}
    (hΘ₀ : ∀ g : G, ∀ θ ∈ Θ₀, g • θ ∈ Θ₀) (hΘ₁ : ∀ g : G, ∀ θ ∈ Θ₁, g • θ ∈ Θ₁) :
    ∃ ψ : Ω → ℝ≥0∞, Measurable ψ ∧ (∀ x, ψ x ≤ 1) ∧ IsInvariantStatistic G ψ ∧
      (⨆ θ ∈ Θ₀, ∫⁻ x, ψ x ∂P θ) ≤ (⨆ θ ∈ Θ₀, ∫⁻ x, φ x ∂P θ) ∧
      (⨅ θ ∈ Θ₁, ∫⁻ x, φ x ∂P θ) ≤ ⨅ θ ∈ Θ₁, ∫⁻ x, ψ x ∂P θ := by
  obtain ⟨ψ, hψm, hψ1, hψinv, hsize, hpow⟩ :=
    exists_isAlmostInvariant_of_smul_mem hP μ hPμ hν hφ hφ1 hΘ₀ hΘ₁
  obtain ⟨ψ', hψ'm, hψ'inv, hψ'le, hψ'ae⟩ :=
    hψinv.exists_isInvariantStatistic_ae_eq_of_isMulLeftInvariant μG hψm
  simp only [← lintegral_congr_ae (hψ'ae _)] at hsize hpow
  exact ⟨ψ', hψ'm, hψ'le 1 hψ1, hψ'inv, hsize, hpow⟩

end Invariant

end ProbabilityTheory
