/-
Copyright (c) 2026 Andrew McCormack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew McCormack
-/
module

public import Statlib.Invariance.RelativeInvariance
public import Statlib.Invariance.MaximalInvariants
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Orbit decomposition of invariant distributions under a compact group

Let a compact group `G` act measurably on `X`. The **uniform distribution on the orbit** of `x` is
the image of the Haar probability measure under `g ↦ g • x`; it depends only on the orbit
(`orbitKernel_smul`) and is invariant. The basic fact is that an invariant distribution averages to
itself along orbits:

**Key lemma.** If `P` is invariant, then `orbitKernel ∘ₘ P = P`: drawing `X ∼ P` and then a uniform
point of its orbit gives back `P` (`comp_orbitKernel`). Conversely, measures of this form are
invariant (`smulInvariantMeasure_iff_comp_orbitKernel`).

Consequences, which are the measure-theoretic content of "an invariant distribution is uniform on
orbits, and arbitrary across orbits":

* **Orbit factorization.** The joint law of the orbit `⟦X⟧` and `X` is the law of `⟦X⟧` composed
  with the uniform distribution on the orbit (`map_orbitMk_prod_eq_compProd`). In a standard Borel
  space, the conditional distribution of `X` given its orbit is therefore uniform on the orbit
  (`condDistrib_ae_eq_orbitSpaceKernel`).
* **Section form.** If `s ∘ T` picks a point in the orbit of each `x`, then
  `X =ᵈ U • s (T X)` with `U` Haar distributed and independent of `T X`
  (`eq_map_prod_haarProb`); equivalently `μ` integrates along orbits with Haar measure
  (`hasOrbitIntegral_of_compact`), so the results stated for orbit integrals apply to compact
  groups.
* **Uniqueness.** A transitive compact action has exactly one invariant probability
  (`eq_orbitKernel_of_isPretransitive`).
* **Laws of equivariant maps.** If `h` is equivariant and `h X` lies almost surely in the orbit of
  `z₀`, then `h X` is uniform on that orbit (`map_eq_orbitKernel_of_ae_mem_orbit`), and it is
  independent of every invariant statistic `T X` (`map_prod_eq_of_ae_mem_orbit`). This is the
  form used for the uniform distribution on spheres and Stiefel manifolds.

## Main definitions

* `ProbabilityTheory.orbitKernel G`: `x ↦` the uniform distribution on the orbit of `x`.
* `ProbabilityTheory.orbitSpaceKernel G`: the same kernel, from the orbit space.

## References

* M. L. Eaton, *Group Invariance Applications in Statistics*, IMS (1989), Chapter 4.
* M. L. Eaton, *Multivariate Statistics: A Vector Space Approach*, Wiley (1983), Chapters 6–7.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace ProbabilityTheory

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MulAction G X] [MeasurableSpace X]
  [MeasurableSMul₂ G X]

/-! ### The uniform distribution on an orbit -/

/-- The **uniform distribution on the orbit** of `x`: the image of the Haar probability measure
under `g ↦ g • x`, as a Markov kernel. -/
def orbitKernel : Kernel X X where
  toFun x := (haarProb G).map (· • x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [map_apply (measurable_smul_const _) hs]
    exact measurable_measure_prodMk_left ((measurable_snd.smul measurable_fst) hs)

theorem orbitKernel_apply (x : X) : orbitKernel G x = (haarProb G).map (· • x) := rfl

instance : IsMarkovKernel (orbitKernel G (X := X)) :=
  ⟨fun x ↦ by rw [orbitKernel_apply]; infer_instance⟩

theorem lintegral_orbitKernel (x : X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(orbitKernel G x) = ∫⁻ g, f (g • x) ∂(haarProb G) :=
  lintegral_map hf (measurable_smul_const x)

/-- The uniform distribution on an orbit does not depend on the base point: this uses the right
invariance of Haar measure on a compact group. -/
theorem orbitKernel_smul (h : G) (x : X) : orbitKernel G (h • x) = orbitKernel G x := by
  rw [orbitKernel_apply, orbitKernel_apply]
  have : (fun g : G ↦ g • h • x) = (fun g ↦ g • x) ∘ (fun g ↦ g * h) := by
    funext g; simp [mul_smul]
  rw [this, ← map_map (measurable_smul_const x) (measurable_mul_const h), map_mul_right_eq_self]

theorem orbitKernel_eq_of_mem_orbit {x y : X} (h : y ∈ MulAction.orbit G x) :
    orbitKernel G y = orbitKernel G x := by
  obtain ⟨g, rfl⟩ := h
  exact orbitKernel_smul G g x

/-- The uniform distribution on an orbit is invariant: this uses the left invariance of Haar
measure. -/
instance smulInvariantMeasure_orbitKernel (x : X) : SMulInvariantMeasure G X (orbitKernel G x) :=
  ⟨fun h s hs ↦ by
    rw [orbitKernel_apply, map_apply (measurable_smul_const x) (measurable_const_smul h hs),
      map_apply (measurable_smul_const x) hs]
    have : (fun g : G ↦ g • x) ⁻¹' ((fun y ↦ h • y) ⁻¹' s) =
        (fun g ↦ h * g) ⁻¹' ((fun g : G ↦ g • x) ⁻¹' s) := by
      ext g; simp [mul_smul]
    rw [this, measure_preimage_mul]⟩

/-! ### The key lemma -/

/-- **An invariant distribution averages to itself along orbits**: if `P` is invariant, drawing
`X ∼ P` and then a uniform point of the orbit of `X` gives back `P`. -/
theorem comp_orbitKernel (P : Measure X) [SFinite P] [SMulInvariantMeasure G X P] :
    orbitKernel G ∘ₘ P = P := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.lintegral_bind (orbitKernel G).aemeasurable hf.aemeasurable]
  simp_rw [lintegral_orbitKernel G _ hf]
  have hm : Measurable fun p : X × G ↦ f (p.2 • p.1) := hf.comp (measurable_snd.smul measurable_fst)
  rw [lintegral_lintegral_swap (f := fun x g ↦ f (g • x)) hm.aemeasurable]
  simp_rw [(measurePreserving_smul _ P).lintegral_comp hf]
  rw [lintegral_const, measure_univ, mul_one]

/-- A measure is invariant if and only if it averages to itself along orbits. -/
theorem smulInvariantMeasure_iff_comp_orbitKernel (P : Measure X) [SFinite P] :
    SMulInvariantMeasure G X P ↔ orbitKernel G ∘ₘ P = P := by
  refine ⟨fun _ ↦ comp_orbitKernel G P, fun h ↦ ⟨fun g s hs ↦ ?_⟩⟩
  rw [← h, Measure.bind_apply (measurable_const_smul g hs) (orbitKernel G).aemeasurable,
    Measure.bind_apply hs (orbitKernel G).aemeasurable]
  exact lintegral_congr fun x ↦ measure_preimage_smul (orbitKernel G x) g s

/-- The `∫⁻`-form of the key lemma. -/
theorem lintegral_eq_lintegral_orbitKernel (P : Measure X) [SFinite P]
    [SMulInvariantMeasure G X P] {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂P = ∫⁻ x, ∫⁻ g, f (g • x) ∂(haarProb G) ∂P := by
  conv_lhs => rw [← comp_orbitKernel G P]
  rw [Measure.lintegral_bind (orbitKernel G).aemeasurable hf.aemeasurable]
  simp_rw [lintegral_orbitKernel G _ hf]

/-! ### Orbit factorization -/

/-- The uniform distribution on an orbit, as a kernel from the orbit space. -/
def orbitSpaceKernel : Kernel (MulAction.orbitRel.Quotient G X) X where
  toFun := Quotient.lift (orbitKernel G) fun _ _ hxy ↦
    orbitKernel_eq_of_mem_orbit G (MulAction.orbitRel_apply.1 hxy)
  measurable' := measurable_from_quotient.2 (orbitKernel G).measurable

theorem orbitSpaceKernel_mk (x : X) :
    orbitSpaceKernel G (Quotient.mk'' x : MulAction.orbitRel.Quotient G X) = orbitKernel G x :=
  rfl

instance : IsMarkovKernel (orbitSpaceKernel G (X := X)) :=
  ⟨fun q ↦ Quotient.inductionOn' q fun x ↦ by
    rw [orbitSpaceKernel_mk]; infer_instance⟩

/-- **Orbit factorization.** For an invariant `P`, the joint law of the orbit `⟦X⟧` and of `X` is
the law of `⟦X⟧` composed with the uniform distribution on the orbit. -/
theorem map_orbitMk_prod_eq_compProd (P : Measure X) [SFinite P] [SMulInvariantMeasure G X P] :
    P.map (fun x ↦ ((Quotient.mk'' x : MulAction.orbitRel.Quotient G X), x)) =
      P.map Quotient.mk'' ⊗ₘ orbitSpaceKernel G := by
  have hmk : Measurable (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X) :=
    measurable_quotient_mk''
  refine ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_map hF (hmk.prodMk measurable_id :
      Measurable fun x ↦ ((Quotient.mk'' x : MulAction.orbitRel.Quotient G X), x)),
    Measure.lintegral_compProd hF,
    lintegral_map (Measurable.lintegral_kernel_prod_right' hF) hmk]
  simp_rw [orbitSpaceKernel_mk]
  rw [lintegral_eq_lintegral_orbitKernel G P (f := fun x ↦ F (Quotient.mk'' x, x))
    (hF.comp (hmk.prodMk measurable_id))]
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_orbitKernel G x (f := fun b ↦ F (Quotient.mk'' x, b))
    (hF.comp measurable_prodMk_left)]
  refine lintegral_congr fun g ↦ ?_
  rw [show (Quotient.mk'' (g • x) : MulAction.orbitRel.Quotient G X) = Quotient.mk'' x from
    Quotient.sound' (MulAction.mem_orbit_iff.2 ⟨g, rfl⟩)]

/-- **Given its orbit, an invariant random element is uniform on the orbit**: in a standard Borel
space, the conditional distribution of `X` given its orbit is the uniform distribution on the
orbit. -/
theorem condDistrib_ae_eq_orbitSpaceKernel [StandardBorelSpace X] [Nonempty X] (P : Measure X)
    [IsFiniteMeasure P] [SMulInvariantMeasure G X P] :
    condDistrib id (Quotient.mk'' : X → MulAction.orbitRel.Quotient G X) P
      =ᵐ[P.map Quotient.mk''] orbitSpaceKernel G :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_quotient_mk'' measurable_id
    (map_orbitMk_prod_eq_compProd G P)

/-! ### Section form -/

variable {Y : Type*} [MeasurableSpace Y]

/-- **Section form of the orbit decomposition.** If `s (T x)` lies in the orbit of `x` for every
`x`, an invariant `P` is the law of `T X` composed with the uniform distribution on the orbit of
`s (T X)`. -/
theorem lintegral_eq_lintegral_map_section (P : Measure X) [SFinite P]
    [SMulInvariantMeasure G X P] {T : X → Y} (hT : Measurable T) {s : Y → X} (hs : Measurable s)
    (hsT : ∀ x, s (T x) ∈ MulAction.orbit G x) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂P = ∫⁻ y, ∫⁻ g, f (g • s y) ∂(haarProb G) ∂(P.map T) := by
  have hm : Measurable fun y ↦ ∫⁻ g, f (g • s y) ∂(haarProb G) :=
    Measurable.lintegral_prod_left' (hf.comp (measurable_fst.smul (hs.comp measurable_snd)))
  rw [lintegral_map hm hT, lintegral_eq_lintegral_orbitKernel G P hf]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_orbitKernel G x hf, ← lintegral_orbitKernel G (s (T x)) hf,
    orbitKernel_eq_of_mem_orbit G (hsT x)]

/-- **`X =ᵈ U • s (T X)`, with `U` Haar distributed and independent of `T X`.** -/
theorem eq_map_prod_haarProb (P : Measure X) [SFinite P] [SMulInvariantMeasure G X P]
    {T : X → Y} (hT : Measurable T) {s : Y → X} (hs : Measurable s)
    (hsT : ∀ x, s (T x) ∈ MulAction.orbit G x) :
    P = ((haarProb G).prod (P.map T)).map (fun p ↦ p.1 • s p.2) := by
  have hmeas : Measurable fun p : G × Y ↦ p.1 • s p.2 :=
    measurable_fst.smul (hs.comp measurable_snd)
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf hmeas,
    lintegral_prod_symm (fun p : G × Y ↦ f (p.1 • s p.2)) (hf.comp hmeas).aemeasurable,
    lintegral_eq_lintegral_map_section G P hT hs hsT hf]

/-- **Compact groups integrate along orbits**: if `T` is invariant and `s` is a section of `T`
with `s (T x)` in the orbit of `x`, an invariant `P` integrates along orbits with the Haar
probability measure, weight `1` and base measure the law of `T`. -/
theorem hasOrbitIntegral_of_compact (P : Measure X) [SFinite P] [SMulInvariantMeasure G X P]
    {T : X → Y} (hT : Measurable T) (hTinv : ∀ (g : G) x, T (g • x) = T x) {s : Y → X}
    (hs : Measurable s) (hTs : ∀ y, T (s y) = y) (hsT : ∀ x, s (T x) ∈ MulAction.orbit G x) :
    HasOrbitIntegral (haarProb G) (fun _ ↦ 1) P (P.map T) s T where
  measurable_section := hs
  measurable_base := hT
  base_smul := hTinv
  base_section := hTs
  lintegral_eq f hf := by
    simp only [mul_one]
    exact lintegral_eq_lintegral_map_section G P hT hs hsT hf

/-! ### Uniqueness, and laws of equivariant maps -/

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [MeasurableSMul₂ G X] in
/-- The image of an invariant measure under an equivariant map is invariant. -/
theorem smulInvariantMeasure_map {Z : Type*} [MulAction G Z] [MeasurableSpace Z]
    [MeasurableSMul₂ G Z] (P : Measure X) [SMulInvariantMeasure G X P]
    {h : X → Z} (hm : Measurable h) (he : IsEquivariantMap G h) :
    SMulInvariantMeasure G Z (P.map h) :=
  ⟨fun g s hs ↦ by
    rw [map_apply hm (measurable_const_smul g hs), map_apply hm hs]
    have : h ⁻¹' ((fun z ↦ g • z) ⁻¹' s) = (fun x ↦ g • x) ⁻¹' (h ⁻¹' s) := by
      ext x; simp [he g x]
    rw [this, measure_preimage_smul P g (h ⁻¹' s)]⟩

/-- **The law of an equivariant map landing in one orbit.** If `h` is equivariant and `h X` lies
almost surely in the orbit of `z₀`, then `h X` is uniformly distributed on that orbit. No
measurability of the orbit and no homogeneous-space structure are needed. -/
theorem map_eq_orbitKernel_of_ae_mem_orbit {Z : Type*} [MulAction G Z] [MeasurableSpace Z]
    [MeasurableSMul₂ G Z] (P : Measure X) [IsProbabilityMeasure P] [SMulInvariantMeasure G X P]
    {h : X → Z} (hm : Measurable h) (he : IsEquivariantMap G h) {z₀ : Z}
    (hz : ∀ᵐ x ∂P, h x ∈ MulAction.orbit G z₀) :
    P.map h = orbitKernel G z₀ := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf hm,
    lintegral_eq_lintegral_orbitKernel G P (f := fun x ↦ f (h x)) (hf.comp hm)]
  have : ∀ᵐ x ∂P, ∫⁻ g, f (h (g • x)) ∂(haarProb G) = ∫⁻ z, f z ∂(orbitKernel G z₀) := by
    filter_upwards [hz] with x hx
    simp_rw [he _ x]
    rw [← lintegral_orbitKernel G (h x) hf, orbitKernel_eq_of_mem_orbit G hx]
  rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]

/-- **Uniqueness of the invariant distribution for a transitive compact action.** -/
theorem eq_orbitKernel_of_isPretransitive [MulAction.IsPretransitive G X] (P : Measure X)
    [IsProbabilityMeasure P] [SMulInvariantMeasure G X P] (x : X) : P = orbitKernel G x := by
  have h := map_eq_orbitKernel_of_ae_mem_orbit G P measurable_id (fun _ _ ↦ rfl) (z₀ := x)
    (Filter.Eventually.of_forall fun y ↦ MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq G x y))
  rwa [Measure.map_id] at h

/-- **An equivariant map landing in one orbit is uniform on it and independent of every invariant
statistic.** If `h` is equivariant, `h X` lies almost surely in the orbit of `z₀`, and `T` is
invariant, then `(h X, T X)` has law `uniform ⊗ law(T X)`. -/
theorem map_prod_eq_of_ae_mem_orbit {Z : Type*} [MulAction G Z] [MeasurableSpace Z]
    [MeasurableSMul₂ G Z] (P : Measure X) [IsProbabilityMeasure P] [SMulInvariantMeasure G X P]
    {h : X → Z} (hm : Measurable h) (he : IsEquivariantMap G h) {z₀ : Z}
    (hz : ∀ᵐ x ∂P, h x ∈ MulAction.orbit G z₀) {T : X → Y} (hT : Measurable T)
    (hTinv : ∀ (g : G) x, T (g • x) = T x) :
    P.map (fun x ↦ (h x, T x)) = (orbitKernel G z₀).prod (P.map T) := by
  refine ext_of_lintegral _ fun F hF ↦ ?_
  have hm2 : Measurable fun y ↦ ∫⁻ z, F (z, y) ∂(orbitKernel G z₀) :=
    Measurable.lintegral_prod_left' hF
  rw [lintegral_map hF (hm.prodMk hT), lintegral_prod_symm _ hF.aemeasurable,
    lintegral_map hm2 hT,
    lintegral_eq_lintegral_orbitKernel G P (f := fun x ↦ F (h x, T x)) (hF.comp (hm.prodMk hT))]
  refine lintegral_congr_ae ?_
  filter_upwards [hz] with x hx
  simp_rw [he _ x, hTinv]
  rw [← lintegral_orbitKernel G (h x) (f := fun z ↦ F (z, T x)) (hF.comp measurable_prodMk_right),
    orbitKernel_eq_of_mem_orbit G hx]

end ProbabilityTheory
