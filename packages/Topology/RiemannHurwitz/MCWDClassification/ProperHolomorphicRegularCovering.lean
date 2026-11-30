module
public import MCWDClassification.ProperHolomorphicCriticalValues
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A proper open holomorphic restriction is a covering over any set of
regular values. This generalises the existing model-specific covering
proof, using Mathlib's closed-map/finite-fibre covering theorem. -/
theorem plane_restriction_coveringOn_of_proper_regular
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (S : Set V)
    (hreg : ∀ x : U, hm.restrict f U V x ∈ S → deriv f x ≠ 0) :
    IsCoveringMapOn (hm.restrict f U V) S := by
  let g : U → V := hm.restrict f U V
  have hloc : IsLocalHomeomorphOn f ((Subtype.val : U → ℂ) '' (g ⁻¹' S)) := by
    rintro z ⟨x, hx, rfl⟩
    have ha := (hf.analyticOnNhd U.isOpen) x x.property
    have hs := ha.hasStrictDerivAt.hasStrictFDerivAt_equiv (hreg x hx)
    exact ⟨hs.toOpenPartialHomeomorph f, hs.mem_toOpenPartialHomeomorph_source, rfl⟩
  have hiU : IsLocalHomeomorph (Subtype.val : U → ℂ) :=
    U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hiV : IsLocalHomeomorph (Subtype.val : V → ℂ) :=
    V.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hcomp : IsLocalHomeomorphOn (f ∘ (Subtype.val : U → ℂ)) (g ⁻¹' S) :=
    hloc.comp (hiU.isLocalHomeomorphOn.mono (subset_univ _)) (fun x hx => ⟨x, hx, rfl⟩)
  have heq : f ∘ (Subtype.val : U → ℂ) = (Subtype.val : V → ℂ) ∘ g := rfl
  rw [heq] at hcomp
  have hlocal : IsLocalHomeomorphOn g (g ⁻¹' S) :=
    hcomp.of_comp_left (hiV.isLocalHomeomorphOn.mono (subset_univ _))
      (fun x _ => (plane_restriction_mdifferentiable U V hm hf).continuous.continuousAt)
  exact hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => finite_fibre_of_proper_open_holomorphic (X := U) (Y := V) hp ho
      (plane_restriction_mdifferentiable U V hm hf) y) hlocal

/-- Removing the actual critical values therefore gives an actual
unbranched covering; no hypothetical branch-value set is supplied. -/
theorem plane_restriction_coveringOn_regular_values
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) :
    IsCoveringMapOn (hm.restrict f U V)
      ((Subtype.val : V → ℂ) ⁻¹' (planeCriticalValues f U)ᶜ) := by
  apply plane_restriction_coveringOn_of_proper_regular U V hm hf hp ho
  intro x hx hxd
  exact hx ⟨x, ⟨x.property, hxd⟩, rfl⟩

/-- The number of sheets over a regular value equals its weighted
analytic degree. Both sides refer to the same actual plane restriction. -/
theorem restriction_fibre_card_eq_fibreMultiplicity_of_regular
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (y : V)
    (hy : (y : ℂ) ∉ planeCriticalValues f U) :
    ENat.card ((hm.restrict f U V) ⁻¹' {y}) = fibreMultiplicity f U y := by
  have hfin := plane_fibre_finite_of_proper_open U V hm hf hp ho y
  have he : (Subtype.val : U → ℂ) '' ((hm.restrict f U V) ⁻¹' {y}) =
      (U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, congrArg Subtype.val hx⟩
    · intro hz
      exact ⟨⟨z, hz.1⟩, Subtype.ext hz.2, rfl⟩
  have hcard := (Subtype.val_injective : Injective (Subtype.val : U → ℂ)).encard_image
    ((hm.restrict f U V) ⁻¹' {y})
  rw [he] at hcard
  exact hcard.symm.trans (fibreMultiplicity_eq_encard_of_deriv_ne_zero hfin
    (hf.analyticOnNhd U.isOpen) (fun z hz hzd => hy ⟨z, ⟨hz.1, hzd⟩, hz.2⟩)).symm

/-- On a connected target one positive finite degree gives the sheet
count at every regular value, including across different regular-value
components. Degree constancy is already proved analytically. -/
theorem exists_regular_covering_degree_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    [Nonempty U] [PreconnectedSpace V] (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) :
    ∃ d : ℕ, 0 < d ∧
      (∀ y : V, fibreMultiplicity f U y = (d : ℕ∞)) ∧
      IsCoveringMapOn (hm.restrict f U V)
        ((Subtype.val : V → ℂ) ⁻¹' (planeCriticalValues f U)ᶜ) ∧
      ∀ y : V, (y : ℂ) ∉ planeCriticalValues f U →
        ENat.card ((hm.restrict f U V) ⁻¹' {y}) = (d : ℕ∞) := by
  obtain ⟨d, hd, hc⟩ := exists_finite_analytic_degree_of_proper_open U V hm hf hp ho
  exact ⟨d, hd, hc, plane_restriction_coveringOn_regular_values U V hm hf hp ho,
    fun y hy => (restriction_fibre_card_eq_fibreMultiplicity_of_regular U V hm hf hp ho y hy).trans
      (hc y)⟩

end MCWDClassification
