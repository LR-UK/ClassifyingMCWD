module
public import MCWDClassification.ProperHolomorphicMaps
public import MCWDClassification.SurfaceSchwarzEquality
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The ordinary holomorphic restriction is the actual map on the two
open plane domains, using Mathlib's MapsTo.restrict. -/
theorem plane_restriction_mdifferentiable
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) :
    MDifferentiable (M := U) (M' := V) 𝓘(ℂ) 𝓘(ℂ) (hm.restrict f U V) := by
  apply (mdifferentiable_subtypeVal_comp_iff V _).mp
  intro x
  change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : U => f z) x
  apply mdifferentiableAt_subtype_iff.mpr
  exact ((hf x x.property).differentiableAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt

/-- Nonzero complex derivative gives the local homeomorphism of the actual
restriction; the inverse-function theorem is reused in the ambient plane. -/
theorem plane_restriction_localHomeomorph
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hd : ∀ z ∈ U, deriv f z ≠ 0) :
    IsLocalHomeomorph ((hm.restrict f U V : U → V)) := by
  have hloc : IsLocalHomeomorphOn f (U : Set ℂ) := by
    intro z hz
    have hs := (hf.analyticAt (U.isOpen.mem_nhds hz)).hasStrictDerivAt.hasStrictFDerivAt_equiv
      (hd z hz)
    exact ⟨hs.toOpenPartialHomeomorph f, hs.mem_toOpenPartialHomeomorph_source, rfl⟩
  have hU : IsLocalHomeomorph (Subtype.val : U → ℂ) :=
    U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hV : IsLocalHomeomorph (Subtype.val : V → ℂ) :=
    V.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hcomp : IsLocalHomeomorphOn (f ∘ (Subtype.val : U → ℂ)) univ :=
    hloc.comp hU.isLocalHomeomorphOn (fun x _ => x.property)
  have heq : f ∘ (Subtype.val : U → ℂ) =
      (Subtype.val : V → ℂ) ∘ (hm.restrict f U V : U → V) := rfl
  rw [heq] at hcomp
  apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
  exact hcomp.of_comp_left (hV.isLocalHomeomorphOn.mono (subset_univ _))
    (fun x _ => (plane_restriction_mdifferentiable U V hm hf).continuous.continuousAt)

/-- The unramified finite proper branch really is a covering of the entire
plane domains; no injectivity, simple connectivity or normality is assumed. -/
theorem plane_restriction_covering_of_proper
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap ((hm.restrict f U V : U → V)))
    (hd : ∀ z ∈ U, deriv f z ≠ 0) : IsCoveringMap ((hm.restrict f U V : U → V)) :=
  covering_of_proper_open_holomorphic_localHomeomorph (X := U) (Y := V) hp
    (plane_restriction_mdifferentiable U V hm hf)
    (plane_restriction_localHomeomorph U V hm hf hd)

/-- Consequently the actual restriction has unit hyperbolic distortion.
The disc covers are the existing intrinsic hyperbolic surface interface. -/
theorem plane_restriction_distortion_eq_one_of_proper
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap ((hm.restrict f U V : U → V)))
    (hd : ∀ z ∈ U, deriv f z ≠ 0) (p : DiscCover U) (q : DiscCover V) (x : U) :
    hyperbolicDistortion p q ((hm.restrict f U V : U → V)) x = 1 :=
  hyperbolicDistortion_eq_one_of_covering p q
    (plane_restriction_mdifferentiable U V hm hf)
    (plane_restriction_covering_of_proper U V hm hf hp hd) x

end MCWDClassification
