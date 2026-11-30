module
public import MCWDClassification.Prop52OpenImageCoverProjection

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Read an actual plane-domain quotient coordinate backwards as an
ordinary holomorphic univalent plane embedding, with its WHOLE actual image. -/
theorem prop52_inverse_plane_quotient_embedding
    (B : TopologicalSpace.Opens ℂ) (e : OpenPartialHomeomorph B ℂ)
    (hes : e.source = univ)
    (hei : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) :
    DifferentiableOn ℂ (fun w : ℂ => (e.symm w : ℂ)) e.target ∧
    InjOn (fun w : ℂ => (e.symm w : ℂ)) e.target ∧
    (fun w : ℂ => (e.symm w : ℂ)) '' e.target = (B : Set ℂ) := by
  refine ⟨((mdifferentiable_subtype_val B).comp_mdifferentiableOn hei).differentiableOn,?_,?_⟩
  · intro a ha b hb hab
    exact e.symm.injOn ha hb (Subtype.ext hab)
  · apply Subset.antisymm
    · rintro w ⟨a,ha,rfl⟩
      exact (e.symm a).property
    · intro b hb
      let b' : B := ⟨b,hb⟩
      have hs : b' ∈ e.source := by rw [hes]; trivial
      exact ⟨e b',e.map_source hs,congrArg Subtype.val (e.left_inv hs)⟩
end MCWDClassification
