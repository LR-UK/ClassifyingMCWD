module
public import MCWDClassification.CoverLocalIsometry

@[expose] public section
open Set Filter Function
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- A local homeomorphism identifies punctured neighbourhoods of a point
and its image. This lets a distance-ratio limit descend from a covering. -/
theorem openPartialHomeomorph_map_nhdsNE {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] (e : OpenPartialHomeomorph M N)
    {a : M} (ha : a ∈ e.source) :
    Filter.map e (𝓝[≠] a) = 𝓝[≠] (e a) := by
  rw [e.map_nhdsWithin_eq ha]
  have himage : e '' (e.source ∩ {a}ᶜ) = e.target ∩ {e a}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e.map_source hx.1, ?_⟩
      intro heq
      exact hx.2 (e.injOn hx.1 ha heq)
    · intro hy
      refine ⟨e.symm y, ⟨e.map_target hy.1, ?_⟩, e.right_inv hy.1⟩
      intro heq
      exact hy.2 ((e.right_inv hy.1).symm.trans (congrArg e heq))
  rw [himage, e.nhdsWithin_target_inter (e.map_source ha)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Punctured neighbourhoods downstairs are exactly the images of punctured
neighbourhoods at any chosen lift. No global injectivity is assumed. -/
theorem discCover_map_nhdsNE (p : DiscCover M) (a : unitDisc) :
    Filter.map p.projection (𝓝[≠] a) = 𝓝[≠] (p.projection a) := by
  obtain ⟨e, ha, he⟩ := p.covering.isLocalHomeomorph a
  rw [he]
  exact openPartialHomeomorph_map_nhdsNE e ha

end MCWDClassification

