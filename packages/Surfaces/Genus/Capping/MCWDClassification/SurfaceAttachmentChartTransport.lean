module
public import MCWDClassification.SurfacePushoutOpenPatches
public import MCWDClassification.ClosedHalfSpaceCharts

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- A known chart transports through an embedding when its actual image
neighbourhood is open. No global open-embedding premise is necessary. -/
theorem exists_chart_at_embedded_open_patch
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsEmbedding f) (q : OpenPartialHomeomorph X ℂ)
    (himage : IsOpen (f '' q.source)) (p : X) (hp : p ∈ q.source) :
    ∃ e : OpenPartialHomeomorph Y ℂ, f p ∈ e.source := by
  let e := (hf.homeomorphImage q.source).symm.trans q.toHomeomorphSourceTarget
  obtain ⟨c,hc,_⟩ := exists_partial_chart_of_open_region_homeomorph
    himage q.open_target e (mem_image_of_mem f hp)
  exact ⟨c,hc⟩

/-- Attaching a disk preserves every existing planar chart at a point
outside the new attaching circle. Restriction away from the closed
circle produces the required actual open image neighbourhood. -/
theorem exists_chart_after_attachment_away_from_circle
    (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X)
    (hg : IsClosedEmbedding g)
    (p : X) (hp : p ∉ range g)
    (q : OpenPartialHomeomorph X ℂ) (hpq : p ∈ q.source) :
    ∃ e : OpenPartialHomeomorph (attachSurfaceTriangle X g) ℂ,
      pushout.inr boundaryι g p ∈ e.source := by
  let q' := q.restrOpen (range g)ᶜ hg.isClosed_range.isOpen_compl
  have hgp : g ⁻¹' q'.source = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact ht.2 ⟨t,rfl⟩
  have hm : boundaryι ⁻¹' (∅ : Set (coordinateSet ℝ (Fin 3))) = g ⁻¹' q'.source := by
    rw [preimage_empty,hgp]
  have him : IsOpen (pushout.inr boundaryι g '' q'.source) := by
    simpa only [image_empty,empty_union] using SurfacePushoutPatch.isOpen
      (attachSurfaceTriangle_isPushout X g) isClosedEmbedding_boundaryι.injective hg.injective
      ∅ q'.source hm isOpen_empty q'.open_source
  exact exists_chart_at_embedded_open_patch (pushout.inr boundaryι g)
    (attachSurfaceTriangle_core_isClosedEmbedding X g).isEmbedding q' him p ⟨hpq,hp⟩

end MCWDClassification
#print axioms MCWDClassification.exists_chart_at_embedded_open_patch
#print axioms MCWDClassification.exists_chart_after_attachment_away_from_circle
