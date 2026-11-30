module
public import MCWDClassification.PlaquedCarrierDualGraph
public import MCWDClassification.AxisProperArcPlaquedCover

@[expose] public section
noncomputable section
open Set Function Schoenflies Filter Topology
open scoped Topology Graph
namespace MCWDClassification

/-- CONSTRUCT the actual source-piece dual graph of the original proper arcs with derived ambient axis charts. Vertices are the SAME source-relative component sets; edge
names are the original physical Plane arc carriers T. Incidence is EXACT
relative frontier adjacency, with loops retained when the two sides belong
to the same piece. No source atlas/finitegraph/adjacency conclusion assumed. -/
theorem exists_dual_graph_of_axis_proper_arcs
    (e : ℂ ≃ₜ Plane) {C K : Set ℂ} (hC : IsOpen C) (hCc : IsPreconnected C)
    (T : Finset (Set Plane)) (hcover : (⋃ B ∈ T,B) = e '' K)
    (hcuts : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ e '' frontier C ∧ q ∈ e '' frontier C ∧ B \ {p,q} ⊆ e '' C)
    (haxis : ∀ p ∈ K,p ∈ C → ∃ q : OpenPartialHomeomorph ℂ ℂ,
      p ∈ q.source ∧ q p = 0 ∧ ∀ w ∈ q.source,w ∈ K ↔ (q w).re = 0) :
    ∃ G : Graph (Set C) (Set Plane),G.Finite ∧
      V(G) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
        ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ∧
      E(G) = (T : Set (Set Plane)) ∧
      ∀ B S,G.Inc B S ↔ B ∈ T ∧ S ∈ V(G) ∧
        (Subtype.val : C → ℂ) ⁻¹' (e.symm '' B) ⊆ frontier S := by
  let : LocallyConnectedSpace C := hC.locallyConnectedSpace
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hCc
  obtain ⟨hUnion,hgeom,hP⟩ := axis_proper_arc_relative_plaqued_cover e hC T hcover hcuts haxis
  obtain ⟨G,hfin,hV,hE,hInc⟩ := exists_finite_dual_of_connected_plaqued_family T
    (fun B => (Subtype.val : C → ℂ) ⁻¹' (e.symm '' B))
    (fun B hB => (hgeom B hB).1) (fun B hB => (hgeom B hB).2) hP
  refine ⟨G,hfin,?_,hE,hInc⟩
  rwa [hUnion] at hV

end MCWDClassification
