module
public import MCWDClassification.SquareNeighborhoods

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- Closed Jordan interiors have arbitrarily small relatively compact open
neighbourhoods with preconnected frontier, obtained from the global square chart. -/
theorem exists_jordan_interior_neighborhood
    {C W : Set Plane} (hC : TauCeti.IsJordanCurve C)
    (hW : IsOpen W) (hCW : C ∪ inside C ⊆ W) :
    ∃ V : Set Plane, IsOpen V ∧ IsCompact (closure V) ∧
      C ∪ inside C ⊆ V ∧ closure V ⊆ W ∧ IsPreconnected (frontier V) := by
  obtain ⟨f, hfc, _⟩ := exists_jordan_plane_normalization hC
  have himage : f '' (C ∪ inside C) = Plane.closedSquare 0 1 := by
    rw [image_union, homeomorph_image_jordan_inside f hC, hfc, modelCurve_union_inside]
  have hKW : Plane.closedSquare 0 1 ⊆ f '' W := by
    rw [← himage]
    exact image_mono hCW
  obtain ⟨r, hr, hsub⟩ := exists_larger_closedSquare_subset_open (f.isOpenMap W hW) hKW
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  let V := f ⁻¹' Plane.openSquare 0 r
  have hopen : IsOpen V := (Plane.isOpen_openSquare 0 r).preimage f.continuous
  have hcl : closure V ⊆ f ⁻¹' Plane.closedSquare 0 r := by
    apply ((Plane.isClosed_closedSquare 0 r).preimage f.continuous).closure_subset_iff.mpr
    intro x hx
    exact (show Plane.supDist (f x) 0 < r from hx).le
  refine ⟨V, hopen,
    (f.isCompact_preimage.mpr (isCompact_closedSquare 0 r)).of_isClosed_subset isClosed_closure hcl,
    ?_, ?_, ?_⟩
  · intro x hx
    have hx' : f x ∈ Plane.closedSquare 0 1 := himage ▸ mem_image_of_mem f hx
    exact (show Plane.supDist (f x) 0 ≤ 1 from hx').trans_lt hr
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := hsub (hcl hx)
    exact f.injective hyx ▸ hy
  · change IsPreconnected (frontier (f ⁻¹' Plane.openSquare 0 r))
    rw [← f.preimage_frontier]
    apply f.isPreconnected_preimage.mpr
    rw [← inside_frontier_closedSquare 0 r,
      (isSeparating_frontier_closedSquare 0 hr0).frontier_inside]
    exact (isJordanCurve_frontier_closedSquare 0 hr0).isConnected.isPreconnected

end MCWDClassification
