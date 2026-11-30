module
public import MCWDClassification.ProperCrosscutDrawingAugmentation

@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Graph
namespace Graph

/-- A face of the ACTUAL boundary-plus-cut drawing through a source point
is EXACTLY that point's connected component of the source after cutting.
This is a derived physical carrier identity, not an assumed face/source
piece match. No finite graph/Euler count is asserted. -/
theorem face_eq_source_cut_component
    {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane}
    {C K : Set Plane} (hC : IsOpen C)
    (hpoint : pointSet G d = frontier C ∪ K)
    {x : Plane} (hx : x ∈ C \ K) :
    face G d x = connectedComponentIn (C \ K) x := by
  have hU : C \ K ⊆ exterior G d := by
    intro y hy
    change y ∉ pointSet G d
    rw [hpoint]
    rintro (hyF | hyK)
    · exact hyF.2 (hC.interior_eq.symm ▸ hy.1)
    · exact hy.2 hyK
  have hE : exterior G d ⊆ (frontier C)ᶜ := by
    intro y hy hyF
    exact hy (hpoint.symm ▸ Or.inl hyF)
  have hfaceC : face G d x ⊆ C := by
    exact (connectedComponentIn_mono x hE).trans (by
      simpa only [hC.interior_eq] using
        MCWDClassification.connectedComponentIn_compl_frontier_subset_interior C
          (hC.interior_eq.symm ▸ hx.1))
  have hfaceU : face G d x ⊆ C \ K := by
    intro y hy
    refine ⟨hfaceC hy,?_⟩
    intro hyK
    exact (face_subset_exterior G d x hy) (hpoint.symm ▸ Or.inr hyK)
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hU hx)) hfaceU
  · exact connectedComponentIn_mono x hU

/-- These same source faces are bounded whenever the original source is
bounded. This retains the actual component equality, not a new bounded
face selected independently of the original marked source point. -/
theorem isBounded_face_of_source_cut
    {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane}
    {C K : Set Plane} (hC : IsOpen C) (hCb : Bornology.IsBounded C)
    (hpoint : pointSet G d = frontier C ∪ K)
    {x : Plane} (hx : x ∈ C \ K) : Bornology.IsBounded (face G d x) := by
  rw [face_eq_source_cut_component hC hpoint hx]
  exact hCb.subset ((connectedComponentIn_subset _ _).trans sdiff_subset)

end Graph
