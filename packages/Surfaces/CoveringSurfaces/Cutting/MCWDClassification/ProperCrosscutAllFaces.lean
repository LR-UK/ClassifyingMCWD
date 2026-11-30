module
public import MCWDClassification.ProperCrosscutDrawingFaces

@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Graph
namespace Graph

/-- Adding the actual proper cuts changes NO original exterior/hole
component: a face through a point outside the source closure is exactly
that original component. The cuts are only required to stay in closure C. -/
theorem face_eq_original_exterior_component
    {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane}
    {C K : Set Plane} (hpoint : pointSet G d = frontier C ∪ K)
    (hKC : K ⊆ closure C) {x : Plane} (hx : x ∈ (closure C)ᶜ) :
    face G d x = connectedComponentIn (closure C)ᶜ x := by
  have hO : (closure C)ᶜ ⊆ exterior G d := by
    intro y hy
    change y ∉ pointSet G d
    rw [hpoint]
    rintro (hyF | hyK)
    · exact hy (frontier_subset_closure hyF)
    · exact hy (hKC hyK)
  have hE : exterior G d ⊆ (frontier C)ᶜ := by
    intro y hy hyF
    exact hy (hpoint.symm ▸ Or.inl hyF)
  have hfaceO : face G d x ⊆ (closure C)ᶜ := by
    apply (connectedComponentIn_mono x hE).trans
    simpa only [frontier_compl,interior_compl] using
      MCWDClassification.connectedComponentIn_compl_frontier_subset_interior Cᶜ
        (show x ∈ interior Cᶜ by simpa only [interior_compl] using hx)
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hO hx)) hfaceO
  · exact connectedComponentIn_mono x hO

/-- ALL actual augmented-drawing faces, not merely the marked source faces,
are exactly the source pieces together with the unchanged original holes
and outer component. No finite face count or Euler theorem is assumed. -/
theorem all_faces_eq_source_pieces_union_original_exterior
    {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane}
    {C K : Set Plane} (hC : IsOpen C)
    (hpoint : pointSet G d = frontier C ∪ K) (hKC : K ⊆ closure C) :
    face G d '' exterior G d =
      connectedComponentIn (C \ K) '' (C \ K) ∪
      connectedComponentIn (closure C)ᶜ '' (closure C)ᶜ := by
  have hExterior : exterior G d = (C \ K) ∪ (closure C)ᶜ := by
    ext x
    change (x ∉ pointSet G d) ↔ _
    rw [hpoint]
    constructor
    · intro hx
      have hxF : x ∉ frontier C := fun hh => hx (Or.inl hh)
      have hxK : x ∉ K := fun hh => hx (Or.inr hh)
      by_cases hxC : x ∈ C
      · exact Or.inl ⟨hxC,hxK⟩
      · exact Or.inr (fun hxcl => hxF ⟨hxcl,fun hh => hxC (hC.interior_eq ▸ hh)⟩)
    · rintro (⟨hxC,hxNotK⟩ | hxO) (hxF | hxK)
      · exact hxF.2 (hC.interior_eq.symm ▸ hxC)
      · exact hxNotK hxK
      · exact hxO (frontier_subset_closure hxF)
      · exact hxO (hKC hxK)
  ext R
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [hExterior] at hx
    rcases hx with hx | hx
    · exact Or.inl ⟨x,hx,(face_eq_source_cut_component hC hpoint hx).symm⟩
    · exact Or.inr ⟨x,hx,(face_eq_original_exterior_component hpoint hKC hx).symm⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact ⟨x,hExterior.symm ▸ Or.inl hx,face_eq_source_cut_component hC hpoint hx⟩
    · exact ⟨x,hExterior.symm ▸ Or.inr hx,face_eq_original_exterior_component hpoint hKC hx⟩

/-- The two exact face families in the preceding physical partition are
disjoint. This includes the unbounded exterior component and every bounded
original hole; neither is counted as a source piece. -/
theorem source_pieces_disjoint_original_exterior
    {C K : Set Plane} :
    Disjoint (connectedComponentIn (C \ K) '' (C \ K))
      (connectedComponentIn (closure C)ᶜ '' (closure C)ᶜ) := by
  apply disjoint_left.mpr
  rintro R ⟨x,hx,hxR⟩ ⟨y,hy,hyR⟩
  have hxmem : x ∈ connectedComponentIn (closure C)ᶜ y :=
    hyR.symm ▸ hxR ▸ mem_connectedComponentIn hx
  exact (connectedComponentIn_subset _ _ hxmem) (subset_closure hx.1)

end Graph

