module
public import MCWDClassification.CompactRealChartNamedDrawing
public import MCWDClassification.NamedBoundaryAugmentationCounts
public import MCWDClassification.ProperCrosscutDrawingFaces

@[expose] public section
noncomputable section
open Set Function Schoenflies unitInterval
open scoped Graph
namespace MCWDClassification

/-- RETAIN degree2 and exact SAME-G boundary/crosscut counts while constructing the actual boundary subdivision and augmented curved drawing
from ordinary proper crosscuts and the existing real charts on the source
frontier. All crosscut endpoints are selected as prescribed vertices before
constructing the boundary graph. Source-piece/face matching is then proved
on the EXACT same carrier. No drawing, dual graph or Euler conclusion is
assumed; actual arcs are never replaced by polygonal data. -/
theorem exists_degree_two_boundary_crosscut_drawing_with_source_faces
    {C : Set Plane} (hC : IsOpen C) (hK : IsCompact (frontier C))
    (hcharts : ∀ x : frontier C,∃ e : OpenPartialHomeomorph (frontier C) ℝ,x ∈ e.source)
    (T : Finset (Set Plane))
    (hcuts : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ frontier C ∧ q ∈ frontier C ∧ B \ {p,q} ⊆ C)
    (hpair : ∀ B ∈ T,∀ D ∈ T,B ≠ D → Disjoint B D) :
    ∃ (G : Graph Plane (Set (frontier C))) (d : Set (frontier C) → ℝ → Plane)
      (J : Graph Plane (Set (frontier C) ⊕ Set Plane))
      (e : (Set (frontier C) ⊕ Set Plane) → ℝ → Plane),
      G.Finite ∧ G.IsDrawing d ∧ Graph.pointSet G d = frontier C ∧
      (∀ x ∈ V(G),G.degree x = 2) ∧ E(G).ncard = V(G).ncard ∧
      J.Finite ∧ J.IsDrawing e ∧ V(J) = V(G) ∧
      E(J) = Sum.inl '' E(G) ∪ Sum.inr '' (T : Set (Set Plane)) ∧
      Graph.pointSet J e = frontier C ∪ ⋃ B ∈ T,B ∧
      E(J).ncard = E(G).ncard + T.card ∧
      (E(J).ncard : ℤ) - V(J).ncard = (T.card : ℤ) ∧
      (∀ a t,e (Sum.inl a) t = d a t) ∧
      (∀ B ∈ T,e (Sum.inr B) '' I = B) ∧
      ∀ x ∈ C \ ⋃ B ∈ T,B,
        Graph.face J e x = connectedComponentIn (C \ ⋃ B ∈ T,B) x := by
  classical
  choose p q hcut using hcuts
  let vp : T → frontier C := fun B => ⟨p B B.property,(hcut B B.property).2.2.1⟩
  let vq : T → frontier C := fun B => ⟨q B B.property,(hcut B B.property).2.2.2.1⟩
  let W := T.attach.image vp ∪ T.attach.image vq
  obtain ⟨G,d,hfin,hdraw,hpoint,hW,hdegree⟩ :=
    exists_named_degree_two_drawing_of_compact_real_charts (frontier C) hK hcharts W
  let : G.Finite := hfin
  have hpG (B : Set Plane) (hB : B ∈ T) : p B hB ∈ V(G) := by
    exact hW (vp ⟨B,hB⟩) (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨B,hB⟩,Finset.mem_attach T ⟨B,hB⟩,rfl⟩))
  have hqG (B : Set Plane) (hB : B ∈ T) : q B hB ∈ V(G) := by
    exact hW (vq ⟨B,hB⟩) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨⟨B,hB⟩,Finset.mem_attach T ⟨B,hB⟩,rfl⟩))
  have hcutG : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ V(G) ∧ q ∈ V(G) ∧ B \ {p,q} ⊆ C := by
    intro B hB
    exact ⟨p B hB,q B hB,(hcut B hB).1,(hcut B hB).2.1,hpG B hB,hqG B hB,
      (hcut B hB).2.2.2.2⟩
  obtain ⟨J,e,hJfin,hJdraw,hV,hE,hJpoint,hold,hnew,_⟩ :=
    exists_named_drawing_adjoining_proper_crosscuts hdraw hC hpoint T hcutG hpair
  let : J.Finite := hJfin
  have hboundary := Graph.edge_card_eq_vertex_card_of_degree_two G hdegree
  have hnewcard := Graph.tagged_crosscut_augmentation_edge_card G J T hE
  have hdefect := Graph.tagged_crosscut_augmentation_signed_defect G J T hdegree hV hE
  rw [Graph.card_edgeFinset,Graph.card_vertexFinset] at hboundary
  rw [Graph.card_edgeFinset,Graph.card_edgeFinset] at hnewcard
  rw [Graph.card_edgeFinset,Graph.card_vertexFinset] at hdefect
  exact ⟨G,d,J,e,hfin,hdraw,hpoint,hdegree,hboundary,hJfin,hJdraw,hV,hE,hJpoint,hnewcard,hdefect,hold,hnew,
    fun x hx => Graph.face_eq_source_cut_component hC hJpoint hx⟩

end MCWDClassification



