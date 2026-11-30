module
public import MCWDClassification.JordanCycleFaceMerging
public import MCWDClassification.NamedEdgeCurvedJordanCycle

@[expose] public section
noncomputable section
open Set Metric Function Schoenflies unitInterval
open scoped Graph
namespace Graph
variable {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane}

/-- Exact carrier identity for deleting ONE original named edge, retaining
all vertices. No geometric straightening or graph simplification. -/
theorem pointSet_eq_delete_edge_union {e : β} (he : e ∈ E(G)) :
    pointSet G d = pointSet (G.deleteEdges {e}) d ∪ edgeArc d e := by
  ext x
  constructor
  · rintro (hxV | hxE)
    · exact Or.inl (Or.inl (by simpa only [vertexSet_deleteEdges] using hxV))
    · obtain ⟨f,hf,hxf⟩ := mem_iUnion₂.mp hxE
      by_cases hfe : f = e
      · exact Or.inr (hfe ▸ hxf)
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr
          ⟨f,mem_edgeSet_deleteEdges_iff.mpr ⟨hf,by simpa using hfe⟩,hxf⟩))
  · rintro (hx | hx)
    · rcases hx with hxV | hxE
      · exact Or.inl (by simpa only [vertexSet_deleteEdges] using hxV)
      · obtain ⟨f,hf,hxf⟩ := mem_iUnion₂.mp hxE
        exact Or.inr (mem_iUnion₂.mpr ⟨f,(mem_edgeSet_deleteEdges_iff.mp hf).1,hxf⟩)
    · exact edgeArc_subset_pointSet he hx

/-- An ACTUAL interior point of a drawn edge is absent from the drawing
with that edge deleted. This follows from true parametrization injectivity
and exact native drawing incidences, not a local-flatness premise. -/
theorem IsDrawing.edge_midpoint_not_deleted_pointSet
    (hd : G.IsDrawing d) {e : β} (he : e ∈ E(G)) :
    d e (1 / 2 : ℝ) ∉ pointSet (G.deleteEdges {e}) d := by
  have hhalf : (1 / 2 : ℝ) ∈ I := by norm_num
  obtain ⟨_,hi,hl⟩ := hd.edge_param he
  have hpE : d e (1 / 2 : ℝ) ∈ edgeArc d e := ⟨_,hhalf,rfl⟩
  have hpV : d e (1 / 2 : ℝ) ∉ V(G) := by
    intro hp
    rcases hd.vertex_mem_edgeArc hl hp hpE with h0 | h1
    · have hh := hi hhalf zero_mem_I h0
      norm_num at hh
    · have hh := hi hhalf one_mem_I h1
      norm_num at hh
  rintro (hp | hp)
  · exact hpV (by simpa only [vertexSet_deleteEdges] using hp)
  · obtain ⟨f,hf,hpf⟩ := mem_iUnion₂.mp hp
    obtain ⟨hfG,hfne⟩ := mem_edgeSet_deleteEdges_iff.mp hf
    have hfe : f ≠ e := by simpa using hfne
    exact hfe (hd.unique_edge_at he hfG hpV hpE hpf).symm

/-- Deleting an actual cycle edge merges TWO distinct actual full-graph
faces into ONE deleted-edge face. The genuine Jordan cycle plus an actual
small ball avoiding the remaining compact drawing discharges separation.
No polygonal/two-connected/face-count/Euler input is used. -/
theorem IsDrawing.exists_two_faces_merged_by_cycle_edge_deletion [G.Finite]
    (hd : G.IsDrawing d) {e : β} (he : G.LiesOnCycle e) :
    ∃ x y,x ∈ exterior G d ∧ y ∈ exterior G d ∧
      face (G.deleteEdges {e}) d x = face (G.deleteEdges {e}) d y ∧
      face G d x ≠ face G d y := by
  obtain ⟨u,v,D,hcycle⟩ := he
  let : (G.deleteEdges ({e} : Set β)).Finite := Finite.of_le deleteEdges_le
  have hdel : (G.deleteEdges {e}).IsDrawing d := hd.mono deleteEdges_le
  have hunion := pointSet_eq_delete_edge_union (d := d) hcycle.isLink.edge_mem
  have hPJ : edgeArc d e ⊆ edgesCover d (e :: D) := fun _ hx => mem_edgesCover List.mem_cons_self hx
  have hJA : edgesCover d (e :: D) ⊆ pointSet (G.deleteEdges {e}) d ∪ edgeArc d e := by
    rw [← hunion]
    apply edgesCover_subset_pointSet
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hcycle.isLink.edge_mem
    · exact hcycle.isPath.isWalk.edge_mem ha
  have hpJ : d e (1 / 2 : ℝ) ∈ edgesCover d (e :: D) :=
    hPJ ⟨_,by norm_num,rfl⟩
  obtain ⟨x,y,hx,hy,hmerge,hne⟩ :=
    MCWDClassification.jordan_cycle_restoration_merges_two_components hdel.isClosed_pointSet
      (hd.cycle_isJordanCurve hcycle) hPJ hJA hpJ
      (hd.edge_midpoint_not_deleted_pointSet hcycle.isLink.edge_mem)
  refine ⟨x,y,?_,?_,hmerge,?_⟩
  · change x ∉ pointSet G d
    rwa [hunion]
  · change y ∉ pointSet G d
    rwa [hunion]
  · change connectedComponentIn (pointSet G d)ᶜ x ≠ connectedComponentIn (pointSet G d)ᶜ y
    rwa [hunion]

/-- EVERY original deleted-edge face contains an actual full-face point,
so the component map for restoring a cycle edge is onto on ACTUAL faces. -/
theorem IsDrawing.exists_full_face_point_in_deleted_cycle_face [G.Finite]
    (hd : G.IsDrawing d) {e : β} (he : G.LiesOnCycle e)
    {p : Plane} (hp : p ∈ exterior (G.deleteEdges {e}) d) :
    ∃ x,x ∈ exterior G d ∧ face (G.deleteEdges {e}) d x = face (G.deleteEdges {e}) d p := by
  obtain ⟨u,v,D,hcycle⟩ := he
  let : (G.deleteEdges ({e} : Set β)).Finite := Finite.of_le deleteEdges_le
  have hdel : (G.deleteEdges {e}).IsDrawing d := hd.mono deleteEdges_le
  have hunion := pointSet_eq_delete_edge_union (d := d) hcycle.isLink.edge_mem
  have hPJ : edgeArc d e ⊆ edgesCover d (e :: D) := fun _ hx => mem_edgesCover List.mem_cons_self hx
  obtain ⟨x,hx,heq⟩ := MCWDClassification.old_component_meets_jordan_restored_complement
    hdel.isClosed_pointSet (hd.cycle_isJordanCurve hcycle) hPJ hp
  refine ⟨x,?_,heq⟩
  change x ∉ pointSet G d
  rwa [hunion]

end Graph

