module
public import MCWDClassification.NamedMaxDegreeTwoComponents

@[expose] public section
noncomputable section
open Set Schoenflies unitInterval
open scoped Graph
namespace Graph
variable {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane}

/-- A FULL nontrivial named path draws exactly its original graph pointSet,
including the vertices. The literal edge list is unchanged. -/
theorem IsDrawing.full_path_edgesCover_eq_pointSet
    (hd : G.IsDrawing d) {u v : Plane} {P : List β}
    (hP : G.IsPathGraph u P v) (huv : u ≠ v) : edgesCover d P = pointSet G d := by
  have harc := hd.path_isArcBetween hP.isPath (hP.isPath.ne_nil huv)
  apply Subset.antisymm (edgesCover_subset_pointSet (fun e he => hP.mem_edgeSet he))
  rintro x (hx | hx)
  · have hxP := hP.mem_walkVertices hx
    rcases G.mem_walkVertices_iff.mp hxP with rfl | ⟨e,he,hei⟩
    · exact harc.left_mem
    · obtain ⟨y,hl⟩ := hei
      exact mem_edgesCover he (hd.edge_isArcBetween hl).left_mem
  · obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hx
    exact mem_edgesCover (hP.mem_list he) hxe

/-- The exact carrier of a full nontrivial path is the existing actual
Schoenflies arc, not a replacement set or assumed realization. -/
theorem IsDrawing.isArcBetween_pointSet_of_full_path
    (hd : G.IsDrawing d) {u v : Plane} {P : List β}
    (hP : G.IsPathGraph u P v) (huv : u ≠ v) :
    Schoenflies.IsArcBetween (pointSet G d) u v := by
  rw [←hd.full_path_edgesCover_eq_pointSet hP huv]
  exact hd.path_isArcBetween hP.isPath (hP.isPath.ne_nil huv)

/-- An exhaustive ACTUAL named cycle occupies the whole original drawing.
No degree-two premise is needed once exact vertex/edge exhaustion has
already been proved by the graph classifier. Parallel two-edge cycles remain. -/
theorem IsDrawing.exhaustive_cycle_edgesCover_eq_pointSet
    (hd : G.IsDrawing d) {e : β} {u v : Plane} {D : List β}
    (hc : G.IsCycleThrough e u v D)
    (hverts : V(G) = G.walkVertices u D) (hedges : E(G) = {a | a ∈ e :: D}) :
    edgesCover d (e :: D) = pointSet G d := by
  apply Subset.antisymm (edgesCover_subset_pointSet (by
    intro a ha;rw [hedges];exact ha))
  rintro x (hx | hx)
  · have hxD : x ∈ G.walkVertices u D := hverts ▸ hx
    rcases G.mem_walkVertices_iff.mp hxD with rfl | ⟨a,ha,hai⟩
    · exact mem_edgesCover (List.mem_cons_self) (hd.edge_isArcBetween hc.isLink).left_mem
    · obtain ⟨y,hl⟩ := hai
      exact mem_edgesCover (List.mem_cons_of_mem _ ha) (hd.edge_isArcBetween hl).left_mem
  · obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hx
    have haList : a ∈ e :: D := by rw [hedges] at ha;exact ha
    exact mem_edgesCover haList hxa

/-- Existing cycle realization gives a genuine Jordan curve on the SAME
exhaustive cycle pointSet. No new geometric no-cycle premise is assumed. -/
theorem IsDrawing.isJordanCurve_pointSet_of_exhaustive_cycle
    (hd : G.IsDrawing d) {e : β} {u v : Plane} {D : List β}
    (hc : G.IsCycleThrough e u v D)
    (hverts : V(G) = G.walkVertices u D) (hedges : E(G) = {a | a ∈ e :: D}) :
    Schoenflies.IsJordanCurve (pointSet G d) := by
  rw [←hd.exhaustive_cycle_edgesCover_eq_pointSet hc hverts hedges]
  exact hd.cycle_isJordanCurve hc

end Graph

