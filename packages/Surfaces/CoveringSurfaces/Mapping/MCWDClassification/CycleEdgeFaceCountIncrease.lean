module
public import MCWDClassification.CycleEdgeFaceMerging
public import MCWDClassification.FiniteComponentMergingCount

@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Graph
namespace Graph

/-- Restoring a genuine native cycle edge adds AT LEAST one actual face.
The deleted drawing's face finiteness and count bound are DERIVED from
actual full-face finiteness, the Jordan merger and actual onto coverage.
No polygonal/two-connected/PL/Euler premise, no replacement drawing. -/
theorem IsDrawing.cycle_edge_deletion_face_count
    {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane} [G.Finite]
    (hd : G.IsDrawing d) {e : β} (he : G.LiesOnCycle e)
    (hfaces : (face G d '' exterior G d).Finite) :
    (face (G.deleteEdges {e}) d '' exterior (G.deleteEdges {e}) d).Finite ∧
      (face (G.deleteEdges {e}) d '' exterior (G.deleteEdges {e}) d).ncard + 1 ≤
        (face G d '' exterior G d).ncard := by
  have hunion := pointSet_eq_delete_edge_union (d := d) he.edge_mem
  have hsub : exterior G d ⊆ exterior (G.deleteEdges {e}) d := by
    intro x hx hxdel
    exact hx (hunion.symm ▸ Or.inl hxdel)
  apply MCWDClassification.finite_component_count_increase_of_merging hsub hfaces
  · intro p hp
    exact hd.exists_full_face_point_in_deleted_cycle_face he hp
  · exact hd.exists_two_faces_merged_by_cycle_edge_deletion he

end Graph

