module
public import MCWDClassification.BolschMovingCutOpenness

@[expose] public section
noncomputable section
open Set Metric
open scoped Topology

namespace MCWDClassification

/-- Closure points of the smaller marked cut that remain inside the original
open domain belong to every strictly larger marked cut. This is the actual
component step in Bolsch's moving-boundary annular inclusion. -/
theorem bolsch_radial_cut_closure_subset_larger_cut {G : Set ℂ} (hG : IsOpen G)
    (b c : ℂ) {r s : ℝ} (hrs : r < s) :
    closure (connectedComponentIn (G ∩ ball c r) b) ∩ G ⊆
      connectedComponentIn (G ∩ ball c s) b := by
  let C := connectedComponentIn (G ∩ ball c r) b
  let F := G ∩ ball c s
  let D := connectedComponentIn F b
  have hF : IsOpen F := hG.inter isOpen_ball
  intro x hx
  have hclball : closure C ⊆ closedBall c r :=
    closure_minimal ((connectedComponentIn_subset _ _).trans
      (inter_subset_right.trans ball_subset_closedBall)) isClosed_closedBall
  have hxF : x ∈ F := ⟨hx.2, (hclball hx.1).trans_lt hrs⟩
  have hxDcl : x ∈ closure D := closure_mono (bolsch_radial_cut_mono G b c hrs.le) hx.1
  have hxE : x ∈ connectedComponentIn F x := mem_connectedComponentIn hxF
  obtain ⟨y, hyE, hyD⟩ := mem_closure_iff_nhds.mp hxDcl
    (connectedComponentIn F x) (hF.connectedComponentIn.mem_nhds hxE)
  have heq : connectedComponentIn F x = D :=
    (connectedComponentIn_eq hyE).trans (connectedComponentIn_eq hyD).symm
  change x ∈ D
  exact heq ▸ hxE

/-- Every actual relative-boundary point at an intermediate radius lies in
the larger cut and outside the smaller cut. This is the pointwise geometric
inclusion underlying Bolsch's Fubini area-increment inequality. -/
theorem bolsch_relative_frontier_subset_cut_increment {G : Set ℂ} (hG : IsOpen G)
    (b c : ℂ) {a r s : ℝ} (har : a < r) (hrs : r < s) :
    frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G ⊆
      connectedComponentIn (G ∩ ball c s) b \
        connectedComponentIn (G ∩ ball c a) b := by
  intro x hx
  refine ⟨bolsch_radial_cut_closure_subset_larger_cut hG b c hrs ⟨hx.1.1, hx.2⟩, ?_⟩
  intro hxa
  have hd : dist x c = r := bolsch_radial_cut_relative_frontier_subset_sphere hG b c r hx
  have hxball : dist x c < a := (connectedComponentIn_subset _ _ hxa).2
  linarith

/-- Read the intermediate radius from each point's distance to the centre.
The resulting measurable plane annular weight is supported in exactly the
actual moving-cut increment used for the area comparison. -/
theorem bolsch_boundary_annular_weight_support {G : Set ℂ} (hG : IsOpen G)
    (b c : ℂ) (a s : ℝ) :
    {z : ℂ | a < dist z c ∧ dist z c < s} ∩
      {z : ℂ | z ∈ frontier (connectedComponentIn (G ∩ ball c (dist z c)) b) ∩ G} ⊆
    connectedComponentIn (G ∩ ball c s) b \
      connectedComponentIn (G ∩ ball c a) b := by
  intro z hz
  exact bolsch_relative_frontier_subset_cut_increment hG b c hz.1.1 hz.1.2 hz.2

end MCWDClassification
