module
public import MCWDClassification.JordanSeparationBridge
public import Schoenflies.Subarc
@[expose] public section
noncomputable section
open Set Schoenflies
namespace MCWDClassification

/-- An ACTUAL Jordan seam has two genuine boundary banks at every point
inside the target. This local incidence is derived from Jordan separation
and restriction by the same open target, not from a two-cell count. -/
theorem jordan_seam_point_frontier_both_restrictions
    {U C : Set Plane} (hU : IsOpen U) (hC : TauCeti.IsJordanCurve C)
    {x : Plane} (hxU : x ∈ U) (hxC : x ∈ C) :
    x ∈ frontier (U ∩ inside C) ∧ x ∈ frontier (U ∩ outside C) := by
  have hc := jordan_curve_isSeparating hC
  have hin : x ∈ frontier (inside C) := hc.frontier_inside.symm ▸ hxC
  have hout : x ∈ frontier (outside C) := hc.frontier_outside.symm ▸ hxC
  constructor
  · have hh := Set.ext_iff.mp (frontier_inter_open_inter (s := inside C) hU) x
    have hx : x ∈ frontier (inside C ∩ U) :=
      ((show (x ∈ frontier (inside C ∩ U) ∧ x ∈ U) ↔
        (x ∈ frontier (inside C) ∧ x ∈ U) from hh).mpr ⟨hin,hxU⟩).1
    simpa only [inter_comm] using hx
  · have hh := Set.ext_iff.mp (frontier_inter_open_inter (s := outside C) hU) x
    have hx : x ∈ frontier (outside C ∩ U) :=
      ((show (x ∈ frontier (outside C ∩ U) ∧ x ∈ U) ↔
        (x ∈ frontier (outside C) ∧ x ∈ U) from hh).mpr ⟨hout,hxU⟩).1
    simpa only [inter_comm] using hx

/-- EVERY point of an actual proper arc on one Jordan seam, INCLUDING
its two boundary endpoints, is on BOTH restricted side frontiers. Endpoint
incidence is derived by density of the actual open arc, not assumed. -/
theorem proper_arc_on_jordan_seam_frontier_both_restrictions
    {U C P : Set Plane} {p q : Plane} (hU : IsOpen U) (hC : TauCeti.IsJordanCurve C)
    (harc : IsArcBetween P p q) (hPC : P ⊆ C) (hin : P \ {p,q} ⊆ U) :
    P ⊆ frontier (U ∩ inside C) ∩ frontier (U ∩ outside C) := by
  let W := P \ {p,q}
  have hW : W ⊆ frontier (U ∩ inside C) ∩ frontier (U ∩ outside C) := by
    intro x hx
    exact jordan_seam_point_frontier_both_restrictions hU hC (hin hx) (hPC hx.1)
  have hPcl : P ⊆ closure W := by
    intro x hx
    by_cases he : x ∈ ({p,q} : Set Plane)
    · rcases mem_insert_iff.mp he with hxp | hxq
      · exact hxp.symm ▸ harc.left_mem_closure_diff
      · exact (mem_singleton_iff.mp hxq).symm ▸ harc.right_mem_closure_diff
    · exact subset_closure ⟨hx,he⟩
  exact hPcl.trans (closure_minimal hW (isClosed_frontier.inter isClosed_frontier))

/-- A source-faithful SUFFICIENT geometric condition for the all-q bank
trace input: all actual cuts lie on ONE actual Jordan seam. This derives
literal incidence in both restricted sides for every cut; it does NOT
claim that such a seam was selected by the previous topology-only factory.
Identifying these sides with the two actual target cells is separate. -/
theorem jordan_seam_cut_family_frontier_traces
    {U C : Set Plane} (hU : IsOpen U) (hC : TauCeti.IsJordanCurve C)
    (T : Finset (Set Plane))
    (hT : ∀ P ∈ T,∃ p q,IsArcBetween P p q ∧ P \ {p,q} ⊆ U)
    (hTC : ∀ P ∈ T,P ⊆ C) :
    ∀ P ∈ T,P ⊆ frontier (U ∩ inside C) ∩ frontier (U ∩ outside C) := by
  intro P hP
  obtain ⟨p,q,ha,hin⟩ := hT P hP
  exact proper_arc_on_jordan_seam_frontier_both_restrictions hU hC ha (hTC P hP) hin

end MCWDClassification
