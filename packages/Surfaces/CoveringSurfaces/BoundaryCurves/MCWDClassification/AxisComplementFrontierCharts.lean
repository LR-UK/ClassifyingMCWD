module
public import MCWDClassification.LocalHalfPlaneFrontier
public import MCWDClassification.TopologicalAxisCoordinateGerms
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- A genuine local full-axis carrier has the SAME actual local frontier
when removed. The frontier identity is derived from the coordinate image,
not from an assumed empty-interior or frontier-equality certificate. -/
theorem axis_coordinate_frontier_complement
    {K : Set ℂ} (e : OpenPartialHomeomorph ℂ ℂ)
    (haxis : ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0) :
    ∀ w ∈ e.source,w ∈ frontier Kᶜ ↔ (e w).re = 0 := by
  have himage : e.IsImage K {z : ℂ | z.re = 0} := fun w hw => (haxis w hw).symm
  have hlineClosed : IsClosed {z : ℂ | z.re ≤ 0} := isClosed_le Complex.continuous_re continuous_const
  have hlineInterior : interior {z : ℂ | z.re = 0} = ∅ := by
    rw [←Complex.frontier_setOfPred_re_le]
    exact interior_frontier hlineClosed
  have hline : frontier {z : ℂ | z.re = 0} = {z : ℂ | z.re = 0} := by
    rw [(isClosed_eq Complex.continuous_re continuous_const).frontier_eq,hlineInterior,sdiff_empty]
  have hh := himage.compl.frontier
  simp only [frontier_compl,hline] at hh
  intro w hw
  rw [frontier_compl]
  exact (hh.apply_mem_iff hw).symm
end MCWDClassification
