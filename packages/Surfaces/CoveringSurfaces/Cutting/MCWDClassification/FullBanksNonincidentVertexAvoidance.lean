module
public import MCWDClassification.AnalyticParallelBankVariation
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

/-- A vertex absent from an ORIGINAL compact edge has a positive disk
avoided by EVERY sufficiently small signed full bank. Avoidance is derived
from compactness and the retained uniform bank convergence. -/
theorem actual_full_axis_banks_avoid_nonincident_vertex
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    (p : ℂ) (hp : p ∉ inverseAxisBank e d 0 '' Icc a b) :
    ∃ R η : ℝ,0 < R ∧ 0 < η ∧ ∀ h : ℝ,|h| ≤ η →
      (∀ t ∈ Icc a b,R < ‖inverseAxisBank e d h t-p‖) ∧
      Disjoint (inverseAxisBank e d h '' Icc a b) (closedBall p R) := by
  let β := inverseAxisBank e d 0
  have hβc : ContinuousOn β (Icc a b) := fun t ht =>
    (inverse_axis_offset_bank_regular e hei hd (htarget t ht)).1.continuousAt.continuousWithinAt
  have hK : IsCompact (β '' Icc a b) := isCompact_Icc.image_of_continuousOn hβc
  obtain ⟨ε,hε,hεK⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hp)
  have hdist (t : ℝ) (ht : t ∈ Icc a b) : ε ≤ dist (β t) p := by
    by_contra hh
    exact hεK (mem_ball.mpr (lt_of_not_ge hh)) ⟨t,ht,rfl⟩
  obtain ⟨η,hη,_ht,hcontrol,_hdis⟩ := inverse_axis_parallel_banks_uniform_spherical_control
    e hei hd htarget (show 0 < ε/4 by positivity)
  have hfar (h : ℝ) (hh : |h| ≤ η) (t : ℝ) (ht : t ∈ Icc a b) :
      ε/2 < ‖inverseAxisBank e d h t-p‖ := by
    have hnear := ((hcontrol h hh).2.2 t ht).2.2.1
    have htriangle := dist_triangle (β t) (inverseAxisBank e d h t) p
    rw [dist_comm (β t) (inverseAxisBank e d h t),dist_eq_norm (inverseAxisBank e d h t) p] at htriangle
    have hfar0 := hdist t ht
    change dist (inverseAxisBank e d h t) (β t) < ε/4 at hnear
    linarith
  refine ⟨ε/2,η,half_pos hε,hη,fun h hh => ⟨hfar h hh,?_⟩⟩
  apply disjoint_left.mpr
  rintro z ⟨t,ht,rfl⟩ hz
  have hhfar := hfar h hh t ht
  have hhle : ‖inverseAxisBank e d h t-p‖ ≤ ε/2 := by simpa only [mem_closedBall,dist_eq_norm] using hz
  linarith
end MCWDClassification
