module
public import MCWDClassification.ActualBankCircleSideAvoidance
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

/-- The actual compact tail of an original embedded axis edge stays a
uniform positive distance from its initial vertex, even after a small
signed bank displacement. Disk avoidance is DERIVED from injectivity,
compactness and the retained uniform bank convergence. -/
theorem actual_axis_bank_compact_tail_avoids_vertex_discs
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a c b : ℝ} (hd : d ≠ 0) (hac : a < c) (hcb : c ≤ b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target) :
    ∃ R η : ℝ,0 < R ∧ 0 < η ∧ ∀ h : ℝ,|h| ≤ η →
      (∀ t ∈ Icc c b,R < ‖inverseAxisBank e d h t-inverseAxisBank e d 0 a‖) ∧
      Disjoint (inverseAxisBank e d h '' Icc c b) (closedBall (inverseAxisBank e d 0 a) R) := by
  let p := inverseAxisBank e d 0 a
  let β := inverseAxisBank e d 0
  have hab : a ≤ b := hac.le.trans hcb
  have hβc : ContinuousOn β (Icc a b) := fun t ht =>
    (inverse_axis_offset_bank_regular e hei hd (htarget t ht)).1.continuousAt.continuousWithinAt
  have hβi : InjOn β (Icc a b) := by
    intro t ht u hu heq
    have he := e.symm.injOn (htarget t ht) (htarget u hu) heq
    have him := congrArg Complex.im he
    simpa only [inverseAxisOffsetCoord_im,mul_right_inj' hd] using him
  let K := β '' Icc c b
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (hβc.mono hsub)
  have hp : p ∉ K := by
    rintro ⟨t,ht,heq⟩
    have hh := hβi (hsub ht) (left_mem_Icc.mpr hab) heq
    linarith [ht.1]
  obtain ⟨ε,hε,hεK⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hp)
  have hdist (t : ℝ) (ht : t ∈ Icc c b) : ε ≤ dist (β t) p := by
    by_contra hh
    exact hεK (mem_ball.mpr (lt_of_not_ge hh)) ⟨t,ht,rfl⟩
  obtain ⟨η,hη,_ht,hcontrol,_hdis⟩ := inverse_axis_parallel_banks_uniform_spherical_control
    e hei hd (fun t ht => htarget t (hsub ht)) (show 0 < ε/4 by positivity)
  have hfar (h : ℝ) (hh : |h| ≤ η) (t : ℝ) (ht : t ∈ Icc c b) :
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
