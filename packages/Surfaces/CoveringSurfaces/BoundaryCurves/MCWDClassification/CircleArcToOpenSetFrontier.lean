module
public import MCWDClassification.OpenSetCurveFirstExit
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology
namespace MCWDClassification

/-- A source circle with a point inside an open set and another outside has
an actual positively oriented circular arc from the inside point to the
frontier, of angular length at most2π, with all earlier points still inside.
The original circle parameter is retained for its density integral. -/
theorem exists_circle_arc_to_open_set_frontier
    {U : Set ℂ} (hU : IsOpen U) {R : ℝ} (hR : 0 < R)
    {x q : ℂ} (hx : x ∈ U) (hxR : ‖x‖ = R) (hq : q ∉ U) (hqR : ‖q‖ = R) :
    ∃ a b : ℝ, a < b ∧ b ≤ a + 2*Real.pi ∧ circleMap 0 R a = x ∧
      circleMap 0 R b ∈ frontier U ∧ ∀ t ∈ Ico a b, circleMap 0 R t ∈ U := by
  have hxrange : x ∈ range (circleMap 0 R) := by
    rw [range_circleMap,abs_of_pos hR]
    simpa only [mem_sphere,dist_zero_right] using hxR
  obtain ⟨a,ha⟩ := hxrange
  have hqrange : q ∈ range (circleMap 0 R) := by
    rw [range_circleMap,abs_of_pos hR]
    simpa only [mem_sphere,dist_zero_right] using hqR
  rw [←(periodic_circleMap 0 R).image_Ioc Real.two_pi_pos a] at hqrange
  obtain ⟨c,hc,hcq⟩ := hqrange
  have hT : 0 < c-a := sub_pos.mpr hc.1
  obtain ⟨τ,hτ,hτT,hfront,hbefore⟩ := continuous_curve_first_exit_open
    (fun t : ℝ => circleMap 0 R (a+t))
    ((continuous_circleMap 0 R).comp (continuous_const.add continuous_id)) hU hT
    (by simpa only [add_zero,ha] using hx)
    (by simpa only [add_sub_cancel,hcq] using hq)
  refine ⟨a,a+τ,by linarith,by linarith [hc.2],ha,hfront,?_⟩
  intro t ht
  have hmem := hbefore (t-a) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simpa only [add_sub_cancel] using hmem

end MCWDClassification
