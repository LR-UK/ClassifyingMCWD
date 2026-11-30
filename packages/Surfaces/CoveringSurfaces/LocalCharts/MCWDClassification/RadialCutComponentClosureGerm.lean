module
public import MCWDClassification.BolschRadialCutComponents
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace MCWDClassification

/-- Near a point of its closure lying in the original open domain, an
ACTUAL marked radial-cut component has precisely the closed-ball germ.
A small convex ball inside the original domain proves the local component
membership; no one-sided or half-arc chart is assumed. -/
theorem radial_cut_component_closure_germ_at_domain_point
    {W : Set ℂ} (hW : IsOpen W) (a : ℂ) {R : ℝ} (hR : 0 < R)
    {p : ℂ} (hp : p ∈ closure (connectedComponentIn (W ∩ ball (0 : ℂ) R) a))
    (hpW : p ∈ W) :
    ∀ᶠ w in 𝓝 p,
      w ∈ closure (connectedComponentIn (W ∩ ball (0 : ℂ) R) a) ↔
      w ∈ closedBall (0 : ℂ) R := by
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp hW p hpW
  obtain ⟨x,hxB,hxC⟩ := mem_closure_iff_nhds.mp hp (ball p ε) (ball_mem_nhds p hε)
  have hxS : x ∈ ball p ε ∩ ball (0 : ℂ) R :=
    ⟨hxB,(connectedComponentIn_subset _ _ hxC).2⟩
  have hS : ball p ε ∩ ball (0 : ℂ) R ⊆ C := by
    have hpre : IsPreconnected (ball p ε ∩ ball (0 : ℂ) R) :=
      ((convex_ball p ε).inter (convex_ball (0 : ℂ) R)).isPreconnected
    have hinto := hpre.subset_connectedComponentIn hxS
      (show ball p ε ∩ ball (0 : ℂ) R ⊆ W ∩ ball (0 : ℂ) R from
        fun w hw => ⟨hεW hw.1,hw.2⟩)
    change ball p ε ∩ ball (0 : ℂ) R ⊆ connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    rw [connectedComponentIn_eq hxC]
    exact hinto
  have hcl : closure C ⊆ closedBall (0 : ℂ) R :=
    closure_minimal ((connectedComponentIn_subset _ _).trans
      (inter_subset_right.trans ball_subset_closedBall)) isClosed_closedBall
  filter_upwards [ball_mem_nhds p hε] with w hw
  refine ⟨fun h => hcl h,fun h => ?_⟩
  apply closure_mono hS
  apply isOpen_ball.inter_closure
  exact ⟨hw,(closure_ball (0 : ℂ) hR.ne').symm ▸ h⟩

end MCWDClassification

