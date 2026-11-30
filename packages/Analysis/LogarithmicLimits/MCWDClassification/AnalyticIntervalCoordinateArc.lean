module
public import MCWDClassification.AnalyticCoordinateArcPullback
public import MCWDClassification.AnnularCoordinatePullbackArc
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section
open Set Function
namespace MCWDClassification

/-- The standard real-parameter extension of a continuous interval arc is
analytic on the interval whenever its regular holomorphic coordinate is
the affine joining segment. The endpoint claim is analytic-within. -/
theorem analyticOn_interval_arc_of_coordinate_lineMap
    (β : C(Icc (0 : ℝ) 1, ℂ)) (q : ℂ → ℂ) (A B : ℂ)
    (hq : ∀ t, AnalyticAt ℂ q (β t))
    (hd : ∀ t, deriv q (β t) ≠ 0)
    (hline : ∀ t, q (β t) = AffineMap.lineMap A B (t : ℝ)) :
    AnalyticOn ℝ (fun s => β (projIcc 0 1 (by norm_num) s)) (Icc (0 : ℝ) 1) := by
  apply analyticOn_of_coordinate_lineMap q _ _ A B
  · intro s hs
    rw [projIcc_of_mem _ hs]
    exact hq ⟨s, hs⟩
  · intro s hs
    rw [projIcc_of_mem _ hs]
    exact hd ⟨s, hs⟩
  · exact (β.continuous.comp continuous_projIcc).continuousOn
  · intro s hs
    rw [projIcc_of_mem _ hs]
    exact hline ⟨s, hs⟩

/-- Every interval arc in the eventual regular compact region whose coordinate
is an affine segment is analytic within its parameter interval. This uses
exactly the inverse-coordinate construction in original lines 912--915. -/
theorem eventually_analytic_interval_coordinate_arcs
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (Metric.ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id Filter.atTop (Metric.ball (0 : ℂ) 1))
    (hm : ∀ n, MapsTo (g n) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hi : InjOn φ (Metric.ball (0 : ℂ) 1)) {R : ℝ} (hR : R < 1) :
    ∀ᶠ n in Filter.atTop, ∀ β : C(Icc (0 : ℝ) 1, ℂ),
      (∀ t, β t ∈ Metric.closedBall (0 : ℂ) R) →
      ∀ A B : ℂ, (∀ t, φ (g n (β t)) = AffineMap.lineMap A B (t : ℝ)) →
      AnalyticOn ℝ (fun s => β (projIcc 0 1 (by norm_num) s)) (Icc (0 : ℝ) 1) := by
  filter_upwards [eventually_coordinate_deriv_ne_zero_on_closedDisc
    g hg hlim hm φ hφ hi hR] with n hn
  intro β hβ A B hline
  apply analyticOn_interval_arc_of_coordinate_lineMap β (φ ∘ g n) A B
  · intro t
    have ht : β t ∈ Metric.ball (0 : ℂ) 1 :=
      (Metric.mem_closedBall.mp (hβ t)).trans_lt hR
    exact (hφ.comp (hg n) (hm n)).analyticAt (Metric.isOpen_ball.mem_nhds ht)
  · intro t
    exact hn (β t) (hβ t)
  · exact hline
end MCWDClassification
