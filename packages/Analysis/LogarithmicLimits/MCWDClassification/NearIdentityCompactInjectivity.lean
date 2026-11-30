module
public import FunctionTheory.Conformal.UnivalenceStability
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace MCWDClassification

/--Source: source/MCWD.pdf.                 
                                                                        -/
theorem eventually_injOn_closedDisc_of_locallyUniform_id
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    {r : ℝ} (hr : r < 1) :
    ∀ᶠ n in atTop, InjOn (g n) (closedBall (0 : ℂ) r) := by
  let R := (1 + r) / 2
  let t := (1 - r) / 2
  let δ := (1 - r) / 8
  have ht : 0 < t := by dsimp [t]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδt : 2 * δ < t := by dsimp [δ, t]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    exact (mem_closedBall.mp hz).trans_lt hR
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : ℂ) R)).mp (hlim.mono hsub)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn
  apply FunctionTheory.injOn_of_close_to_id (U := closedBall (0 : ℂ) R)
    ht hδt ?_ ((hg n).mono hsub) ?_
  · intro x hx y hy
    apply mem_closedBall.mpr
    have hxy := mem_ball.mp hy
    have hx0 := mem_closedBall.mp hx
    have htri := dist_triangle y x (0 : ℂ)
    dsimp [t] at hxy
    dsimp [R]
    linarith
  · intro z hz
    simpa only [id_eq, dist_comm] using (hn z hz).le

/--Source: source/MCWD.pdf.                      
                                                                          -/
theorem eventually_eq_of_nearIdentity_equal_images
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    {r : ℝ} (hr : r < 1) (x y : ℕ → ℂ)
    (hx : ∀ᶠ n in atTop, x n ∈ closedBall (0 : ℂ) r)
    (hy : ∀ᶠ n in atTop, y n ∈ closedBall (0 : ℂ) r)
    (he : ∀ᶠ n in atTop, g n (x n) = g n (y n)) :
    ∀ᶠ n in atTop, x n = y n := by
  filter_upwards [eventually_injOn_closedDisc_of_locallyUniform_id g hg hlim hr,
    hx, hy, he] with n hn hxn hyn hen
  exact hn hxn hyn hen

end MCWDClassification
