module
public import MCWDClassification.EssentiallyThickDiscreteLimit
public import MCWDClassification.InjectivityDisplacement

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
namespace MCWDClassification.PreferredDiscLift

/-- The deck correction between two lifts tending to zero is eventually
identity in the essentially thick, noncontracting case. This is the correction
step in the author's revised thick-case proof of Theorem 6.1. -/
theorem eventually_deck_eq_one_of_moving_points_zero
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z)) (hthick : F.EssentiallyThick)
    (e : ∀ n, discDeckGroup (P.cover n)) (x y : ℕ → unitDisc)
    (hx : Tendsto x atTop (𝓝 discZero)) (hy : Tendsto y atTop (𝓝 discZero))
    (he : ∀ n, (e n).val.val (x n) = y n) :
    ∀ᶠ n in atTop, e n = 1 := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  have hdx : Tendsto (fun n => dist discZero (x n)) atTop (𝓝 0) := by
    simpa only [dist_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => discZero) atTop (𝓝 discZero)).dist hx
  have hdy : Tendsto (fun n => dist discZero (y n)) atTop (𝓝 0) := by
    simpa only [dist_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => discZero) atTop (𝓝 discZero)).dist hy
  have hb (n : ℕ) : dist discZero ((e n).val.val discZero) ≤
      dist discZero (y n) + dist discZero (x n) := by
    have ht := dist_triangle discZero ((e n).val.val (x n)) ((e n).val.val discZero)
    have hi := holomorphic_disc_homeomorph_distance (e n).val.val
      (e n).val.property.1 (e n).val.property.2 (x n) discZero
    change dist ((e n).val.val (x n)) ((e n).val.val discZero) = dist (x n) discZero at hi
    rw [hi, he n, dist_comm (x n) discZero] at ht
    exact ht
  have hd : Tendsto (fun n => dist discZero ((e n).val.val discZero)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) hb (by simpa only [zero_add] using hdy.add hdx)
  have hsmall : Tendsto (fun n => ENNReal.ofReal
      (RiemannDynamics.hyperbolicDistDisk 0 ((e n).val.val discZero : ℂ) / 2)) atTop (𝓝 0) := by
    change Tendsto (fun n => ENNReal.ofReal (dist discZero ((e n).val.val discZero) / 2)) atTop (𝓝 0)
    simpa only [zero_div, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hd.div_const 2)
  obtain ⟨c, hc, hr⟩ := P.essentiallyThick_radius_lower_bound hs hthick
  filter_upwards [hr, hsmall.eventually (gt_mem_nhds hc)] with n hn hlt
  by_contra hne
  have h := injectivityRadius_le_half_deck_displacement (P.cover n) (e n) hne discZero
  rw [P.cover_zero, injectivityRadius_independent (P.cover n) (F.discCover n)] at h
  exact (not_lt_of_ge (hn.trans h)) hlt

end MCWDClassification.PreferredDiscLift
