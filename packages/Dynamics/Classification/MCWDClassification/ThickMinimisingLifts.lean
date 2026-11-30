module
public import MCWDClassification.ThickSmallDeckIdentity
public import MCWDClassification.CoverProperness

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Nearest lifts of a contracting pair eventually form an orbit of the
preferred lift in the thick, noncontracting case. This follows the deck
correction argument in the author's revised proof of Theorem 6.1. -/
theorem exists_eventually_coherent_minimising_lifts
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z)) (hthick : F.EssentiallyThick)
    (w : F.U 0) (hzero : Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0)) :
    ∃ b : ℕ → unitDisc,
      (∀ n, (P.cover n).projection (b n) = F.orbit w n) ∧
      (∀ n, RiemannDynamics.hyperbolicDistDisk 0 (b n : ℂ) = F.orbitDistance n z w) ∧
      Tendsto b atTop (𝓝 discZero) ∧
      (∀ᶠ n in atTop, P.map n (b n) = b (n + 1)) := by
  choose b hb hd using fun n => exists_minimising_lift (P.cover n) discZero (F.orbit w n)
  have hdist (n : ℕ) : RiemannDynamics.hyperbolicDistDisk 0 (b n : ℂ) =
      F.orbitDistance n z w := by
    change RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (b n : ℂ) = _
    rw [← hd n, P.cover_zero]
    exact coverDistance_independent (P.cover n) (F.discCover n) _ _
  have hbzero : Tendsto b atTop (𝓝 discZero) := by
    let : MetricSpace unitDisc := discMetricSpace
    let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
    apply tendsto_iff_dist_tendsto_zero.mpr
    change Tendsto (fun n => RiemannDynamics.hyperbolicDistDisk (b n : ℂ) 0) atTop (𝓝 0)
    have heq : (fun n => RiemannDynamics.hyperbolicDistDisk (b n : ℂ) 0) =
        (fun n => F.orbitDistance n z w) := funext fun n =>
      (RiemannDynamics.hyperbolicDistDisk_comm _ _).trans (hdist n)
    rw [heq]
    exact hzero
  let x : ℕ → unitDisc := fun n => match n with
    | 0 => b 0
    | k + 1 => P.map k (b k)
  have hxzero : Tendsto x atTop (𝓝 discZero) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    let : MetricSpace unitDisc := discMetricSpace
    let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
    apply tendsto_iff_dist_tendsto_zero.mpr
    change Tendsto (fun n => RiemannDynamics.hyperbolicDistDisk (P.map n (b n) : ℂ) 0) atTop (𝓝 0)
    apply squeeze_zero (fun n => RiemannDynamics.hyperbolicDistDisk_nonneg _ _)
      (fun n => ?_) hzero
    have h := disc_distance_nonexpansive (P.holomorphic n) discZero (b n)
    rw [P.map_zero] at h
    change RiemannDynamics.hyperbolicDistDisk 0 (P.map n (b n) : ℂ) ≤
      RiemannDynamics.hyperbolicDistDisk 0 (b n : ℂ) at h
    rw [hdist] at h
    simpa only [RiemannDynamics.hyperbolicDistDisk_comm] using h
  have hproj (n : ℕ) : (P.cover n).projection (x n) = (P.cover n).projection (b n) := by
    cases n with
    | zero => rfl
    | succ n =>
      change (P.cover (n + 1)).projection (P.map n (b n)) = (P.cover (n + 1)).projection (b (n + 1))
      rw [hb]
      have h := congrFun (P.intertwines n) (b n)
      simpa only [Function.comp_apply, hb, HyperbolicSystem.orbit_succ] using h.symm
  choose e he using fun n => exists_discDeckGroup_element (P.cover n) (x n) (b n) (hproj n)
  have hid := P.eventually_deck_eq_one_of_moving_points_zero hs hthick e x b hxzero hbzero he
  refine ⟨b, hb, hdist, hbzero, ?_⟩
  have hshift : ∀ᶠ n in atTop, e (n + 1) = 1 :=
    (tendsto_add_atTop_nat 1).eventually hid
  filter_upwards [hshift] with n hn
  have h := he (n + 1)
  rw [hn] at h
  exact h

end MCWDClassification.PreferredDiscLift

