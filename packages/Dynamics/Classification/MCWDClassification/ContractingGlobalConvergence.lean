module
public import MCWDClassification.ContractingLimitZero
public import MCWDClassification.DiscMetric
public import MCWDClassification.OrbitBehaviour

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The contracting branch of Lemma 4.1: convergence of the lifted orbits
at zero implies contraction of every pair downstairs. -/
theorem PreferredDiscLift.globallyContracting_of_infinitesimallyContracting
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyContracting) : F.GloballyContracting := by
  have ht (x : unitDisc) : Tendsto (fun n => liftedDiscIterate L.map 0 n x)
      atTop (𝓝 discZero) := by
    apply tendsto_subtype_rng.mpr
    simpa only [planeExtension_coe, Pi.zero_apply, discZero] using
      (L.iterates_tendsto_zero_of_contracting hF).tendsto_at x.property
  intro a b
  obtain ⟨x, rfl⟩ := (L.cover 0).surjective a
  obtain ⟨y, rfl⟩ := (L.cover 0).surjective b
  have hd : Tendsto (fun n => RiemannDynamics.hyperbolicDistDisk
      (liftedDiscIterate L.map 0 n x : ℂ)
      (liftedDiscIterate L.map 0 n y : ℂ)) atTop (𝓝 0) := by
    have hzero (u : unitDisc) : Tendsto (fun n =>
        RiemannDynamics.hyperbolicDistDisk (discZero : ℂ)
          (liftedDiscIterate L.map 0 n u : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, RiemannDynamics.hyperbolicDistDisk_self] using
        (disc_distance_continuous discZero).continuousAt.tendsto.comp (ht u)
    have hsum := (hzero x).add (hzero y)
    simp only [zero_add] at hsum
    apply squeeze_zero (fun n => RiemannDynamics.hyperbolicDistDisk_nonneg _ _) _ hsum
    intro n
    simpa only [RiemannDynamics.hyperbolicDistDisk_comm
      (liftedDiscIterate L.map 0 n x : ℂ) (discZero : ℂ)] using
      RiemannDynamics.hyperbolicDistDisk_triangle
        (liftedDiscIterate L.map 0 n x).property discZero.property
        (liftedDiscIterate L.map 0 n y).property
  apply squeeze_zero (fun n => coverDistance_nonneg _ _ _) _ hd
  intro n
  rw [coverDistance_independent (F.discCover n) (L.cover n),
    ← L.lifted_orbit_projects n x, ← L.lifted_orbit_projects n y]
  exact coverDistance_le _ _ _

end MCWDClassification



