module
public import MCWDClassification.GrandOrbitLimitRelation
public import MCWDClassification.GrandOrbitCompactCancellation
public import MCWDClassification.DiscLocallyUniformConvergence
public import MCWDClassification.DiscMetric

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The author's compact cancellation argument applied to actual lifted
orbits: a convergent sequence of deck maps with equal limit-map images
forces eventual coincidence on the surface. -/
theorem grandOrbit_of_convergent_deck_equal_limit_images
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (e : ℕ → DiscAut) (E : DiscAut) (he : Tendsto e atTop (𝓝 E))
    (hdeck : ∀ᶠ n in atTop, e n ∈ discDeckGroup (L.cover n))
    (a b : unitDisc)
    (heq : ∀ᶠ n in atTop,
      G n ((e n).val (liftedDiscIterate L.map 0 n b)) =
        G n (liftedDiscIterate L.map 0 n a)) :
    (L.cover 0).projection b ∈ F.grandOrbit ((L.cover 0).projection a) := by
  let g : ℕ → ℂ → ℂ := fun n => planeExtension (fun u => (G n u : ℂ))
  have hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1) := fun n =>
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (hG n))
  have hgp : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1) := by
    apply ((locallyUniform_disc_iff_planeExtension G id).mp hlim).congr_right
    intro x hx
    exact planeExtension_coe (fun u : unitDisc => (u : ℂ)) ⟨x, hx⟩
  have hbnd (u : unitDisc) (n : ℕ) :
      RiemannDynamics.hyperbolicDistDisk 0 (liftedDiscIterate L.map 0 n u : ℂ) ≤
        RiemannDynamics.hyperbolicDistDisk 0 (u : ℂ) := by
    have h := disc_distance_nonexpansive (L.pointed_lifted_iterate 0 n).1 discZero u
    rw [(L.pointed_lifted_iterate 0 n).2] at h
    exact h
  have hp : ∀ᶠ n in atTop, g n ((e n).val (liftedDiscIterate L.map 0 n b) : ℂ) =
      g n (liftedDiscIterate L.map 0 n a : ℂ) := by
    filter_upwards [heq] with n hn
    simpa only [g, planeExtension_coe] using congrArg (fun u : unitDisc => (u : ℂ)) hn
  have hc := eventually_deck_eq_of_nearIdentity_of_bounded g hg hgp e E he
    (fun n => liftedDiscIterate L.map 0 n b) (fun n => liftedDiscIterate L.map 0 n a)
    (max (RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ)) (RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ)))
    (fun n => (hbnd b n).trans (le_max_left _ _))
    (fun n => (hbnd a n).trans (le_max_right _ _)) hp
  obtain ⟨n, hdn, hcn⟩ := (hdeck.and hc).exists
  exact (L.mem_grandOrbit_iff_deck a b).mpr ⟨n, ⟨e n, hdn⟩, hcn.symm⟩

end MCWDClassification.PreferredDiscLift
