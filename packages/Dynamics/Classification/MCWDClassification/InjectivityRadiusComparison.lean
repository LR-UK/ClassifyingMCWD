module
public import MCWDClassification.MinimisingDeckDisplacement
public import MCWDClassification.InjectivityDisplacement
public import MCWDClassification.InjectivityCoverIndependence
public import MCWDClassification.PreferredLiftBridges
public import MCWDClassification.OrbitDistanceAlternatives

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification

/-- Moving the base point increases injectivity radius by at most the
hyperbolic distance moved. Use a shortest deck displacement, the triangle
inequality and invariance of disc distance under the deck map. -/
theorem injectivityRadius_le_center_radius_add_distance
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (y : M) :
    injectivityRadius p y ≤ injectivityRadius p (p.projection discZero) +
      ENNReal.ofReal (coverDistance p (p.projection discZero) y) := by
  by_cases hsc : SimplyConnectedSpace M
  · let := hsc
    rw [injectivityRadius_eq_top_of_simplyConnected p (p.projection discZero)]
    simp
  · obtain ⟨γ, hγ, hr⟩ := exists_minimising_deck_displacement p hsc
    obtain ⟨b, hb, hd⟩ := exists_minimising_lift p discZero y
    have h₁ := RiemannDynamics.hyperbolicDistDisk_triangle b.property discZero.property
      (γ.val.val b).property
    have h₂ := RiemannDynamics.hyperbolicDistDisk_triangle discZero.property
      (γ.val.val discZero).property (γ.val.val b).property
    have hi := holomorphic_disc_homeomorph_distance γ.val.val γ.val.property.1
      γ.val.property.2 discZero b
    rw [hi] at h₂
    rw [RiemannDynamics.hyperbolicDistDisk_comm (b : ℂ) (discZero : ℂ)] at h₁
    have hbound : RiemannDynamics.hyperbolicDistDisk (b : ℂ) (γ.val.val b : ℂ) / 2 ≤
        RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (γ.val.val discZero : ℂ) / 2 +
        RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (b : ℂ) := by linarith
    have hu := injectivityRadius_le_half_deck_displacement p γ hγ b
    rw [hb] at hu
    rw [hr, hd]
    apply hu.trans
    have hn₁ := RiemannDynamics.hyperbolicDistDisk_nonneg (discZero : ℂ) (γ.val.val discZero : ℂ)
    have hn₂ := RiemannDynamics.hyperbolicDistDisk_nonneg (discZero : ℂ) (b : ℂ)
    have he := ENNReal.ofReal_add (div_nonneg hn₁ (by norm_num : (0 : ℝ) ≤ 2)) hn₂
    have hh := ENNReal.ofReal_le_ofReal hbound
    rw [he] at hh
    simpa only [discZero] using hh

/-- Along two system orbits, radii differ by at most their initial distance.
This uniform bound is the basepoint comparison needed for the radius
alternative in Theorem 6.1; infinite radii are retained. -/
theorem HyperbolicSystem.orbit_radius_le_add_initial_distance
    (F : HyperbolicSystem) (z w : F.U 0) (n : ℕ) :
    F.orbitInjectivityRadius n w ≤ F.orbitInjectivityRadius n z +
      ENNReal.ofReal (F.orbitDistance 0 z w) := by
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  have h := injectivityRadius_le_center_radius_add_distance (P.cover n) (F.orbit w n)
  rw [P.cover_zero,
    injectivityRadius_independent (P.cover n) (F.discCover n),
    injectivityRadius_independent (P.cover n) (F.discCover n),
    coverDistance_independent (P.cover n) (F.discCover n)] at h
  have hanti : Antitone (fun k => F.orbitDistance k z w) :=
    antitone_nat_of_succ_le (fun k => F.orbitDistance_succ_le k z w)
  exact h.trans (add_le_add_right (ENNReal.ofReal_le_ofReal (hanti (Nat.zero_le n))) _)

end MCWDClassification
