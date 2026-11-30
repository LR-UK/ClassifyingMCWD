module
public import MCWDClassification.DiscStrictSchwarz
public import MCWDClassification.CoverCompactConnectedExhaustion
public import MCWDClassification.DiscAutomorphismValueDirection
public import MCWDClassification.CoverProperness

@[expose] public section
open Set Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

theorem disc_distance_zero_le_of_norm_le (a b : unitDisc)
    (h : ‖(a : ℂ)‖ ≤ ‖(b : ℂ)‖) :
    RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤
      RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact (disc_distance_zero_lt_of_norm_lt a b hlt).le
  · unfold RiemannDynamics.hyperbolicDistDisk
    simp only [norm_zero, zero_sub, norm_neg, heq]
    exact le_rfl

/-- Radial monotonicity and compactness identify a closed hyperbolic ball
at zero as a closed Euclidean subdisc, without choosing an inverse formula. -/
theorem disc_zero_sublevel_isConnected (R : ℝ) (hR : 0 ≤ R) :
    IsConnected {b : unitDisc | RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) ≤ R} := by
  let S := {b : unitDisc | RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) ≤ R}
  have hc : IsCompact S := disc_sublevel_isCompact discZero R
  have hn : S.Nonempty := ⟨discZero, by
    change RiemannDynamics.hyperbolicDistDisk 0 0 ≤ R
    simpa only [RiemannDynamics.hyperbolicDistDisk_self] using hR⟩
  obtain ⟨b, hb, hmax⟩ := hc.exists_isMaxOn hn continuous_subtype_val.norm.continuousOn
  have he : S = {a : unitDisc | ‖(a : ℂ)‖ ≤ ‖(b : ℂ)‖} := by
    ext a
    constructor
    · exact fun ha => hmax ha
    · exact fun ha => (disc_distance_zero_le_of_norm_le a b ha).trans hb
  change IsConnected S
  rw [he]
  exact isConnected_disc_norm_sublevel _ (norm_nonneg _) (mem_ball_zero_iff.mp b.property)

/-- Disc automorphisms transfer connectedness to every closed hyperbolic ball. -/
theorem disc_sublevel_isPreconnected (a : unitDisc) (R : ℝ) :
    IsPreconnected {b : unitDisc |
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤ R} := by
  by_cases hR : 0 ≤ R
  · let e := discAutValueDirectionHomeomorph.symm (a, 1)
    have he0 : e.val discZero = a := by
      have h := congrArg Prod.fst (discAutValueDirectionHomeomorph.apply_symm_apply (a, 1))
      simpa only [discAutValueDirectionHomeomorph_apply] using h
    have hd : ∀ b : unitDisc,
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (e.val b : ℂ) =
          RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) := by
      intro b
      rw [← he0]
      exact holomorphic_disc_homeomorph_distance e.val e.property.1 e.property.2 discZero b
    have he : e.val '' {b : unitDisc | RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) ≤ R} =
        {b : unitDisc | RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤ R} := by
      ext b
      constructor
      · rintro ⟨c, hc, rfl⟩
        simpa only [mem_ofPred_eq, hd] using hc
      · intro hb
        obtain ⟨c, rfl⟩ := e.val.surjective b
        exact ⟨c, by simpa only [mem_ofPred_eq, hd] using hb, rfl⟩
    rw [← he]
    exact (disc_zero_sublevel_isConnected R hR).isPreconnected.image e.val
      e.val.continuous.continuousOn
  · have he : {b : unitDisc |
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤ R} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hR ((RiemannDynamics.hyperbolicDistDisk_nonneg _ _).trans hb)
    rw [he]
    exact isPreconnected_empty

/-- The nearest-lift ball formula transfers connectedness to the surface. -/
theorem coverClosedBall_isPreconnected
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (x : M) (R : ℝ) :
    IsPreconnected {y | coverDistance p x y ≤ R} := by
  obtain ⟨a, rfl⟩ := p.surjective x
  rw [coverClosedBall_eq_image]
  exact (disc_sublevel_isPreconnected a R).image p.projection p.continuous.continuousOn

end MCWDClassification
