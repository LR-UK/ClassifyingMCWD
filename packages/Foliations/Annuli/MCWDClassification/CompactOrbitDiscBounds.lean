module
public import MCWDClassification.CompactCoverDistanceStabilisation
public import MCWDClassification.PreferredLiftNormality
public import MCWDClassification.GrandOrbits

@[expose] public section
open Set AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The opening compact-set bound in the proof of Theorem 4.7 (original
LaTeX line 899): one fixed hyperbolic disc projects onto every forward
image of the compact set. The bound propagates by Schwarz--Pick. -/
theorem exists_uniform_disc_cover_of_compact_orbits
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (K : Set (F.U 0)) (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      (fun x => F.orbit x n) '' K ⊆
        (P.cover n).projection ''
          {a : unitDisc | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < R} := by
  obtain ⟨L, hL, hKL⟩ := exists_compact_cover_lifts (P.cover 0) K hK
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ a ∈ L,
      RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ r := by
    by_cases hne : L.Nonempty
    · obtain ⟨a, ha, hm⟩ := hL.exists_isMaxOn hne
        (disc_distance_continuous discZero).continuousOn
      exact ⟨_, hm⟩
    · exact ⟨0, fun a ha => (hne ⟨a, ha⟩).elim⟩
  refine ⟨max 0 r + 1, by positivity, ?_⟩
  intro n y hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨a, ha, hax⟩ := hKL hx
  refine ⟨liftedDiscIterate P.map 0 n a, ?_, ?_⟩
  · have hb := disc_distance_nonexpansive (P.pointed_lifted_iterate 0 n).1 discZero a
    rw [(P.pointed_lifted_iterate 0 n).2] at hb
    exact lt_of_le_of_lt (hb.trans (hr a ha)) (by linarith [le_max_right (0 : ℝ) r])
  · rw [P.lifted_orbit_projects, hax]

end MCWDClassification.PreferredDiscLift
