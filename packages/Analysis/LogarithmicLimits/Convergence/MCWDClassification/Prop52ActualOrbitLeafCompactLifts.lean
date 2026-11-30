module
public import MCWDClassification.Prop52ActualWholeLeafCompactLifts

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Every WHOLE leaf through a compact initial orbit set has uniformly
compact disc representatives, for the SAME retained harmonic/leaf data.
This is the actual geometric control needed by source(d)'s sign argument. -/
theorem prop52_compact_orbit_whole_leaves_fixed_disc
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (K : Set (F.U 0)) (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ᶠ n in atTop, ∀ x ∈ K,
      (D (n+A.cutoff)).leaf (F.orbit x (n+A.cutoff)) =
        levelComponent (u (n+A.cutoff)) (F.orbit x (n+A.cutoff)) ∧
      IsCompact ((D (n+A.cutoff)).leaf (F.orbit x (n+A.cutoff))) ∧
      (D (n+A.cutoff)).leaf (F.orbit x (n+A.cutoff)) ⊆
        (P.cover (n+A.cutoff)).projection '' {a : unitDisc | ‖(a : ℂ)‖ ≤ R} := by
  obtain ⟨B, _, hcover⟩ := P.exists_uniform_disc_cover_of_compact_orbits K hK
  let L : Set unitDisc := {a | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ B}
  have hL : IsCompact L := disc_sublevel_isCompact discZero B
  obtain ⟨R, hR, hR1, hwhole⟩ := A.prop52_compact_seed_whole_leaves_fixed_disc u hu D hD L hL
  refine ⟨R, hR, hR1, ?_⟩
  filter_upwards [hwhole] with n hn
  intro x hx
  obtain ⟨a, ha, hax⟩ := hcover (n+A.cutoff) ⟨x, hx, rfl⟩
  have haL : a ∈ L := by
    change RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ B
    change RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < B at ha
    exact ha.le
  simpa only [hax] using hn a haL
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData

