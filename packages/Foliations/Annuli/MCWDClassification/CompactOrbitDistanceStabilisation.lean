module
public import MCWDClassification.CompactIntersectionStabilisation
public import MCWDClassification.DiscOrbitDistance

@[expose] public section
open Set Filter Metric Topology AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Uniformly over a compact set of pairs, every group element improving
on the identity candidate belongs to a sufficiently late subgroup. -/
theorem eventually_contains_distance_candidates
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (A : ℕ → Subgroup DiscAut) (hmono : Monotone A)
    (hexhaust : ∀ e : H, ∃ n, e.val ∈ A n)
    (K : Set unitDisc) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ a ∈ K, ∀ b ∈ K, ∀ e : H,
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (e.val.val b : ℂ) ≤
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) → e.val ∈ A n := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, dist discZero x ≤ R := by
    by_cases hne : K.Nonempty
    · obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn hne (continuous_const.dist continuous_id).continuousOn
      exact ⟨dist discZero x, dist_nonneg, hm⟩
    · exact ⟨0, le_rfl, fun x hx => (hne ⟨x, hx⟩).elim⟩
  let B : Set unitDisc := {x | dist discZero x ≤ 3 * R}
  have hB : IsCompact B := disc_sublevel_isCompact discZero (3 * R)
  have hKB : K ⊆ B := by intro x hx; exact (hR x hx).trans (by linarith)
  filter_upwards [eventually_contains_compact_intersections H A hmono hexhaust B hB] with n hn
  intro a ha b hb e he
  change dist a (e.val.val b) ≤ dist a b at he
  apply hn e
  refine ⟨b, hKB hb, ?_⟩
  change dist discZero (e.val.val b) ≤ 3 * R
  have hab := dist_triangle a discZero b
  have hetri := dist_triangle discZero a (e.val.val b)
  rw [dist_comm a discZero] at hab
  have haR := hR a ha
  have hbR := hR b hb
  linarith

/-- Compact-uniform stabilisation of orbit infimum distances for an increasing
exhaustion of a closed discrete disc group, using compact intersections. -/
theorem eventually_disc_orbit_distances_eq_on_compact
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (A : ℕ → Subgroup DiscAut) (hmono : Monotone A)
    (hAH : ∀ n, A n ≤ H.toSubgroup) (hexhaust : ∀ e : H, ∃ n, e.val ∈ A n)
    (K : Set unitDisc) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ a ∈ K, ∀ b ∈ K,
      discInfDist a (range (fun e : A n => e.val.val b)) =
        discInfDist a (range (fun e : H => e.val.val b)) := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  filter_upwards [eventually_contains_distance_candidates H A hmono hexhaust K hK] with n hn
  intro a ha b hb
  change infDist a _ = infDist a _
  have hneA : (range (fun e : A n => e.val.val b)).Nonempty := ⟨b, ⟨1, rfl⟩⟩
  have hneH : (range (fun e : H => e.val.val b)).Nonempty := ⟨b, ⟨1, rfl⟩⟩
  apply le_antisymm
  · apply (le_infDist hneH).mpr
    rintro _ ⟨e, rfl⟩
    by_cases he : dist a (e.val.val b) ≤ dist a b
    · have hem := hn a ha b hb e he
      exact infDist_le_dist_of_mem ⟨⟨e.val, hem⟩, rfl⟩
    · exact (infDist_le_dist_of_mem (show b ∈ range (fun e : A n => e.val.val b) from
        ⟨1, rfl⟩)).trans (le_of_not_ge he)
  · apply (le_infDist hneA).mpr
    rintro _ ⟨e, rfl⟩
    exact infDist_le_dist_of_mem ⟨⟨e.val, hAH n e.property⟩, rfl⟩

end MCWDClassification
