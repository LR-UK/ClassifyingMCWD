module
public import MCWDClassification.CoverProperness
public import MCWDClassification.CompactOrbitDistanceStabilisation

@[expose] public section
open Set Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A compact surface set has a compact set of disc lifts. This is not
compactness of the entire inverse image of the set. -/
theorem exists_compact_cover_lifts
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (K : Set M) (hK : IsCompact K) :
    ∃ L : Set unitDisc, IsCompact L ∧ K ⊆ p.projection '' L := by
  let := coverMetricSpace p
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ K, dist (p.projection discZero) x ≤ R := by
    by_cases hne : K.Nonempty
    · obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn hne (continuous_const.dist continuous_id).continuousOn
      exact ⟨_, hm⟩
    · exact ⟨0, fun x hx => (hne ⟨x, hx⟩).elim⟩
  refine ⟨{a | RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (a : ℂ) ≤ R},
    disc_sublevel_isCompact discZero R, ?_⟩
  intro x hx
  obtain ⟨a, ha, hd⟩ := exists_minimising_lift p discZero x
  exact ⟨a, by change RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (a : ℂ) ≤ R; rw [← hd]; exact hR x hx, ha⟩

/-- The author's compact-uniform metric argument descends through compatible
covering maps with identity disc lifts. No pointwise/local equivalence is used. -/
theorem cover_distances_stabilise_on_compact
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T1Space (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (T : ∀ n, M 0 → M n)
    (hT : ∀ n a, (p n).projection a = T n ((p 0).projection a))
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (hmono : Monotone (fun n => discDeckGroup (p n)))
    (hsub : ∀ n, discDeckGroup (p n) ≤ H.toSubgroup)
    (hexhaust : ∀ e : H, ∃ n, e.val ∈ discDeckGroup (p n))
    (K : Set (M 0)) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, ∀ y ∈ K,
      coverDistance (p n) (T n x) (T n y) = coverDistance (p N) (T N x) (T N y) := by
  obtain ⟨L, hL, hKL⟩ := exists_compact_cover_lifts (p 0) K hK
  have hevent := eventually_disc_orbit_distances_eq_on_compact H
    (fun n => discDeckGroup (p n)) hmono hsub hexhaust L hL
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨N, ?_⟩
  intro n hn x hx y hy
  obtain ⟨a, ha, hax⟩ := hKL hx
  obtain ⟨b, hb, hby⟩ := hKL hy
  have hdist (k : ℕ) : coverDistance (p k) (T k x) (T k y) =
      discInfDist a (range (fun e : discDeckGroup (p k) => e.val.val b)) := by
    rw [← hax, ← hby, ← hT k a, ← hT k b]
    exact coverDistance_eq_discInfDist_deck_orbit (p k) a b
  rw [hdist n, hdist N, hN n hn a ha b hb, hN N le_rfl a ha b hb]

end MCWDClassification
