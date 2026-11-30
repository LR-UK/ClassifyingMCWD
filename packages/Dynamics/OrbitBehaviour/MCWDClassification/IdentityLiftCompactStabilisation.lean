module
public import MCWDClassification.DiscreteGeometricExhaustion
public import MCWDClassification.PreferredLiftData
public import MCWDClassification.GeometryCompatibility

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0}

/-- On an identity lift, the covering projections intertwine every orbit. -/
theorem cover_orbit_of_maps_id (P : PreferredDiscLift F z)
    (hid : ∀ n, P.map n = id) (n : ℕ) (a : unitDisc) :
    (P.cover n).projection a = F.orbit ((P.cover 0).projection a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := congrFun (P.intertwines n) a
    simp only [Function.comp_apply, hid n, id_eq] at h
    rw [← h, ih]
    rfl

/-- Identity lifts make the actual deck groups an increasing sequence. -/
theorem deckGroups_monotone_of_maps_id (P : PreferredDiscLift F z)
    (hid : ∀ n, P.map n = id) : Monotone (fun n => discDeckGroup (P.cover n)) := by
  apply monotone_nat_of_le_succ
  intro n e he
  change ∀ a, (P.cover (n + 1)).projection (e.val a) = (P.cover (n + 1)).projection a
  intro a
  have h (b : unitDisc) := congrFun (P.intertwines n) b
  simp only [Function.comp_apply, hid n, id_eq] at h
  rw [← h (e.val a), ← h a, he a]

/-- Compact-uniform eventual distance constancy for an actual preferred
identity lift with discrete geometric limit. Group inclusion and exhaustion
are derived, rather than assumed separately. -/
theorem compact_distance_stabilisation_of_maps_id
    (P : PreferredDiscLift F z) (hid : ∀ n, P.map n = id)
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (hlim : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (K : Set (F.U 0)) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, ∀ y ∈ K,
      F.orbitDistance n x y = F.orbitDistance N x y := by
  have hm := P.deckGroups_monotone_of_maps_id hid
  have hsub : ∀ n, discDeckGroup (P.cover n) ≤ H.toSubgroup := by
    intro n e he
    apply hlim.mem_of_tendsto (a := e) (u := fun _ => e) _ tendsto_const_nhds
    exact (eventually_ge_atTop n).mono (fun k hk => hm hk he)
  obtain ⟨N, hN⟩ := cover_distances_stabilise_of_discrete_geometric_limit
    P.cover (fun n x => F.orbit x n) (P.cover_orbit_of_maps_id hid) H hm hsub hlim K hK
  refine ⟨N, ?_⟩
  intro n hn x hx y hy
  unfold HyperbolicSystem.orbitDistance
  rw [coverDistance_independent (F.discCover n) (P.cover n),
    coverDistance_independent (F.discCover N) (P.cover N)]
  exact hN n hn x hx y hy

end MCWDClassification.PreferredDiscLift
