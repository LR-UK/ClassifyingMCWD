module
public import MCWDClassification.IdentityLiftCompactStabilisation
public import MCWDClassification.ShiftedPreferredLift
public import MCWDClassification.PreferredMapIdentity


@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0}

/-- Shifting beyond the identity threshold preserves a single compact-dependent
index for all pairs, as required by the author's Theorem 6.1 argument. -/
theorem compact_distance_stabilisation_of_eventually_maps_id
    (P : PreferredDiscLift F z) (hid : ∀ᶠ n in atTop, P.map n = id)
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (hlim : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (K : Set (F.U 0)) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, ∀ y ∈ K,
      F.orbitDistance n x y = F.orbitDistance N x y := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hid
  have hmap : ∀ n, (P.shift k).map n = id := fun n => hk (k + n) (by omega)
  have hgeo : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup ((P.shift k).cover n) : Set DiscAut)) (H : Set DiscAut) :=
    hlim.subsequence (show StrictMono (fun n : ℕ => k + n) from fun i j hij => Nat.add_lt_add_left hij k)
  have hcont : ∀ n, Continuous (fun x : F.U 0 => F.orbit x n) := by
    intro n
    induction n with
    | zero => exact continuous_id
    | succ n ih => exact (F.holomorphic n).continuous.comp ih
  obtain ⟨N, hN⟩ := (P.shift k).compact_distance_stabilisation_of_maps_id hmap H hgeo
    ((fun x => F.orbit x k) '' K) (hK.image (hcont k))
  have hdist (n : ℕ) (x y : F.U 0) :
      (F.shift k).orbitDistance n (F.orbit x k) (F.orbit y k) = F.orbitDistance (k + n) x y := by
    unfold HyperbolicSystem.orbitDistance
    rw [HyperbolicSystem.shift_orbit, HyperbolicSystem.shift_orbit]
    exact coverDistance_independent _ _ _ _
  refine ⟨k + N, ?_⟩
  intro n hn x hx y hy
  have h := hN (n - k) (by omega) (F.orbit x k) ⟨x, hx, rfl⟩
    (F.orbit y k) ⟨y, hy, rfl⟩
  rw [hdist, hdist] at h
  simpa only [Nat.add_sub_of_le (show k ≤ n by omega)] using h

/-- The same compact-uniform conclusion with the identity tail derived from
infinitesimal eventual isometry, rather than assumed. -/
theorem compact_distance_stabilisation_of_infinitesimallyEventuallyIsometric
    (P : PreferredDiscLift F z) (hF : F.InfinitesimallyEventuallyIsometric)
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (hlim : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (K : Set (F.U 0)) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, ∀ y ∈ K,
      F.orbitDistance n x y = F.orbitDistance N x y :=
  P.compact_distance_stabilisation_of_eventually_maps_id
    (P.infinitesimallyEventuallyIsometric_iff_eventually_map_id.mp hF) H hlim K hK

end MCWDClassification.PreferredDiscLift
