module
public import MCWDClassification.DiscreteCoverRadiusStabilisation
public import MCWDClassification.EventualIdentityCompactStabilisation
public import MCWDClassification.LimitGroupGeometry
public import MCWDClassification.InjectivityCoverIndependence

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0}

/-- On the identity tail, the deck groups increase to the discrete limit;
the shortest displacement is therefore eventually attained in every group.
This follows the author's revised Theorem 6.1 radius argument. -/
theorem radius_stabilisation_of_eventually_maps_id
    (P : PreferredDiscLift F z) (hid : ∀ᶠ n in atTop, P.map n = id)
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (hlim : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut)) :
    ∃ N : ℕ, ∀ n ≥ N, F.orbitInjectivityRadius n z = F.orbitInjectivityRadius N z := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hid
  have hmap : ∀ n, (P.shift k).map n = id := fun n => hk (k + n) (by omega)
  have hgeo : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup ((P.shift k).cover n) : Set DiscAut)) (H : Set DiscAut) :=
    hlim.subsequence (show StrictMono (fun n : ℕ => k + n) from
      fun i j hij => Nat.add_lt_add_left hij k)
  have hm := (P.shift k).deckGroups_monotone_of_maps_id hmap
  have hsub : ∀ n, discDeckGroup ((P.shift k).cover n) ≤ H.toSubgroup := by
    intro n e he
    apply hgeo.mem_of_tendsto (a := e) (u := fun _ => e) _ tendsto_const_nhds
    exact (eventually_ge_atTop n).mono (fun m hnm => hm hnm he)
  obtain ⟨N, hN⟩ := cover_radii_stabilise_of_discrete_geometric_limit
    (P.shift k).cover H hsub hgeo
  have heq (j : ℕ) :
      injectivityRadius ((P.shift k).cover j) (((P.shift k).cover j).projection discZero) =
      F.orbitInjectivityRadius (k + j) z := by
    change injectivityRadius (P.cover (k + j)) ((P.cover (k + j)).projection discZero) = _
    rw [P.cover_zero]
    exact injectivityRadius_independent _ _ _
  refine ⟨k + N, fun n hn => ?_⟩
  have h := hN (n - k) (by omega)
  rw [heq, heq] at h
  simpa only [Nat.add_sub_of_le (show k ≤ n by omega)] using h

/-- Eventual constancy of injectivity radii in the essentially thick,
infinitesimally eventually-isometric case of the adjusted Theorem 6.1.
There is no connectivity conclusion. -/
theorem radius_stabilisation_of_thick_eventuallyIsometric
    (P : PreferredDiscLift F z) (hF : F.InfinitesimallyEventuallyIsometric)
    (hthick : F.EssentiallyThick) :
    ∃ N : ℕ, ∀ n ≥ N, F.orbitInjectivityRadius n z = F.orbitInjectivityRadius N z := by
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    obtain ⟨N, hN⟩ := hF
    have hs : Summable (fun n => 1 - F.distortion n z) := by
      apply summable_of_ne_finset_zero (s := Finset.range N)
      intro n hn
      rw [hN n (by simpa only [Finset.mem_range, not_lt] using hn) z, sub_self]
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) hs
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hf, hψ, hΨ, hr, hd, hrest⟩ :=
    P.exists_limit_group_geometry hnc
  let : DiscreteTopology H := hd.mpr hthick
  exact P.radius_stabilisation_of_eventually_maps_id
    (P.infinitesimallyEventuallyIsometric_iff_eventually_map_id.mp hF) H hg

end MCWDClassification.PreferredDiscLift
