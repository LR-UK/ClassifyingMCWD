module
public import MCWDClassification.OrbitDistanceLimits
public import MCWDClassification.GeometricCoverFibres
public import MCWDClassification.EventualGeometricLimits
public import MCWDClassification.PreferredLeafDynamics
public import MCWDClassification.PreferredLimitEventualIsometry

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift

/-- Identify the actual surface distance limit with distance to the limiting
deck-group orbit, using the paper's geometric-fibre convergence. -/
theorem distanceLimit_eq_discInfDist_limitOrbit
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : unitDisc → unitDisc)
    (hG : TendstoLocallyUniformly (fun n => liftedDiscIterate P.map 0 n) G atTop)
    (H : ClosedSubgroup DiscAut)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H)
    (a b : unitDisc) :
    F.orbitDistanceLimit ((P.cover 0).projection a) ((P.cover 0).projection b) =
      discInfDist (G a) {v | ∃ γ : H, γ.val.val (G b) = v} := by
  have hg := (eventuallyGeometricallyConverges_subgroups_iff
    (fun n => discDeckGroup (P.cover n)) H).mp hgroups
  have ht (c : unitDisc) :=
    (tendstoLocallyUniformlyOn_univ.mpr hG).tendsto_at (mem_univ c)
  have hf := geometric_cover_fibres_of_deck_groups F ((P.cover 0).projection b) P.cover
    (fun n => liftedDiscIterate P.map 0 n b) (G b)
    (fun n => P.lifted_orbit_projects n b) (ht b) H hg
  have hd := tendsto_orbitDistance_of_geometric_fibres F
    ((P.cover 0).projection a) ((P.cover 0).projection b) P.cover
    (fun n => liftedDiscIterate P.map 0 n a) (G a)
    (fun n => P.lifted_orbit_projects n a) (ht a)
    {v | ∃ γ : H, γ.val.val (G b) = v} ⟨G b, 1, rfl⟩ hf
  exact tendsto_nhds_unique (F.orbitDistance_tendsto_limit _ _) hd

/-- Once the preferred limit maps are identities, every lifted initial
orbit has already reached its limiting point. The time is common to all
initial lifts. -/
theorem eventually_liftedIterate_eq_limit_of_eventuallyIsometric
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop)
    (hcompat : ∀ k, G k = G (k + 1) ∘ P.map k)
    (hF : F.InfinitesimallyEventuallyIsometric) :
    ∀ᶠ n in atTop, ∀ a : unitDisc, liftedDiscIterate P.map 0 n a = G 0 a := by
  have hid := (P.infinitesimallyEventuallyIsometric_iff_eventually_limit_id G hlim hcompat).mp hF
  filter_upwards [hid] with n hn
  intro a
  have hi := limit_map_lifted_iterate_identity P.map G
    (fun k b => congrFun (hcompat k) b) 0 n a
  simpa only [Nat.zero_add, hn, id_eq] using hi

end MCWDClassification.PreferredDiscLift

