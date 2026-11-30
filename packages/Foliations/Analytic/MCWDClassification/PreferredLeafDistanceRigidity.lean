module
public import MCWDClassification.DiscLeafDistanceRigidity
public import MCWDClassification.PreferredLimitStrictDistortion

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- Equality in the leaf-distance comparison at a preferred limit map
forces the system to be infinitesimally eventually isometric. Normalisation
is inherited from the actual preferred iterates, not assumed separately. -/
theorem PreferredDiscLift.eventual_isometry_of_limit_set_distance_eq
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (k : ℕ) (G : unitDisc → unitDisc)
    (hlim : TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) G atTop)
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G) (hG0 : G discZero = discZero)
    (S T : Set unitDisc) (hS : IsClosed S) (hne : S.Nonempty)
    (hzero : discZero ∉ S) (hm : MapsTo G S T)
    (heq : sInf ((fun c : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 c) '' T) =
      sInf ((fun c : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 c) '' S)) :
    F.InfinitesimallyEventuallyIsometric := by
  have hp := (locallyUniform_disc_iff_planeExtension _ _).mp hlim
  obtain ⟨him, hre⟩ := P.lifted_iterate_limit_derivative_nonnegative k id
    (planeExtension (fun u => (G u : ℂ))) hp
  have hid : G = id := normalized_discMap_eq_id_of_set_distance_eq
    hG hG0 him hre S T hS hne hzero hm heq
  apply P.infinitesimallyEventuallyIsometric_iff_eventually_map_id.mpr
  apply eventually_atTop.mpr
  refine ⟨k, fun m hm => ?_⟩
  by_contra hne
  have hne' : P.map (k + (m - k)) ≠ id := by
    simpa only [Nat.add_sub_of_le hm] using hne
  exact (P.limit_ne_id_of_later_map_ne_id k (m - k) G hlim hne') hid

end MCWDClassification
