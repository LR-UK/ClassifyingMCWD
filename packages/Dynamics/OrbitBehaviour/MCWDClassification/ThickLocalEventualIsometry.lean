module
public import MCWDClassification.EventualIdentityCompactStabilisation
public import MCWDClassification.LimitGroupGeometry

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0}

/-- The thick infinitesimally eventually-isometric branch of the author's
revised Theorem 6.1 proof, with the required compact-uniform quantifier. -/
theorem locallyEventuallyIsometric_of_thick
    (P : PreferredDiscLift F z) (hF : F.InfinitesimallyEventuallyIsometric)
    (hthick : F.EssentiallyThick) : F.LocallyEventuallyIsometric := by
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
  intro K hK
  obtain ⟨N, hN⟩ := P.compact_distance_stabilisation_of_infinitesimallyEventuallyIsometric
    hF H hg K hK
  refine ⟨N, ?_⟩
  intro x hx y hy hne
  refine ⟨F.orbitDistance N x y, ?_, fun n hn => hN n hn x hx y hy⟩
  apply coverDistance_pos_of_ne (F.discCover N)
  intro he
  exact hne ⟨N, he⟩

end MCWDClassification.PreferredDiscLift
