module
public import MCWDClassification.PreferredLimitNonconstant
public import MCWDClassification.ContractingGlobalConvergence

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)

/-- Disc-level converse of the contracting limit argument: convergence at every
point forces infinitesimal contraction, by nonconstancy of noncontracting limits. -/
theorem infinitesimallyContracting_of_lifted_orbits_tendsto_zero
    (hzero : ∀ x : unitDisc,
      Tendsto (fun n => liftedDiscIterate L.map 0 n x) atTop (𝓝 discZero)) :
    F.InfinitesimallyContracting := by
  by_contra hF
  have hs : Summable (fun i => 1 - F.distortion i z) := by
    by_contra hn
    exact hF ((F.infinitesimallyContracting_iff_at z).mpr
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun n => F.distortion_defect_nonneg n z)).mp hn))
  obtain ⟨G, hG, ht⟩ := L.exists_disc_limit_sequence_of_summable hs
  have hnc := L.limit_maps_nonconstant G (fun k => (hG k).1)
    (fun k => (hG k).2.1) (fun k => (hG k).2.2.2) ht 0
  apply hnc
  refine ⟨discZero, fun x => ?_⟩
  exact tendsto_nhds_unique
    ((tendstoLocallyUniformlyOn_univ.mpr (hG 0).2.2.1).tendsto_at (mem_univ x))
    (hzero x)

/-- Pointwise lifted-orbit criterion following the same limit maps as Lemma 4.1. -/
theorem infinitesimallyContracting_iff_lifted_orbits_tendsto_zero :
    F.InfinitesimallyContracting ↔ ∀ x : unitDisc,
      Tendsto (fun n => liftedDiscIterate L.map 0 n x) atTop (𝓝 discZero) := by
  constructor
  · intro hF x
    apply tendsto_subtype_rng.mpr
    simpa only [planeExtension_coe, Pi.zero_apply, discZero] using
      (L.iterates_tendsto_zero_of_contracting hF).tendsto_at x.property
  · exact L.infinitesimallyContracting_of_lifted_orbits_tendsto_zero

end MCWDClassification.PreferredDiscLift
