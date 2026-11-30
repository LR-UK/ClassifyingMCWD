module
public import MCWDClassification.PreferredLimitSemicontraction
public import MCWDClassification.PreferredLiftClassification

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)

/-- In the contracting case all members of any full limit sequence are zero. -/
theorem limits_eq_zero_of_infinitesimallyContracting
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (hF : F.InfinitesimallyContracting) : ∀ k x, G k x = discZero := by
  intro k x
  have hzero := (L.iterates_tendsto_zero_at_every_time_of_contracting hF k).tendsto_at x.property
  have ht := (locallyUniform_disc_iff_planeExtension _ _).mp (hG k)
  have hx := ht.tendsto_at x.property
  simp only [planeExtension_coe, Pi.zero_apply] at hx hzero
  apply Subtype.ext
  exact tendsto_nhds_unique hx hzero

/-- A sequence constantly zero cannot tend locally uniformly to identity. -/
theorem zero_limits_not_tendsto_id (G : ℕ → unitDisc → unitDisc)
    (hz : ∀ k x, G k x = discZero) : ¬ TendstoLocallyUniformly G id atTop := by
  intro ht
  let x : unitDisc := ⟨(1 : ℂ) / 2, by
    change (1 : ℂ) / 2 ∈ ball (0 : ℂ) 1
    norm_num [mem_ball_zero_iff, norm_div]⟩
  have hx := (tendstoLocallyUniformlyOn_univ.mpr ht).tendsto_at (mem_univ x)
  simp only [hz, id_eq] at hx
  have he : discZero = x := tendsto_nhds_unique tendsto_const_nhds hx
  have hv := congrArg (fun u : unitDisc => (u : ℂ)) he
  norm_num [x, discZero] at hv

/-- The zero-limit equivalence in Lemma 4.1. Summable defects instead force
the later limit maps to tend to identity. -/
theorem infinitesimallyContracting_iff_limits_zero
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop) :
    F.InfinitesimallyContracting ↔ ∀ k x, G k x = discZero := by
  constructor
  · exact L.limits_eq_zero_of_infinitesimallyContracting G hG
  · intro hz
    by_cases hs : Summable (fun i => 1 - F.distortion i z)
    · obtain ⟨H, hH, ht⟩ := L.exists_disc_limit_sequence_of_summable hs
      have he := L.disc_limit_sequence_unique G H hG (fun k => (hH k).2.2.1)
      exact False.elim (zero_limits_not_tendsto_id G hz (he.symm ▸ ht))
    · exact (F.infinitesimallyContracting_iff_at z).mpr
        ((not_summable_iff_tendsto_nat_atTop_of_nonneg
          (fun n => F.distortion_defect_nonneg n z)).mp hs)

end MCWDClassification.PreferredDiscLift
