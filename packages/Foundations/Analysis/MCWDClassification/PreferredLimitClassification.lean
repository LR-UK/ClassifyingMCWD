module
public import MCWDClassification.PreferredLimitContraction
public import MCWDClassification.PreferredLimitEventualIsometry

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)

/-- The reverse semicontracting implication excludes both the contracting
case and a finite tail of strict factors. -/
theorem infinitesimallySemiContracting_iff_limits
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (hcompat : ∀ k, G k = G (k + 1) ∘ L.map k) :
    F.InfinitesimallySemiContracting ↔
      TendstoLocallyUniformly G id atTop ∧ ∀ k, G k ≠ id := by
  constructor
  · exact L.limits_of_infinitesimallySemiContracting G hG
  · rintro ⟨ht, hne⟩
    apply (F.infinitesimallySemiContracting_iff_at z).mpr
    constructor
    · by_contra hs
      have hF : F.InfinitesimallyContracting :=
        (F.infinitesimallyContracting_iff_at z).mpr
          ((not_summable_iff_tendsto_nat_atTop_of_nonneg
            (fun n => F.distortion_defect_nonneg n z)).mp hs)
      exact zero_limits_not_tendsto_id G
        (L.limits_eq_zero_of_infinitesimallyContracting G hG hF) ht
    · by_contra hi
      have hf : Set.Finite {n | F.distortion n z < 1} := Set.not_infinite.mp hi
      obtain ⟨N, hN⟩ := hf.bddAbove
      have hevent : F.InfinitesimallyEventuallyIsometric := by
        apply (F.infinitesimallyEventuallyIsometric_iff_at z).mpr
        refine ⟨N + 1, fun n hn => ?_⟩
        apply le_antisymm (F.distortion_le_one n z)
        by_contra h
        have hm := hN (show n ∈ {m | F.distortion m z < 1} from lt_of_not_ge h)
        omega
      have he := (L.infinitesimallyEventuallyIsometric_iff_eventually_limit_id G hG hcompat).mp hevent
      obtain ⟨k, hk⟩ := he.exists
      exact hne k hk

end MCWDClassification.PreferredDiscLift
