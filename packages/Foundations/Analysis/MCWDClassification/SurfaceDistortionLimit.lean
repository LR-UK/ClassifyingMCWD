module
public import MCWDClassification.DiscMapDistortionLimit
public import MCWDClassification.CoverPuncturedNeighborhoods

@[expose] public section
open Set Filter Function Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M N : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [T1Space N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

/-- Definition 2.2: the coordinate-density expression for distortion equals
the intrinsic distance-ratio limit. Lift to the disc, use local isometry,
and descend the punctured-neighbourhood limit through the covering. -/
theorem hyperbolicDistortion_distance_limit (p : DiscCover M) (q : DiscCover N)
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : M) :
    Tendsto (fun y => coverDistance q (f x) (f y) / coverDistance p x y)
      (𝓝[≠] x) (𝓝 (hyperbolicDistortion p q f x)) := by
  obtain ⟨a, rfl⟩ := p.surjective x
  obtain ⟨b, hb⟩ := q.surjective (f (p.projection a))
  let : LocallyPathConnectedSpace unitDisc := ChartedSpace.locallyPathConnectedSpace ℂ unitDisc
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  obtain ⟨g, hga, hfac, hg⟩ := exists_holomorphic_lift q.holomorphic q.covering
    (hf.comp p.holomorphic) a b hb
  have hmap (v : unitDisc) : f (p.projection v) = q.projection (g v) :=
    (congrFun hfac v).symm
  have hlim := tendsto_discMap_distance_ratio hg a
  rw [← hyperbolicDistortion_lift_formula p q hf hg hfac.symm a] at hlim
  obtain ⟨rp, hrp, hp⟩ := exists_covering_isometry_radius p a
  obtain ⟨rq, hrq, hq⟩ := exists_covering_isometry_radius q (g a)
  have hpEv : ∀ᶠ v : unitDisc in 𝓝 a,
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (v : ℂ) < rp :=
    (isOpen_lt (disc_distance_continuous a) continuous_const).mem_nhds (by
      simpa only [Set.mem_ofPred_eq, Function.comp_apply, RiemannDynamics.hyperbolicDistDisk_self] using hrp)
  have hqEv : ∀ᶠ v : unitDisc in 𝓝 a,
      RiemannDynamics.hyperbolicDistDisk (g a : ℂ) (g v : ℂ) < rq :=
    (isOpen_lt ((disc_distance_continuous (g a)).comp hg.continuous) continuous_const).mem_nhds (by
      simpa only [Set.mem_ofPred_eq, Function.comp_apply, RiemannDynamics.hyperbolicDistDisk_self] using hrq)
  rw [← discCover_map_nhdsNE p a, tendsto_map'_iff]
  apply hlim.congr'
  filter_upwards [hpEv.filter_mono nhdsWithin_le_nhds, hqEv.filter_mono nhdsWithin_le_nhds]
    with v hpv hqv
  simp only [Function.comp_apply, hmap]
  rw [hp a v (by simpa only [RiemannDynamics.hyperbolicDistDisk_self] using hrp) hpv,
    hq (g a) (g v) (by simpa only [RiemannDynamics.hyperbolicDistDisk_self] using hrq) hqv]

/-- The same limit with the arguments ordered exactly as in the paper. -/
theorem hyperbolicDistortion_distance_limit_paper (p : DiscCover M) (q : DiscCover N)
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : M) :
    Tendsto (fun y => coverDistance q (f y) (f x) / coverDistance p y x)
      (𝓝[≠] x) (𝓝 (hyperbolicDistortion p q f x)) := by
  simpa only [coverDistance_comm p, coverDistance_comm q] using
    hyperbolicDistortion_distance_limit p q hf x

end MCWDClassification

