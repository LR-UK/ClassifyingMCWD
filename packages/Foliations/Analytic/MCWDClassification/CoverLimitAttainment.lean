module
public import MCWDClassification.LimitOrbitAttainment

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- Enlarging the second covering fibre gives a lower bound for its
covering distance. The larger set will be the limiting group orbit. -/
theorem discInfDist_le_coverDistance_of_fibre_subset
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (a b : unitDisc)
    (S : Set unitDisc) (hS : {v | p.projection v = p.projection b} ⊆ S) :
    discInfDist a S ≤ coverDistance p (p.projection a) (p.projection b) := by
  obtain ⟨v, hv, hd⟩ := exists_minimising_lift p a (p.projection b)
  rw [hd]
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  exact infDist_le_dist_of_mem (hS hv)

/-- Equality with the limiting-set distance means a finite covering fibre
contains a minimiser for that larger set. This is the finite-time attainment
step used for perpendicular leaves in the eventual-isometric case. -/
theorem coverDistance_eq_infDist_iff_fibre_minimiser
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (a b : unitDisc)
    (S : Set unitDisc) (hS : {v | p.projection v = p.projection b} ⊆ S) :
    coverDistance p (p.projection a) (p.projection b) = discInfDist a S ↔
      ∃ v : unitDisc, p.projection v = p.projection b ∧
        ∀ c ∈ S, RiemannDynamics.hyperbolicDistDisk (a : ℂ) (v : ℂ) ≤
          RiemannDynamics.hyperbolicDistDisk (a : ℂ) (c : ℂ) := by
  constructor
  · intro h
    obtain ⟨v, hv, hd⟩ := exists_minimising_lift p a (p.projection b)
    exact ⟨v, hv, (discInfDist_eq_distance_iff_minimises a v S (hS hv)).mp (h.symm.trans hd)⟩
  · rintro ⟨v, hv, hm⟩
    have he := (discInfDist_eq_distance_iff_minimises a v S (hS hv)).mpr hm
    apply le_antisymm ?_ (discInfDist_le_coverDistance_of_fibre_subset p a b S hS)
    rw [he, ← hv]
    exact coverDistance_le p a v

end MCWDClassification
