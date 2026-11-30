module
public import MCWDClassification.ProperSurfaceCompactPreimages
public import MCWDClassification.CompactSurfaceCoverEuler

@[expose] public section
open Set Function
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A proper holomorphic surface map restricts to a covering over any
specified set of regular values. The set need not be open; in particular
this applies to an actual compact core after branch-disc excision. -/
theorem isCoveringMap_restrictPreimage_surface_regular_set
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (K : Set N) (hreg : ∀ x, f x ∈ K →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) :
    IsCoveringMap (K.restrictPreimage f) := by
  apply IsCoveringMapOn.isCoveringMap_restrictPreimage
  apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro y _
    exact finite_fibre_of_proper_open_holomorphic hp ho hf y
  · intro x hx
    obtain ⟨e, he, hef⟩ := surface_local_homeomorph_of_chart_deriv_ne_zero
      f hf x (hreg x hx)
    exact ⟨e, he, hef.symm⟩

/-- Apply the covering Euler calculation to an actual regular compact core.
The bordered charts are required on the remaining compact set, not on
the noncompact surface obtained by deleting branch points. -/
theorem surface_regular_compact_core_covering_euler
    (k : Type) [Field k]
    {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (K : Set N) [ConnectedSpace K] [CompactSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K]
    [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 K]
    (hreg : ∀ x, f x ∈ K →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (d : ℕ) (hdegree : ∀ y : K,
      Nat.card {x : ↥(f ⁻¹' K) // K.restrictPreimage f x = y} = d) :
    DifferentialGeometry.Homology.finiteHomologyType k (TopCat.of K) ∧
      DifferentialGeometry.Homology.finiteHomologyType k (TopCat.of ↥(f ⁻¹' K)) ∧
      DifferentialGeometry.Homology.eulerChar k (TopCat.of ↥(f ⁻¹' K)) =
        (d : ℤ) * DifferentialGeometry.Homology.eulerChar k (TopCat.of K) := by
  have hcov := isCoveringMap_restrictPreimage_surface_regular_set f hf ho hp K hreg
  apply finite_covering_euler_compact_bordered_surface k (K.restrictPreimage f) hcov
  · intro y
    have hfin := finite_fibre_of_proper_open_holomorphic hp ho hf y.val
    apply (hfin.preimage Subtype.val_injective.injOn).subset
    intro x hx
    exact congrArg Subtype.val hx
  · exact hdegree

#print axioms isCoveringMap_restrictPreimage_surface_regular_set
#print axioms surface_regular_compact_core_covering_euler
end MCWDClassification
