module
public import MCWDClassification.ClosedHalfSpaceCharts
public import MCWDClassification.HomologicalPunctureEuler
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology CategoryTheory
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- A point in the plane interior of an arbitrary subspace has an actual
Euclidean partial chart. No global manifold atlas is required. -/
theorem exists_plane_subspace_interior_chart {X : Set ℂ} {p : X}
    (hp : (p : ℂ) ∈ interior X) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), p ∈ e.source := by
  let W : Set X := (Subtype.val : X → ℂ) ⁻¹' interior X
  have hW : IsOpen W := isOpen_interior.preimage continuous_subtype_val
  have hrange : interior X ⊆ Set.range (Subtype.val : X → ℂ) := by
    intro z hz
    exact ⟨⟨z, interior_subset hz⟩, rfl⟩
  let h : W ≃ₜ interior X := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hrange
  obtain ⟨e, he, _⟩ := exists_partial_chart_of_open_region_homeomorph hW isOpen_interior h hp
  let c := Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph
  exact ⟨e.trans c, by simpa [c] using he⟩

/-- Local homology at an actual interior point of a planar subspace has
finite type, using only its proved local Euclidean chart. -/
theorem finiteHomologyType_local_plane_interior
    (k : Type) [Field k] {X : Set ℂ} (p : X) (hp : (p : ℂ) ∈ interior X) :
    DifferentialGeometry.HomologicalComplex.finiteHomologyType
      (relativeChainComplex (TopCat.of X) ({p}ᶜ : Set X) (ModuleCat.of k k)) := by
  obtain ⟨e, he⟩ := exists_plane_subspace_interior_chart hp
  exact (finiteHomologyType_chart_iff (X := TopCat.of X)
    (Y := TopCat.of (EuclideanSpace ℝ (Fin 2))) e p he k).mpr
      (finiteHomologyType_localEuclidean_at k 2 (e p))

/-- The relative Euler contribution of a planar interior point is +1. -/
theorem relativeEulerChar_local_plane_interior
    (k : Type) [Field k] {X : Set ℂ} (p : X) (hp : (p : ℂ) ∈ interior X) :
    relativeEulerChar (TopCat.of X) ({p}ᶜ : Set X) k = 1 := by
  obtain ⟨e, he⟩ := exists_plane_subspace_interior_chart hp
  exact (relativeEulerChar_chart (X := TopCat.of X)
    (Y := TopCat.of (EuclideanSpace ℝ (Fin 2))) e p he k).trans
      (by simpa using relativeEulerChar_localEuclidean_at k 2 (e p))

end MCWDClassification
