module
public import MCWDClassification.External.DifferentialGeometry.Topology.Homology.Local.FiniteSetManifold
public import MCWDClassification.External.DifferentialGeometry.Topology.Homology.SphereEuler
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric CategoryTheory
open scoped Manifold
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- Removing a subspace whose relative singular chain complex has finite
homology preserves finite homology type of the ambient space. -/
theorem finiteHomologyType_subspace_of_relative
    (k : Type) [Field k] (X : TopCat) (s : Set X)
    (hX : finiteHomologyType k X)
    (hrel : DifferentialGeometry.HomologicalComplex.finiteHomologyType
      (relativeChainComplex X s (ModuleCat.of k k))) :
    finiteHomologyType k (TopCat.of s) :=
  DifferentialGeometry.HomologicalComplex.finiteHomologyType_first
    (relativeShortComplex X s (ModuleCat.of k k))
    (relativeShortExact X s (ModuleCat.of k k)) hX hrel

/-- Actual finite punctures in the interior of a topological manifold:
finite homology type and the signed Euler subtraction formula. -/
theorem finite_puncture_euler_characteristic
    (k : Type) [Field k] {n : ℕ} {H M : Type}
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    (Z : Set M) (hZ : Z.Finite) (hI : ∀ x ∈ Z, I.IsInteriorPoint x)
    (hM : finiteHomologyType k (TopCat.of M)) :
    finiteHomologyType k (TopCat.of ↥(Zᶜ)) ∧
      eulerChar k (TopCat.of ↥(Zᶜ)) =
        eulerChar k (TopCat.of M) - (Nat.card Z : ℤ) * (-1 : ℤ)^n := by
  have hrel := finiteHomologyType_finitePunctureManifold_interior I Z hZ hI k
  have hfin := finiteHomologyType_subspace_of_relative k (TopCat.of M) Zᶜ hM hrel
  refine ⟨hfin, ?_⟩
  have hlocal := relativeEulerChar_finitePunctureManifold_interior I Z hZ hI k
  have hsub := relativeEulerChar_eq_sub (TopCat.of M) Zᶜ k hfin hM
  omega

/-- The Euler characteristic of an actual finitely punctured Euclidean
sphere, with finiteness of singular homology proved as part of the result. -/
theorem finite_punctured_sphere_euler_characteristic
    (k : Type) [Field k] (n : ℕ)
    (Z : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) (hZ : Z.Finite) :
    finiteHomologyType k (TopCat.of ↥(Zᶜ)) ∧
      eulerChar k (TopCat.of ↥(Zᶜ)) =
        1 + (-1 : ℤ)^n - (Nat.card Z : ℤ) * (-1 : ℤ)^n := by
  have hI : ∀ x ∈ Z, (𝓘(ℝ, EuclideanSpace ℝ (Fin n))).IsInteriorPoint x :=
    fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨hfin, hEuler⟩ := finite_puncture_euler_characteristic k
    (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) Z hZ hI (finiteHomologyType_euclideanSphere k n)
  exact ⟨hfin, by simpa only [eulerChar_euclideanSphere] using hEuler⟩

/-- In dimension two, deleting the specified finite set gives χ = 2 − |Z|.
The subtraction takes place in ℤ. -/
theorem finite_punctured_two_sphere_euler_characteristic
    (k : Type) [Field k]
    (Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (hZ : Z.Finite) :
    finiteHomologyType k (TopCat.of ↥(Zᶜ)) ∧
      eulerChar k (TopCat.of ↥(Zᶜ)) = 2 - (Nat.card Z : ℤ) := by
  obtain ⟨hfin, hEuler⟩ := finite_punctured_sphere_euler_characteristic k 2 Z hZ
  exact ⟨hfin, by norm_num at hEuler ⊢; exact hEuler⟩

end MCWDClassification
