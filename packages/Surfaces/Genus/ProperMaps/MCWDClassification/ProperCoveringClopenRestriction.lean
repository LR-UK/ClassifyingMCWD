module
public import MCWDClassification.CompactSurfaceCoverDegree
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section
open Set Function Topology CategoryTheory
open scoped Manifold
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- A clopen source restriction of the actual proper finite-fibre covering
is again proper and a covering. This keeps one actual source component
without assuming its restriction is already a covering. -/
theorem proper_covering_clopen_source_restriction
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [T2Space E]
    (p : E → B) (hcov : IsCoveringMap p) (hp : IsProperMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) (S : Set E) (hS : IsClopen S) :
    IsProperMap (fun x : S => p x.val) ∧
      IsCoveringMap (fun x : S => p x.val) := by
  have hpr : IsProperMap (fun x : S => p x.val) :=
    hp.comp hS.isClosed.isClosedEmbedding_subtypeVal.isProperMap
  have hlocal : IsLocalHomeomorph (fun x : S => p x.val) :=
    hcov.isLocalHomeomorph.comp hS.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  refine ⟨hpr, isCoveringMap_iff_isCoveringMapOn_univ.mpr ?_⟩
  apply hpr.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro y _
    change ((Subtype.val : S → E) ⁻¹' (p ⁻¹' {y})).Finite
    exact (hfin y).preimage Subtype.val_injective.injOn
  · intro x _
    exact hlocal x

/-- The actual clopen component restriction has its own common degree
and compact-core Euler formula. No degree equality with other source
components is imposed. -/
theorem proper_covering_clopen_source_euler
    (k : Type) [Field k] {E B : Type}
    [TopologicalSpace E] [TopologicalSpace B] [T2Space E] [T2Space B]
    [ConnectedSpace B] [CompactSpace B]
    [ChartedSpace (EuclideanHalfSpace 2) B]
    [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 B]
    (p : E → B) (hcov : IsCoveringMap p) (hp : IsProperMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) (S : Set E) (hS : IsClopen S) :
    ∃ d : ℕ,
      (∀ y : B, Nat.card {x : S // p x.val = y} = d) ∧
      finiteHomologyType k (TopCat.of B) ∧
      finiteHomologyType k (TopCat.of S) ∧
      eulerChar k (TopCat.of S) = (d : ℤ) * eulerChar k (TopCat.of B) := by
  obtain ⟨_, hc⟩ := proper_covering_clopen_source_restriction p hcov hp hfin S hS
  have hrestricted (y : B) : ((fun x : S => p x.val) ⁻¹' {y}).Finite := by
    change ((Subtype.val : S → E) ⁻¹' (p ⁻¹' {y})).Finite
    exact (hfin y).preimage Subtype.val_injective.injOn
  exact finite_covering_euler_compact_bordered_surface_exists_degree k
    (fun x : S => p x.val) hc hrestricted

#print axioms proper_covering_clopen_source_restriction
#print axioms proper_covering_clopen_source_euler
end MCWDClassification
