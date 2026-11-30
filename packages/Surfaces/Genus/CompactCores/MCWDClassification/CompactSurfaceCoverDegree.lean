module
public import MCWDClassification.CompactSurfaceCoverEuler
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- Path lifting identifies the actual fibres of a covering over a
path-connected base, so their natural cardinalities agree. Reuses
Mathlib's monodromy bijection and does not assume the covering normal. -/
theorem covering_nat_card_fibres_eq
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] (p : X → Y) (hp : IsCoveringMap p) (y z : Y) :
    Nat.card ↥(p ⁻¹' {y}) = Nat.card ↥(p ⁻¹' {z}) := by
  let γ : Path.Homotopic.Quotient y z := ⟦PathConnectedSpace.somePath y z⟧
  exact Nat.card_congr (Equiv.ofBijective (hp.monodromy γ) (hp.monodromy_bijective γ))

/-- The common degree and Euler formula are conclusions for an actual
finite-fibre covering over a compact connected bordered surface.
The actual half-space atlas gives local path connectedness, and
Mathlib's monodromy theorem supplies the degree comparison. -/
theorem finite_covering_euler_compact_bordered_surface_exists_degree
    (k : Type) [Field k] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [ConnectedSpace Y] [CompactSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y]
    [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 Y]
    (p : X → Y) (hp : IsCoveringMap p)
    (hfin : ∀ y : Y, (p ⁻¹' {y}).Finite) :
    ∃ d : ℕ, (∀ y : Y, Nat.card {x : X // p x = y} = d) ∧
      finiteHomologyType k (TopCat.of Y) ∧
      finiteHomologyType k (TopCat.of X) ∧
      eulerChar k (TopCat.of X) = (d : ℤ) * eulerChar k (TopCat.of Y) := by
  let : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  let y0 : Y := Classical.choice inferInstance
  let d := Nat.card ↥(p ⁻¹' {y0})
  have hdegree (y : Y) : Nat.card {x : X // p x = y} = d :=
    covering_nat_card_fibres_eq p hp y y0
  exact ⟨d, hdegree, finite_covering_euler_compact_bordered_surface k p hp hfin d hdegree⟩

#print axioms covering_nat_card_fibres_eq
#print axioms finite_covering_euler_compact_bordered_surface_exists_degree
end MCWDClassification
