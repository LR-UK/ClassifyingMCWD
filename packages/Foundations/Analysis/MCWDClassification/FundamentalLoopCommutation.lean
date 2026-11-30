module
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section
noncomputable section
open Function CategoryTheory
open scoped ContinuousMap
namespace MCWDClassification

/-- A homotopy equivalence induces an injection on each based fundamental group. -/
theorem fundamentalGroup_map_injective_of_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) : Injective (FundamentalGroup.map e.toFun x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  exact E.functor.map_injective

/-- Commutation of loop classes transports backwards through a homotopy equivalence. -/
theorem fundamentalGroup_commute_of_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y)
    (hc : ∀ y : Y, ∀ a b : FundamentalGroup Y y, Commute a b)
    (x : X) (a b : FundamentalGroup X x) : Commute a b := by
  apply (fundamentalGroup_map_injective_of_homotopyEquiv e x)
  simpa only [map_mul] using (hc (e x)
    (FundamentalGroup.map e.toFun x a) (FundamentalGroup.map e.toFun x b)).eq

/-- Circle loop classes commute, using Mathlib's actual exponential quotient covering. -/
theorem circle_fundamentalGroup_commute (z : Circle)
    (a b : FundamentalGroup Circle z) : Commute a b := by
  obtain ⟨t, ht⟩ := Circle.isAddQuotientCoveringMap_exp.surjective z
  let e := Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (⟨t, ht⟩ : Circle.exp ⁻¹' {z})
  apply e.injective
  simp only [map_mul]
  exact mul_comm _ _

end MCWDClassification
