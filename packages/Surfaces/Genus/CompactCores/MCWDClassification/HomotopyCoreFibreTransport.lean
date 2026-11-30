module
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
open Set Function
open scoped Topology ContinuousMap
noncomputable section
namespace MCWDClassification

/-- Homotopy-equivalent spaces have the same path-connectedness. This
transfers the constructed compact core's path-connectedness to the
noncompact punctured target without asserting its compactness. -/
theorem pathConnectedSpace_of_core_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (e : X ≃ₕ Y) : PathConnectedSpace Y := by
  obtain ⟨H⟩ := e.right_inv
  refine ⟨Nonempty.map e inferInstance, ?_⟩
  intro y z
  exact ⟨(H.evalAt y).symm.trans
    (((PathConnectedSpace.somePath (e.symm y) (e.symm z)).map e.continuous).trans
      (H.evalAt z))⟩

/-- Restricting both source and target to the full preimage of a set
does not change any fibre over that set. The bijection is explicit. -/
theorem restrictPreimage_nat_card_fibre
    {X Y : Type*} (f : X → Y) (S : Set Y) (y : S) :
    Nat.card ↥(f ⁻¹' {y.val}) =
      Nat.card {x : ↥(f ⁻¹' S) // S.restrictPreimage f x = y} := by
  let e : ↥(f ⁻¹' {y.val}) ≃
      {x : ↥(f ⁻¹' S) // S.restrictPreimage f x = y} := {
    toFun := fun x => ⟨⟨x.val, by
      change f x.val ∈ S
      rw [x.property]
      exact y.property⟩, Subtype.ext x.property⟩
    invFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Nat.card_congr e

#print axioms pathConnectedSpace_of_core_homotopyEquiv
#print axioms restrictPreimage_nat_card_fibre
end MCWDClassification
