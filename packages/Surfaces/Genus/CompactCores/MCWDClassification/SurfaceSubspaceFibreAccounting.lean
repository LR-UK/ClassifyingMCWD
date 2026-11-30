module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped BigOperators
noncomputable section
namespace MCWDClassification

/-- Codomain restriction does not change the actual fibre on a chosen
source subspace. The source need not be the full preimage. -/
theorem subspace_codRestrict_nat_card_fibre
    {M N : Type*} (f : M → N) (P : Set M) (X : Set N)
    (hm : MapsTo f P X) (b : N) (hb : b ∈ X) :
    Nat.card {x : P // f x.val = b} =
      Nat.card {x : P // (⟨f x.val, hm x.property⟩ : X) = ⟨b, hb⟩} := by
  let e : {x : P // f x.val = b} ≃
      {x : P // (⟨f x.val, hm x.property⟩ : X) = ⟨b, hb⟩} := {
    toFun := fun x => ⟨x.val, Subtype.ext x.property⟩
    invFun := fun x => ⟨x.val, congrArg Subtype.val x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- Restrict the same source subspace over a smaller target set.
Every fibre over that set remains exactly the original subspace fibre. -/
theorem subspace_restrictPreimage_nat_card_fibre
    {M N : Type*} (f : M → N) (P : Set M) (X K : Set N)
    (hm : MapsTo f P X) (hK : K ⊆ X) (y : K) :
    Nat.card {x : P // (⟨f x.val, hm x.property⟩ : X) = ⟨y.val, hK y.property⟩} =
      Nat.card {x : ↥(P ∩ f ⁻¹' K) //
        (⟨f x.val, x.property.2⟩ : K) = y} := by
  let e : {x : P //
      (⟨f x.val, hm x.property⟩ : X) = ⟨y.val, hK y.property⟩} ≃
      {x : ↥(P ∩ f ⁻¹' K) // (⟨f x.val, x.property.2⟩ : K) = y} := {
    toFun := fun x => by
      have hxy : f x.val.val = y.val := congrArg (fun z : X => z.val) x.property
      have hxK : f x.val.val ∈ K :=
        Eq.mpr (congrArg (fun z : N => z ∈ K) hxy) y.property
      exact ⟨⟨x.val.val, x.val.property, hxK⟩, Subtype.ext hxy⟩
    invFun := fun x => by
      have hxy : f x.val.val = y.val := congrArg (fun z : K => z.val) x.property
      exact ⟨⟨x.val.val, x.val.property.1⟩, Subtype.ext hxy⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- Sum the actual finite fibres over a finite target set, retaining an
arbitrary chosen source subspace such as a connected component closure. -/
theorem finite_subspace_target_fibre_card_le_degree_mul
    {M N : Type*} (f : M → N) (P : Set M) (B : Set N)
    (hB : B.Finite) (hfin : ∀ b ∈ B, (f ⁻¹' {b}).Finite)
    (d : ℕ) (hdegree : ∀ b ∈ B, Nat.card {x : P // f x.val = b} ≤ d) :
    Nat.card {x : P // f x.val ∈ B} ≤ d * Nat.card B := by
  classical
  let : Fintype B := hB.fintype
  have hfinite (b : B) : ({x : P | f x.val = b.val} : Set P).Finite := by
    change ((Subtype.val : P → M) ⁻¹' (f ⁻¹' {b.val})).Finite
    exact (hfin b.val b.property).preimage Subtype.val_injective.injOn
  let : ∀ b : B, Finite {x : P // f x.val = b.val} := fun b => (hfinite b).to_subtype
  let Z := {x : P // f x.val ∈ B}
  let e : Z ≃ Σ b : B, {x : P // f x.val = b.val} := {
    toFun := fun x => ⟨⟨f x.val.val, x.property⟩, x.val, rfl⟩
    invFun := fun x => ⟨x.2.val, by
      rw [x.2.property]
      exact x.1.property⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨b, hb⟩, ⟨⟨x, hxP⟩, hx⟩⟩
      change f x = b at hx
      subst b
      rfl }
  calc
    Nat.card Z = Nat.card (Σ b : B, {x : P // f x.val = b.val}) := Nat.card_congr e
    _ = ∑ b : B, Nat.card {x : P // f x.val = b.val} := Nat.card_sigma
    _ ≤ ∑ _b : B, d := Finset.sum_le_sum (fun b _ => hdegree b.val b.property)
    _ = d * Nat.card B := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

#print axioms subspace_codRestrict_nat_card_fibre
#print axioms subspace_restrictPreimage_nat_card_fibre
#print axioms finite_subspace_target_fibre_card_le_degree_mul
end MCWDClassification
