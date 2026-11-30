module
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A homeomorphism preserves the extended number of connected components,
using Mathlib's coinduced connected-component homeomorphism. -/
theorem connectedComponents_card_eq_of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ENat.card (ConnectedComponents X) = ENat.card (ConnectedComponents Y) := by
  have hfib : ∀ y : Y, IsConnected (e ⁻¹' {y}) := fun y =>
    e.isConnected_preimage.mpr isConnected_singleton
  exact ENat.card_congr
    (e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph hfib).toEquiv

/-- A clopen split adds the two connected-component counts, including
infinite counts. Mathlib supplies the actual component equivalence. -/
theorem connectedComponents_card_add_clopen
    {X : Type*} [TopologicalSpace X] (s : Set X) (hs : IsClopen s) :
    ENat.card (ConnectedComponents X) = ENat.card (ConnectedComponents s) +
      ENat.card (ConnectedComponents ↥(sᶜ)) := by
  classical
  let U : Bool → Set X := fun b => bif b then sᶜ else s
  have hcl : ∀ b, IsClopen (U b) := by
    intro b
    cases b
    · exact hs
    · exact hs.compl
  have hdisj : Pairwise (fun b c => Disjoint (U b) (U c)) := by
    intro b c hbc
    cases b <;> cases c
    · exact False.elim (hbc rfl)
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact False.elim (hbc rfl)
  have hcover : ⋃ b, U b = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x ∈ s
    · exact mem_iUnion.mpr ⟨false, hx⟩
    · exact mem_iUnion.mpr ⟨true, hx⟩
  let e : (Σ b : Bool, ConnectedComponents (U b)) ≃
      ConnectedComponents s ⊕ ConnectedComponents ↥(sᶜ) :=
    { toFun := fun p => match p with
        | ⟨false, c⟩ => Sum.inl c
        | ⟨true, c⟩ => Sum.inr c
      invFun := fun p => match p with
        | Sum.inl c => ⟨false, c⟩
        | Sum.inr c => ⟨true, c⟩
      left_inv := by rintro ⟨b, c⟩; cases b <;> rfl
      right_inv := by intro p; cases p <;> rfl }
  exact (ENat.card_congr ((ConnectedComponents.equivOfIsClopen hcl hdisj hcover).trans e)).trans
    (ENat.card_sum _ _)

/-- Adjoining a point outside a closed set makes a new singleton
component. Closedness separates that point from all old components. -/
theorem connectedComponents_card_union_singleton
    {X : Type*} [TopologicalSpace X] [T1Space X] (A : Set X) (hA : IsClosed A)
    (a : X) (ha : a ∉ A) :
    ENat.card (ConnectedComponents ↥(A ∪ {a})) = ENat.card (ConnectedComponents A) + 1 := by
  classical
  let C : Set X := A ∪ {a}
  let s : Set C := (Subtype.val : C → X) ⁻¹' A
  let p : C := ⟨a, Or.inr rfl⟩
  have hcomp : sᶜ = {p} := by
    ext x
    change (x.val ∉ A) ↔ x = p
    constructor
    · intro hx
      exact Subtype.ext (x.property.resolve_left hx)
    · rintro rfl
      exact ha
  have hs : IsClopen s := by
    refine ⟨hA.preimage continuous_subtype_val, ?_⟩
    apply isClosed_compl_iff.mp
    rw [hcomp]
    exact isClosed_singleton
  let e : s ≃ₜ A :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, Or.inl x.property⟩, x.property⟩
      left_inv := by intro x; exact Subtype.ext (Subtype.ext rfl)
      right_inv := by intro x; exact Subtype.ext rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk
        (fun x : A => Or.inl x.property)).subtype_mk _ }
  have hone : ENat.card (ConnectedComponents ↥(sᶜ)) = 1 := by
    have hc : IsConnected (sᶜ : Set C) := by
      rw [hcomp]
      exact isConnected_singleton
    let : ConnectedSpace ↥(sᶜ) := isConnected_iff_connectedSpace.mp hc
    exact le_antisymm ENat.card_le_one ((ENat.one_le_card_iff_nonempty _).mpr inferInstance)
  calc
    ENat.card (ConnectedComponents C) = ENat.card (ConnectedComponents s) +
        ENat.card (ConnectedComponents ↥(sᶜ)) := connectedComponents_card_add_clopen s hs
    _ = ENat.card (ConnectedComponents A) + 1 := by
      rw [connectedComponents_card_eq_of_homeomorph e, hone]

end MCWDClassification
