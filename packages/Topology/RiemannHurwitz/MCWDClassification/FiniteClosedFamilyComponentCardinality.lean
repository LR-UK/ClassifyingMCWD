module
public import MCWDClassification.RegularJordanPreimageComponents
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- A finite disjoint family of nonempty connected closed sets has exactly
one connected component per family member. The count is extended-natural,
so the statement itself does not discard infinite component cardinality. -/
theorem connectedComponents_card_finite_disjoint_closed_family
    {X : Type*} [TopologicalSpace X] (s : Finset (Set X))
    (hclosed : ∀ C ∈ s, IsClosed C) (hconn : ∀ C ∈ s, IsConnected C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D) :
    ENat.card (ConnectedComponents ↥(⋃ C ∈ s, C)) = (s.card : ℕ∞) := by
  classical
  let S : Set X := ⋃ C ∈ s, C
  let J := ↥(s : Set (Set X))
  choose x hx using fun C : J => (hconn C C.property).nonempty
  let a : J → S := fun C => ⟨x C, mem_iUnion₂.mpr ⟨C, C.property, hx C⟩⟩
  let q : J → ConnectedComponents S := fun C => ConnectedComponents.mk (a C)
  have hcomponent (C : J) : connectedComponentIn S (a C : X) = C.val :=
    connectedComponentIn_finite_disjoint_closed_family s hclosed
      (fun D hDs => (hconn D hDs).isPreconnected) hdis C.property (hx C)
  have hinj : Injective q := by
    intro C D heq
    by_contra hne
    have hmem : (a C : X) ∈ connectedComponentIn S (a D : X) := by
      rw [connectedComponentIn_eq_image (a D).property]
      exact ⟨a C, ConnectedComponents.coe_eq_coe'.mp heq, rfl⟩
    rw [hcomponent D] at hmem
    exact Set.disjoint_left.mp (hdis C C.property D D.property
      (fun he => hne (Subtype.ext he))) (hx C) hmem
  have hsurj : Surjective q := by
    intro c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨C, hCs, hzC⟩ := mem_iUnion₂.mp z.property
    let D : J := ⟨C, hCs⟩
    have hmem : (z : X) ∈ connectedComponentIn S (a D : X) := by
      rw [hcomponent D]
      exact hzC
    rw [connectedComponentIn_eq_image (a D).property] at hmem
    obtain ⟨w, hw, hwz⟩ := hmem
    have heq : w = z := Subtype.ext hwz
    have hz : z ∈ connectedComponent (a D) := heq ▸ hw
    exact ⟨D, (ConnectedComponents.coe_eq_coe'.mpr hz).symm⟩
  calc
    ENat.card (ConnectedComponents S) = ENat.card J :=
      (ENat.card_congr (Equiv.ofBijective q ⟨hinj, hsurj⟩)).symm
    _ = (s.card : ℕ∞) := by simp [J, ENat.card_eq_coe_fintype_card]

end MCWDClassification
