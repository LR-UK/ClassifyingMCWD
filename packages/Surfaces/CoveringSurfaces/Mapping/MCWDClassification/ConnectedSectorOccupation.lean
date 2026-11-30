module
public import Mathlib.Topology.Connected.Basic
@[expose] public section
noncomputable section
open Set
namespace MCWDClassification

/-- Avoiding an actual frontier forces a preconnected set onto one side. -/
theorem preconnected_frontier_avoidance_dichotomy
    {X : Type*} [TopologicalSpace X] {Q U : Set X}
    (hQ : IsPreconnected Q) (havoid : Disjoint Q (frontier U)) :
    Q ⊆ interior U ∨ Q ⊆ interior Uᶜ := by
  have hsub : Q ⊆ interior U ∪ interior Uᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx hxf => disjoint_left.mp havoid hx hxf
  have hd : Disjoint (interior U) (interior Uᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  by_cases hm : (Q ∩ interior U).Nonempty
  · exact Or.inl (hQ.subset_left_of_subset_union isOpen_interior isOpen_interior hd hsub hm)
  · right
    intro x hx
    rcases hsub hx with hi | hi
    · exact False.elim (hm ⟨x,hx,hi⟩)
    · exact hi

/-- A derived finite connected sector cover acquires occupied labels from
actual frontier avoidance. No occupied-side or union conclusion is assumed. -/
theorem finite_connected_sector_occupied_labels
    {X ι : Type*} [TopologicalSpace X] (P : Set ι) (Q : ι → Set X) (D U : Set X)
    (hP : P.Finite) (hc : ∀ i ∈ P,IsConnected (Q i))
    (hcover : (⋃ i ∈ P,Q i) = D)
    (havoid : Disjoint D (frontier U)) :
    ∃ J : Set ι,J.Finite ∧ J ⊆ P ∧
      (∀ i ∈ P,i ∈ J ↔ Q i ⊆ U) ∧
      (∀ i ∈ P,i ∉ J → Q i ⊆ (closure U)ᶜ) ∧
      (⋃ i ∈ J,Q i) = U ∩ D := by
  let J : Set ι := {i | i ∈ P ∧ Q i ⊆ U}
  have hJP : J ⊆ P := fun _ hi => hi.1
  have hQD (i : ι) (hi : i ∈ P) : Q i ⊆ D := by
    intro x hx
    rw [← hcover]
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hx⟩⟩
  refine ⟨J,hP.subset hJP,hJP,?_,?_,?_⟩
  · intro i hi
    exact ⟨fun hj => hj.2,fun h => ⟨hi,h⟩⟩
  · intro i hi hnot
    rcases preconnected_frontier_avoidance_dichotomy (hc i hi).isPreconnected
      (havoid.mono_left (hQD i hi)) with h | h
    · exact False.elim (hnot ⟨hi,h.trans interior_subset⟩)
    · simpa only [interior_compl] using h
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
      obtain ⟨hi,hxi⟩ := mem_iUnion.mp hxi
      exact ⟨hi.2 hxi,hQD i hi.1 hxi⟩
    · intro x hx
      have hxd := hx.2
      rw [← hcover] at hxd
      obtain ⟨i,hxi⟩ := mem_iUnion.mp hxd
      obtain ⟨hi,hxi⟩ := mem_iUnion.mp hxi
      have hQU : Q i ⊆ U := by
        rcases preconnected_frontier_avoidance_dichotomy (hc i hi).isPreconnected
          (havoid.mono_left (hQD i hi)) with h | h
        · exact h.trans interior_subset
        · exact False.elim ((interior_subset (h hxi)) hx.1)
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨hi,hQU⟩,hxi⟩⟩
end MCWDClassification
