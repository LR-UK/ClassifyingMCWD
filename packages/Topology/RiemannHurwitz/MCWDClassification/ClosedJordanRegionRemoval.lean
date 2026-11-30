module
public import MCWDClassification.JordanNeighborhoods
public import MCWDClassification.ConnectedRegionRemoval

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- Removing a closed Jordan interior contained in an open preconnected
region preserves preconnectedness. Small enlarged neighbourhoods avoid any
two prescribed points, reducing to the retained-frontier removal lemma. -/
theorem isPreconnected_sdiff_closed_jordan_interior
    {S C : Set Plane} (hS : IsOpen S) (hcS : IsPreconnected S)
    (hC : TauCeti.IsJordanCurve C) (hCS : C ∪ inside C ⊆ S) :
    IsPreconnected (S \ (C ∪ inside C)) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let W : Set Plane := S \ ({x} ∪ {y})
  have hW : IsOpen W := hS.sdiff (isClosed_singleton.union isClosed_singleton)
  have hCW : C ∪ inside C ⊆ W := by
    intro z hz
    refine ⟨hCS hz, ?_⟩
    rintro (h | h)
    · exact hx.2 (mem_singleton_iff.mp h ▸ hz)
    · exact hy.2 (mem_singleton_iff.mp h ▸ hz)
  obtain ⟨V, hV, _, hCV, hclW, hfront⟩ := exists_jordan_interior_neighborhood hC hW hCW
  have hVS : frontier V ⊆ S := fun z hz => (hclW (frontier_subset_closure hz)).1
  refine ⟨S \ V, ?_, ?_, ?_, isPreconnected_sdiff_open_of_frontier hcS hV hfront hVS⟩
  · intro z hz
    exact ⟨hz.1, fun hzc => hz.2 (hCV hzc)⟩
  · refine ⟨hx.1, ?_⟩
    intro hxV
    exact (hclW (subset_closure hxV)).2 (Or.inl (mem_singleton x))
  · refine ⟨hy.1, ?_⟩
    intro hyV
    exact (hclW (subset_closure hyV)).2 (Or.inr (mem_singleton y))

/-- An open preconnected region remains preconnected after removal of a
finite pairwise disjoint family of closed Jordan interiors contained in it. -/
theorem isPreconnected_sdiff_finite_closed_jordan_interiors
    {I : Type*} (C : I → Set Plane) (s : Finset I) :
    ∀ S : Set Plane, IsOpen S → IsPreconnected S →
      (∀ i ∈ s, TauCeti.IsJordanCurve (C i)) →
      (∀ i ∈ s, C i ∪ inside (C i) ⊆ S) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Disjoint (C i ∪ inside (C i)) (C j ∪ inside (C j))) →
      IsPreconnected (S \ ⋃ i ∈ s, C i ∪ inside (C i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro S _ hcS _ _ _; simpa using hcS
  | @insert i s hi ih =>
    intro S hS hcS hC hCS hdis
    have hm : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have hii : i ∈ insert i s := Finset.mem_insert_self i s
    let T := S \ (C i ∪ inside (C i))
    have hT : IsOpen T := hS.sdiff (isClosed_union_inside (jordan_curve_isSeparating (hC i hii)))
    have hcT : IsPreconnected T := isPreconnected_sdiff_closed_jordan_interior hS hcS
      (hC i hii) (hCS i hii)
    have hCT : ∀ j ∈ s, C j ∪ inside (C j) ⊆ T := by
      intro j hj x hx
      refine ⟨hCS j (hm j hj) hx, ?_⟩
      exact disjoint_left.mp (hdis j (hm j hj) i hii (fun heq => hi (heq ▸ hj))) hx
    have hp := ih T hT hcT (fun j hj => hC j (hm j hj)) hCT
      (fun j hj k hk hne => hdis j (hm j hj) k (hm k hk) hne)
    convert hp using 1
    ext x
    simp only [T, Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_sdiff, mem_union]
    tauto

end MCWDClassification
