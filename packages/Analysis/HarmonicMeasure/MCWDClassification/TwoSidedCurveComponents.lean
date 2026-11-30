module
public import MCWDClassification.TwoSidedCurveFrontier

@[expose] public section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- A complementary component approaching a local two-sided plaque contains
one of its two connected open sides. -/
theorem TwoSidedCurvePlaque.component_contains_one_side
    {X : Type*} [TopologicalSpace X] {C : Set X} {a p : X}
    (P : TwoSidedCurvePlaque C a)
    (ha : a ∈ frontier (connectedComponentIn Cᶜ p)) :
    P.lower ⊆ connectedComponentIn Cᶜ p ∨ P.upper ⊆ connectedComponentIn Cᶜ p := by
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp (frontier_subset_closure ha)
    P.neighborhood P.neighborhood_open P.mem_neighborhood
  have hside (S : Set X) (hS : IsPreconnected S) (hs : S ⊆ P.lower ∪ P.upper)
      (hyS : y ∈ S) : S ⊆ connectedComponentIn Cᶜ p := by
    have hSC : S ⊆ Cᶜ := by
      intro x hx
      have h := hs hx
      rw [P.union_eq] at h
      exact h.2
    rw [connectedComponentIn_eq hyU]
    exact hS.subset_connectedComponentIn hyS hSC
  have hyC : y ∉ C := connectedComponentIn_subset Cᶜ p hyU
  have hy : y ∈ P.lower ∪ P.upper := P.union_eq.symm ▸ ⟨hyV, hyC⟩
  rcases hy with hy | hy
  · exact Or.inl (hside P.lower P.lower_connected subset_union_left hy)
  · exact Or.inr (hside P.upper P.upper_connected subset_union_right hy)

/-- Local two-sidedness and connectedness of a closed curve imply that its
complement has at most two connected components, on the actual locally
connected connected ambient surface. -/
theorem at_most_two_components_of_two_sided_plaques
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    {C : Set X} (hC : IsClosed C) (hcC : IsConnected C)
    (hplaque : ∀ a ∈ C, Nonempty (TwoSidedCurvePlaque C a))
    (p q r : X) (hp : p ∉ C) (hq : q ∉ C) (hr : r ∉ C) :
    connectedComponentIn Cᶜ p = connectedComponentIn Cᶜ q ∨
    connectedComponentIn Cᶜ p = connectedComponentIn Cᶜ r ∨
    connectedComponentIn Cᶜ q = connectedComponentIn Cᶜ r := by
  obtain ⟨a, ha⟩ := hcC.nonempty
  obtain ⟨P⟩ := hplaque a ha
  have hfront (x : X) (hx : x ∉ C) : a ∈ frontier (connectedComponentIn Cᶜ x) := by
    rw [frontier_component_eq_of_two_sided_plaques hC hcC hplaque hx]
    exact ha
  have hs (x : X) (hx : x ∉ C) := P.component_contains_one_side (hfront x hx)
  have hnonL : P.lower.Nonempty := by
    have hcl := (P.approaches ⟨ha, P.mem_neighborhood⟩).1
    obtain ⟨y, _, hy⟩ := mem_closure_iff.mp hcl univ isOpen_univ (mem_univ a)
    exact ⟨y, hy⟩
  have hnonR : P.upper.Nonempty := by
    have hcl := (P.approaches ⟨ha, P.mem_neighborhood⟩).2
    obtain ⟨y, _, hy⟩ := mem_closure_iff.mp hcl univ isOpen_univ (mem_univ a)
    exact ⟨y, hy⟩
  have heq {S : Set X} (hn : S.Nonempty) {x y : X}
      (hx : S ⊆ connectedComponentIn Cᶜ x) (hy : S ⊆ connectedComponentIn Cᶜ y) :
      connectedComponentIn Cᶜ x = connectedComponentIn Cᶜ y := by
    obtain ⟨v, hv⟩ := hn
    exact (connectedComponentIn_eq (hx hv)).trans (connectedComponentIn_eq (hy hv)).symm
  rcases hs p hp with hpl | hpu
  · rcases hs q hq with hql | hqu
    · exact Or.inl (heq hnonL hpl hql)
    · rcases hs r hr with hrl | hru
      · exact Or.inr (Or.inl (heq hnonL hpl hrl))
      · exact Or.inr (Or.inr (heq hnonR hqu hru))
  · rcases hs q hq with hql | hqu
    · rcases hs r hr with hrl | hru
      · exact Or.inr (Or.inr (heq hnonL hql hrl))
      · exact Or.inr (Or.inl (heq hnonR hpu hru))
    · exact Or.inl (heq hnonR hpu hqu)

/-- The source-backed genus-zero convention supplies the missing distinction
between the two components. No finite-family separator is assumed here. -/
theorem exists_two_components_of_genusZero_and_plaques
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    [T2Space X] (hgenus : SurfaceGenusZero X) {C : Set X} (hJ : TauCeti.IsJordanCurve C)
    (hplaque : ∀ a ∈ C, Nonempty (TwoSidedCurvePlaque C a)) :
    ∃ p ∈ Cᶜ, ∃ q ∈ Cᶜ,
      connectedComponentIn Cᶜ p ≠ connectedComponentIn Cᶜ q ∧
      Cᶜ = connectedComponentIn Cᶜ p ∪ connectedComponentIn Cᶜ q := by
  have hnc : ¬ IsPreconnected Cᶜ := hgenus C hJ
  have hnon : Cᶜ.Nonempty := by
    by_contra hn
    exact hnc (not_nonempty_iff_eq_empty.mp hn ▸ isPreconnected_empty)
  obtain ⟨p, hp⟩ := hnon
  have hq : ∃ q ∈ Cᶜ, q ∉ connectedComponentIn Cᶜ p := by
    by_contra hn
    push Not at hn
    have heq : Cᶜ = connectedComponentIn Cᶜ p :=
      Subset.antisymm (fun q hq => hn q hq) (connectedComponentIn_subset _ _)
    exact hnc (heq.symm ▸ isPreconnected_connectedComponentIn)
  obtain ⟨q, hq, hqp⟩ := hq
  have hne : connectedComponentIn Cᶜ p ≠ connectedComponentIn Cᶜ q := by
    intro heq
    exact hqp (heq.symm ▸ mem_connectedComponentIn hq)
  refine ⟨p, hp, q, hq, hne, Subset.antisymm ?_ ?_⟩
  · intro r hr
    rcases at_most_two_components_of_two_sided_plaques hJ.isClosed hJ.isConnected hplaque
      p q r hp hq hr with he | he | he
    · exact False.elim (hne he)
    · exact Or.inl (he.symm ▸ mem_connectedComponentIn hr)
    · exact Or.inr (he.symm ▸ mem_connectedComponentIn hr)
  · exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)

end MCWDClassification

