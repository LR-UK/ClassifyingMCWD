module
public import MCWDClassification.SingularAnalyticFoliations

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification

/-- Taking a component commutes with restricting that component again. -/
theorem component_inter_component {X : Type*} [TopologicalSpace X] (A W : Set X)
    (x : X) (hx : x ∈ A ∩ W) :
    connectedComponentIn (connectedComponentIn A x ∩ W) x =
      connectedComponentIn (A ∩ W) x := by
  apply Subset.antisymm
  · exact connectedComponentIn_mono x
      (inter_subset_inter_left W (connectedComponentIn_subset A x))
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
    · exact mem_connectedComponentIn hx
    · intro y hy
      exact ⟨connectedComponentIn_mono x inter_subset_left hy,
        (connectedComponentIn_subset _ _ hy).2⟩

/-- Equality of plaques on one neighbourhood persists after shrinking it. -/
theorem component_inter_eq_of_larger_neighbourhood
    {X : Type*} [TopologicalSpace X] (A B V W : Set X) (x : X)
    (hxA : x ∈ A) (hxB : x ∈ B) (hxW : x ∈ W) (hWV : W ⊆ V)
    (heq : connectedComponentIn (A ∩ V) x = connectedComponentIn (B ∩ V) x) :
    connectedComponentIn (A ∩ W) x = connectedComponentIn (B ∩ W) x := by
  have hAV : (A ∩ V) ∩ W = A ∩ W := by
    ext y
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hWV h.2⟩, h.2⟩⟩
  have hBV : (B ∩ V) ∩ W = B ∩ W := by
    ext y
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hWV h.2⟩, h.2⟩⟩
  have hA := component_inter_component (A ∩ V) W x ⟨⟨hxA, hWV hxW⟩, hxW⟩
  have hB := component_inter_component (B ∩ V) W x ⟨⟨hxB, hWV hxW⟩, hxW⟩
  rw [hAV] at hA
  rw [hBV] at hB
  rw [← hA, heq, hB]

/-- An analytic foliation's local holomorphic model remains valid on
any smaller neighbourhood, allowing a common surface chart to be chosen. -/
theorem foliation_local_model_restrict
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (C : SingularAnalyticFoliation M) (q : M → ℂ) (V W : Set M)
    (hWV : W ⊆ V)
    (hmodel : ∀ x ∈ V, connectedComponentIn (C.leaf x ∩ V) x =
      connectedComponentIn ({y | (q y).im = (q x).im} ∩ V) x) :
    ∀ x ∈ W, connectedComponentIn (C.leaf x ∩ W) x =
      connectedComponentIn ({y | (q y).im = (q x).im} ∩ W) x := by
  intro x hx
  exact component_inter_eq_of_larger_neighbourhood
    (C.leaf x) {y | (q y).im = (q x).im} V W x
    (C.point_mem x) rfl hx hWV (hmodel x (hWV hx))

end MCWDClassification
