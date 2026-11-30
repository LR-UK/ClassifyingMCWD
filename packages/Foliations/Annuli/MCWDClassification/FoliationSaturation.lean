module
public import MCWDClassification.SingularAnalyticFoliations
public import Mathlib.Topology.Connected.Basic

@[expose] public section
open Set Function
namespace MCWDClassification.SingularAnalyticFoliation

/--Source: source/MCWD.pdf.                    
                                                    -/
def saturation {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (D : SingularAnalyticFoliation M) (K : Set M) : Set M :=
  {y | ∃ x ∈ K, y ∈ D.leaf x}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Every point of the initial set belongs to its leaf union. -/
theorem subset_saturation (D : SingularAnalyticFoliation M) (K : Set M) :
    K ⊆ D.saturation K := fun x hx => ⟨x, hx, D.point_mem x⟩

/-- The leaf union consists exactly of points whose leaves meet the set. -/
theorem mem_saturation_iff_leaf_inter_nonempty (D : SingularAnalyticFoliation M)
    (K : Set M) (y : M) : y ∈ D.saturation K ↔ (D.leaf y ∩ K).Nonempty := by
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, (D.leaf_eq x y hy) ▸ D.point_mem x, hx⟩
  · rintro ⟨x, hx, hxK⟩
    exact ⟨x, hxK, (D.leaf_eq y x hx) ▸ D.point_mem y⟩

/-- Connectedness of the leaf union in the annulus proof (original line
920). Each connected leaf is attached to the connected initial set. -/
theorem isConnected_saturation (D : SingularAnalyticFoliation M)
    {K : Set M} (hK : IsConnected K) : IsConnected (D.saturation K) := by
  have hc : IsConnected (⋃ x ∈ K, K ∪ D.leaf x) :=
    IsConnected.biUnion_of_reflTransGen hK.nonempty
      (fun x hx => hK.union ⟨x, hx, D.point_mem x⟩ (D.connected x)) (by
        intro x hx y _
        exact Relation.ReflTransGen.single ⟨⟨x, Or.inl hx, Or.inl hx⟩, hx⟩)
  have heq : (⋃ x ∈ K, K ∪ D.leaf x) = D.saturation K := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp hy
      rcases hy with hy | hy
      · exact D.subset_saturation K hy
      · exact ⟨x, hx, hy⟩
    · rintro ⟨x, hx, hy⟩
      exact mem_iUnion₂.mpr ⟨x, hx, Or.inr hy⟩
  exact heq ▸ hc

/-- The same connectedness statement after applying a continuous iterate. -/
theorem isConnected_saturation_image (D : SingularAnalyticFoliation M)
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsConnected K)
    (f : X → M) (hf : ContinuousOn f K) :
    IsConnected (D.saturation (f '' K)) :=
  D.isConnected_saturation (hK.image f hf)

end MCWDClassification.SingularAnalyticFoliation
