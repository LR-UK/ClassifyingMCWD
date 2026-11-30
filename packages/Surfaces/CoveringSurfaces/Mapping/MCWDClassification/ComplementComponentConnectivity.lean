module
public import MCWDClassification.RegularComplementConnectivity
public import MCWDClassification.AnalyticComponentFrontiers
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification
/-- Every complementary component of ONE actual component of a proper
open set meets the complement of the WHOLE open set. Other open components
cannot create a new complementary component: their connected closures
reach the original frontier. -/
theorem complement_component_meets_original_complement
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    {D : Set X} (hD : IsOpen D) (hDne : D ≠ univ) {a : X} (_ha : a ∈ D) :
    ∀ x ∈ (connectedComponentIn D a)ᶜ,∃ y ∈ Dᶜ,
      y ∈ connectedComponentIn ((connectedComponentIn D a)ᶜ) x := by
  intro x hx
  by_cases hxD : x ∈ D
  · let K := connectedComponentIn D x
    have hxK : x ∈ K := mem_connectedComponentIn hxD
    have hCa : IsOpen (connectedComponentIn D a) := hD.connectedComponentIn
    have hdis : Disjoint K (connectedComponentIn D a) := by
      apply disjoint_left.mpr
      intro z hzK hzA
      have heq : connectedComponentIn D a = K :=
        (connectedComponentIn_eq hzA).trans (connectedComponentIn_eq hzK).symm
      exact hx (heq.symm ▸ hxK)
    have hcldis : Disjoint (closure K) (connectedComponentIn D a) := hdis.closure_left hCa
    have hclsub : closure K ⊆ (connectedComponentIn D a)ᶜ :=
      fun _ h hk => disjoint_left.mp hcldis h hk
    have hKne : K ≠ univ := by
      intro heq
      apply hDne
      apply eq_univ_iff_forall.mpr
      intro z
      have hzK : z ∈ K := by rw [heq]; exact mem_univ z
      exact connectedComponentIn_subset D x hzK
    obtain ⟨y,hy⟩ := nonempty_frontier_iff.mpr ⟨⟨x,hxK⟩,hKne⟩
    have hKF : frontier K ⊆ frontier D := by
      change frontier (connectedComponentIn D x) ⊆ frontier D
      rw [connectedComponentIn_open_eq_compl_frontier hD hxD]
      exact frontier_component_compl_subset isClosed_frontier x
    have hyD : y ∈ Dᶜ := fun hyD => (hKF hy).2 (hD.interior_eq.symm ▸ hyD)
    have hclpre : IsPreconnected (closure K) := isPreconnected_connectedComponentIn.closure
    have hclcomp := hclpre.subset_connectedComponentIn (subset_closure hxK) hclsub
    exact ⟨y,hyD,hclcomp (frontier_subset_closure hy)⟩
  · exact ⟨x,hxD,mem_connectedComponentIn hx⟩

/-- Passing from a proper open set to ONE of its actual connected components
cannot increase the number of complementary components. The surjection
is derived from genuine frontier witnesses, not assumed. -/
theorem complement_component_card_le_original_complement
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    {D : Set X} (hD : IsOpen D) (hDne : D ≠ univ) {a : X} (ha : a ∈ D) :
    ENat.card (ConnectedComponents ↥((connectedComponentIn D a)ᶜ)) ≤
      ENat.card (ConnectedComponents ↥(Dᶜ)) := by
  apply connectedComponents_card_le_of_component_meets_subset
    (compl_subset_compl.mpr (connectedComponentIn_subset D a))
  exact complement_component_meets_original_complement hD hDne ha
/-- Adjoining a genuine preconnected set which meets the original set
can merge complementary components but cannot add any. This supplies the
component-count comparison for cutting by a disk on the sphere. -/
theorem connectedComponents_union_card_le_of_preconnected_inter
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hB : IsPreconnected B) (hAB : (A ∩ B).Nonempty) :
    ENat.card (ConnectedComponents ↥(A ∪ B)) ≤ ENat.card (ConnectedComponents A) := by
  apply connectedComponents_card_le_of_component_meets_subset subset_union_left
  intro x hx
  rcases hx with hxA | hxB
  · exact ⟨x,hxA,mem_connectedComponentIn (Or.inl hxA)⟩
  · obtain ⟨p,hpA,hpB⟩ := hAB
    have hs := hB.subset_connectedComponentIn hxB (show B ⊆ A ∪ B from subset_union_right)
    exact ⟨p,hpA,hs hpB⟩
end MCWDClassification
