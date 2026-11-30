module
public import MCWDClassification.ComplementComponentConnectivity
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification
/-- Component frontiers miss the original set whenever its actual
components are open. No local connectedness at omitted ambient points is
needed; this is used at infinity in the one-point sphere. -/
theorem frontier_component_subset_compl_of_open_components
    {X : Type*} [TopologicalSpace X] {D : Set X}
    (hcomp : ∀ x ∈ D,IsOpen (connectedComponentIn D x)) (a : X) :
    frontier (connectedComponentIn D a) ⊆ Dᶜ := by
  intro x hx hxD
  by_cases hxK : x ∈ connectedComponentIn D a
  · exact hx.2 ((hcomp a (connectedComponentIn_nonempty_iff.mp ⟨x,hxK⟩)).interior_eq.symm ▸ hxK)
  · have hdis : Disjoint (connectedComponentIn D x) (connectedComponentIn D a) := by
      apply disjoint_left.mpr
      intro z hzX hzA
      have heq : connectedComponentIn D x = connectedComponentIn D a :=
        (connectedComponentIn_eq hzX).trans (connectedComponentIn_eq hzA).symm
      exact hxK (heq ▸ mem_connectedComponentIn hxD)
    have hcldis := hdis.closure_right (hcomp x hxD)
    exact disjoint_left.mp hcldis (mem_connectedComponentIn hxD) (frontier_subset_closure hx)

/-- Frontier witnesses compare complementary components using only the
openness of components INSIDE the given proper open region, rather than a
global local-connectedness instance for its ambient compactification. -/
theorem complement_component_meets_of_open_components
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {D : Set X}
    (hcomp : ∀ x ∈ D,IsOpen (connectedComponentIn D x))
    (hDne : D ≠ univ) {a : X} (ha : a ∈ D) :
    ∀ x ∈ (connectedComponentIn D a)ᶜ,∃ y ∈ Dᶜ,
      y ∈ connectedComponentIn ((connectedComponentIn D a)ᶜ) x := by
  intro x hx
  by_cases hxD : x ∈ D
  · let K := connectedComponentIn D x
    have hxK : x ∈ K := mem_connectedComponentIn hxD
    have hdis : Disjoint K (connectedComponentIn D a) := by
      apply disjoint_left.mpr
      intro z hzK hzA
      have heq : connectedComponentIn D a = K :=
        (connectedComponentIn_eq hzA).trans (connectedComponentIn_eq hzK).symm
      exact hx (heq.symm ▸ hxK)
    have hcldis : Disjoint (closure K) (connectedComponentIn D a) := hdis.closure_left (hcomp a ha)
    have hclsub : closure K ⊆ (connectedComponentIn D a)ᶜ :=
      fun _ h hk => disjoint_left.mp hcldis h hk
    have hKne : K ≠ univ := by
      intro heq
      apply hDne
      apply eq_univ_iff_forall.mpr
      intro z
      have hzK : z ∈ K := by rw [heq];exact mem_univ z
      exact connectedComponentIn_subset D x hzK
    obtain ⟨y,hy⟩ := nonempty_frontier_iff.mpr ⟨⟨x,hxK⟩,hKne⟩
    have hyD : y ∈ Dᶜ := frontier_component_subset_compl_of_open_components hcomp x hy
    have hclpre : IsPreconnected (closure K) := isPreconnected_connectedComponentIn.closure
    have hclcomp := hclpre.subset_connectedComponentIn (subset_closure hxK) hclsub
    exact ⟨y,hyD,hclcomp (frontier_subset_closure hy)⟩
  · exact ⟨x,hxD,mem_connectedComponentIn hx⟩

/-- The actual complementary-component CARD inequality under component
openness, derived from genuine frontier witnesses. -/
theorem complement_component_card_le_of_open_components
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {D : Set X}
    (hcomp : ∀ x ∈ D,IsOpen (connectedComponentIn D x))
    (hDne : D ≠ univ) {a : X} (ha : a ∈ D) :
    ENat.card (ConnectedComponents ↥((connectedComponentIn D a)ᶜ)) ≤
      ENat.card (ConnectedComponents ↥(Dᶜ)) := by
  apply connectedComponents_card_le_of_component_meets_subset
    (compl_subset_compl.mpr (connectedComponentIn_subset D a))
  exact complement_component_meets_of_open_components hcomp hDne ha
end MCWDClassification
