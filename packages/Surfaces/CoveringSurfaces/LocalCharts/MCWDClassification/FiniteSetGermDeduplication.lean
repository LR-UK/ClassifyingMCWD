module
public import Mathlib.Topology.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- A finite set-germ coincidence/isolation alternative gives ONE open
neighbourhood on which all alternatives hold literally. It is used for
one-sided branch carriers as well as full analytic arcs. -/
theorem finite_set_germs_common_neighbourhood
    {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (S : ι → Set X) (p : X)
    (hpair : ∀ i j,(∀ᶠ z in 𝓝 p,z ∈ S i ↔ z ∈ S j) ∨
      (∀ᶠ z in 𝓝 p,z ∈ S i ∩ S j → z = p)) :
    ∃ U : Set X,IsOpen U ∧ p ∈ U ∧
      ∀ i j,(∀ z ∈ U,z ∈ S i ↔ z ∈ S j) ∨
        (∀ z ∈ U,z ∈ S i ∩ S j → z = p) := by
  classical
  have hd : ∀ i j, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ((∀ z ∈ U, z ∈ S i ↔ z ∈ S j) ∨
        (∀ z ∈ U, z ∈ S i ∩ S j → z = p)) := by
    intro i j
    rcases hpair i j with heq | hiso
    · obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.mp heq
      exact ⟨U, hUo, hpU, Or.inl hU⟩
    · obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.mp hiso
      exact ⟨U, hUo, hpU, Or.inr hU⟩
  choose U hUo hpU hU using hd
  refine ⟨⋂ i, ⋂ j, U i j, isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (hUo i)), ?_, ?_⟩
  · exact mem_iInter.mpr (fun i => mem_iInter.mpr (hpU i))
  · intro i j
    have hsub : (⋂ k, ⋂ l, U k l) ⊆ U i j := fun _ hz => mem_iInter.mp (mem_iInter.mp hz i) j
    rcases hU i j with heq | hiso
    · exact Or.inl (fun z hz => heq z (hsub hz))
    · exact Or.inr (fun z hz => hiso z (hsub hz))

/-- Deduplicate coincident physical set germs while retaining the exact map
from EVERY original label to its restricted carrier. Distinct retained
carriers meet only at the centre; no pairwise-disjoint family is assumed. -/
theorem finite_set_germs_distinct_carriers
    {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (S : ι → Set X) (p : X) (hpS : ∀ i,p ∈ S i)
    (hpair : ∀ i j,(∀ᶠ z in 𝓝 p,z ∈ S i ↔ z ∈ S j) ∨
      (∀ᶠ z in 𝓝 p,z ∈ S i ∩ S j → z = p)) :
    ∃ U : Set X,IsOpen U ∧ p ∈ U ∧ ∃ F : Finset (Set X),
      (⋃ A ∈ F,A) = U ∩ ⋃ i,S i ∧
      (∀ A ∈ F,p ∈ A ∧ A ⊆ U ∧ ∃ i,A = U ∩ S i) ∧
      (∀ i,U ∩ S i ∈ F) ∧
      ∀ A ∈ F,∀ B ∈ F,A ≠ B → A ∩ B ⊆ {p} := by
  classical
  obtain ⟨U,hU,hpU,hlocalPair⟩ := finite_set_germs_common_neighbourhood S p hpair
  let F : Finset (Set X) := Finset.univ.image (fun i : ι => U ∩ S i)
  have hmem (i : ι) : U ∩ S i ∈ F := Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  have hcover : (⋃ A ∈ F,A) = U ∩ ⋃ i,S i := by
    ext z
    constructor
    · intro hz
      obtain ⟨A,hA,hzA⟩ := mem_iUnion₂.mp hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
      exact ⟨hzA.1,mem_iUnion.mpr ⟨i,hzA.2⟩⟩
    · rintro ⟨hzU,hzS⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hzS
      exact mem_iUnion₂.mpr ⟨U ∩ S i,hmem i,hzU,hi⟩
  refine ⟨U,hU,hpU,F,hcover,?_,hmem,?_⟩
  · intro A hA
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨⟨hpU,hpS i⟩,inter_subset_left,i,rfl⟩
  · intro A hA B hB hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
    rcases hlocalPair i j with heq | hiso
    · exact (hne (by ext z;exact and_congr_right (fun hz => heq z hz))).elim
    · intro z hz
      exact mem_singleton_iff.mpr (hiso z hz.1.1 ⟨hz.1.2,hz.2.2⟩)

end MCWDClassification
