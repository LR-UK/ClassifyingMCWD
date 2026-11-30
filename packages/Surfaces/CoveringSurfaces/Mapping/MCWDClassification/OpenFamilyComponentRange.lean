module
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Actual components of a pairwise disjoint OPEN connected family are the
original members, without an assumed component identification. -/
theorem component_iUnion_disjoint_open_family
    {X ι : Type*} [TopologicalSpace X] (A : ι → Set X)
    (hopen : ∀ i,IsOpen (A i)) (hconn : ∀ i,IsConnected (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (i : ι) {x : X} (hx : x ∈ A i) :
    connectedComponentIn (⋃ j,A j) x = A i := by
  classical
  have hAi : A i ⊆ ⋃ j,A j := subset_iUnion A i
  have hOther : IsOpen (⋃ j,⋃ (_ : j ≠ i),A j) :=
    isOpen_iUnion (fun j => isOpen_iUnion (fun _ => hopen j))
  have hD : Disjoint (A i) (⋃ j,⋃ (_ : j ≠ i),A j) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨j,hji,hyj⟩ := mem_iUnion₂.mp hy'
    exact disjoint_left.mp (hdis (Ne.symm hji)) hy hyj
  have hcover : connectedComponentIn (⋃ j,A j) x ⊆ A i ∪ ⋃ j,⋃ (_ : j ≠ i),A j := by
    intro y hy
    obtain ⟨j,hyj⟩ := mem_iUnion.mp (connectedComponentIn_subset _ _ hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hyj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,hji,hyj⟩)
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (hopen i) hOther hD hcover ⟨x,mem_connectedComponentIn (hAi hx),hx⟩
  · exact (hconn i).isPreconnected.subset_connectedComponentIn hx hAi

/-- Exact physical component-set range of the original open family. -/
theorem component_range_iUnion_disjoint_open_family
    {X ι : Type*} [TopologicalSpace X] (A : ι → Set X)
    (hopen : ∀ i,IsOpen (A i)) (hconn : ∀ i,IsConnected (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    connectedComponentIn (⋃ i,A i) '' (⋃ i,A i) = range A := by
  ext R
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
    exact ⟨i,(component_iUnion_disjoint_open_family A hopen hconn hdis i hxi).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨x,hx⟩ := (hconn i).nonempty
    exact ⟨x,mem_iUnion.mpr ⟨i,hx⟩,component_iUnion_disjoint_open_family A hopen hconn hdis i hx⟩

/-- The extended number of these actual physical component sets is exactly
the original index count. The statement also retains infinite index cases. -/
theorem component_range_encard_iUnion_disjoint_open_family
    {X ι : Type*} [TopologicalSpace X] (A : ι → Set X)
    (hopen : ∀ i,IsOpen (A i)) (hconn : ∀ i,IsConnected (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    (connectedComponentIn (⋃ i,A i) '' (⋃ i,A i)).encard = ENat.card ι := by
  rw [component_range_iUnion_disjoint_open_family A hopen hconn hdis]
  apply Function.Injective.encard_range
  intro i j heq
  by_contra hij
  obtain ⟨x,hx⟩ := (hconn i).nonempty
  exact disjoint_left.mp (hdis hij) hx (heq ▸ hx)

end MCWDClassification
