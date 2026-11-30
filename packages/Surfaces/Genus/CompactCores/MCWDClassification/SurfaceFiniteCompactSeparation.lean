module
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Order.Compact

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- Mathlib's separation of two disjoint compact sets supplies
pairwise disjoint open neighbourhoods for a finite disjoint family. -/
theorem exists_pairwise_disjoint_open_neighborhoods_of_compact_family
    {X I : Type*} [TopologicalSpace X] [T2Space X] [Finite I]
    (A : I → Set X) (hA : ∀ i, IsCompact (A i))
    (hdis : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ W : I → Set X, (∀ i, IsOpen (W i)) ∧
      (∀ i, A i ⊆ W i) ∧ Pairwise fun i j => Disjoint (W i) (W j) := by
  classical
  have hpairs : ∀ i j : I, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      A i ⊆ U ∧ A j ⊆ V ∧ (i ≠ j → Disjoint U V) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
        fun hn => (hn hij).elim⟩
    · obtain ⟨U,V,hU,hV,hi,hj,hd⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hA i) (hA j) (hdis hij)
      exact ⟨U,V,hU,hV,hi,hj,fun _ => hd⟩
  choose U V hU hV hAU hAV hUV using hpairs
  let W := fun i => (⋂ j, U i j) ∩ (⋂ j, V j i)
  refine ⟨W,fun i => (isOpen_iInter_of_finite fun j => hU i j).inter
    (isOpen_iInter_of_finite fun j => hV j i),?_,?_⟩
  · intro i x hx
    exact ⟨mem_iInter.mpr (fun j => hAU i j hx),
      mem_iInter.mpr (fun j => hAV j i hx)⟩
  · intro i j hij
    exact (hUV i j hij).mono
      (fun x hx => mem_iInter.mp hx.1 j)
      (fun x hx => mem_iInter.mp hx.2 i)

end MCWDClassification
#print axioms MCWDClassification.exists_pairwise_disjoint_open_neighborhoods_of_compact_family
