module
public import Mathlib.Topology.Separation.Basic
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- The frontier of a finite closed obstacle union is EXACTLY the union
of original piece frontiers exposed to the complement of the whole union. -/
theorem finite_closed_obstacle_frontier_eq
    {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (K : ι → Set X) (hK : ∀ i,IsClosed (K i)) :
    frontier (⋃ i,K i) = (⋃ i,frontier (K i)) ∩ closure ((⋃ i,K i)ᶜ) := by
  have hU : IsClosed (⋃ i,K i) := isClosed_iUnion_of_finite hK
  ext x
  constructor
  · intro hx
    have hxU : x ∈ ⋃ i,K i := hU.closure_eq ▸ frontier_subset_closure hx
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hxU
    have hxc : x ∈ closure ((⋃ i,K i)ᶜ) := by
      rw [frontier_eq_closure_inter_closure] at hx
      exact hx.2
    refine ⟨mem_iUnion.mpr ⟨i,?_⟩,hxc⟩
    rw [(hK i).frontier_eq]
    refine ⟨hxi,?_⟩
    intro hi
    have hxint : x ∈ interior (⋃ j,K j) := interior_mono (subset_iUnion K i) hi
    exact disjoint_left.mp disjoint_interior_frontier hxint hx
  · rintro ⟨hx,hxc⟩
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure (mem_iUnion.mpr ⟨i,(hK i).closure_eq ▸ frontier_subset_closure hxi⟩),hxc⟩

/-- For the ACTUAL inner region W minus K, proved relative closure inside W
identifies its entire relative frontier with the occupied obstacle frontier. -/
theorem relative_inner_region_frontier_eq
    {X : Type*} [TopologicalSpace X] {Ω W K : Set X}
    (hW : IsOpen W) (hWΩ : W ⊆ Ω) (hcl : closure (W \ K) ∩ Ω ⊆ W) :
    frontier (W \ K) ∩ Ω = frontier K ∩ W := by
  have hlocal : frontier (W \ K) ∩ W = frontier K ∩ W := by
    simpa only [sdiff_eq,inter_comm W,frontier_compl] using
      frontier_inter_open_inter (s := Kᶜ) hW
  ext x
  constructor
  · rintro ⟨hx,hxΩ⟩
    have hxW := hcl ⟨frontier_subset_closure hx,hxΩ⟩
    exact hlocal ▸ ⟨hx,hxW⟩
  · intro hx
    have hh : x ∈ frontier (W \ K) ∩ W := hlocal.symm ▸ hx
    exact ⟨hh.1,hWΩ hh.2⟩
end MCWDClassification
