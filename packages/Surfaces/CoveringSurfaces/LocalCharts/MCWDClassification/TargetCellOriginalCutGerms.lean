module
public import MCWDClassification.TargetCutCellFrontierOffEndpoints
@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology
namespace MCWDClassification
/-- At an actual interior point of one original disjoint cut, the frontier
of an incident actual cell has EXACTLY that original cut germ. Other cuts
are excluded by finite closedness; cell-boundary support is derived. -/
theorem target_cell_frontier_eq_original_cut_germ
    {ι : Type*} [Fintype ι] {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (A : ι → Set ℂ) (hA : ∀ i,IsClosed (A i)) (hpair : Pairwise (Disjoint on A))
    (i : ι) (x z : ℂ) (hzA : z ∈ A i) (hzΩ : z ∈ Ω)
    (htrace : A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ j,A j) x)) :
    ∀ᶠ w in 𝓝 z,w ∈ frontier (connectedComponentIn (Ω \ ⋃ j,A j) x) ↔ w ∈ A i := by
  classical
  let K := ⋃ j,A j
  let F := Ω \ K
  let Δ := connectedComponentIn F x
  have hK : IsClosed K := isClosed_iUnion_of_finite hA
  have hF : IsOpen F := hΩ.sdiff hK
  have hΔfront : frontier Δ ⊆ frontier F := by
    have hn : Δ.Nonempty := by
      by_contra hn
      have he : Δ = ∅ := not_nonempty_iff_eq_empty.mp hn
      have hz := htrace hzA
      change z ∈ frontier Δ at hz
      simp only [he,frontier_empty,mem_empty_iff_false] at hz
    have hxF := connectedComponentIn_nonempty_iff.mp hn
    have heq := connectedComponentIn_open_eq_compl_frontier hF hxF
    change frontier (connectedComponentIn F x) ⊆ frontier F
    rw [heq]
    exact frontier_component_compl_subset isClosed_frontier x
  let O := ⋃ j ∈ Finset.univ.erase i,A j
  have hO : IsClosed O := isClosed_biUnion_finset (fun j _ => hA j)
  have hzO : z ∉ O := by
    intro hzO
    obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hzO
    exact disjoint_left.mp (hpair (Finset.mem_erase.mp hj).1.symm) hzA hzj
  filter_upwards [hΩ.mem_nhds hzΩ,hO.isOpen_compl.mem_nhds hzO] with w hwΩ hwO
  constructor
  · intro hw
    have hwF := hΔfront hw
    have hwK : w ∈ K := by
      have hh := frontier_inter_subset Ω Kᶜ hwF
      rcases hh with ⟨h,_⟩ | ⟨_,h⟩
      · exact False.elim (h.2 (hΩ.interior_eq.symm ▸ hwΩ))
      · rw [frontier_compl] at h
        exact hK.closure_eq ▸ frontier_subset_closure h
    obtain ⟨j,hwj⟩ := mem_iUnion.mp hwK
    by_cases hji : j = i
    · exact hji ▸ hwj
    · exact False.elim (hwO (mem_iUnion₂.mpr
        ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩,hwj⟩))
  · intro hw
    exact htrace hw
end MCWDClassification
