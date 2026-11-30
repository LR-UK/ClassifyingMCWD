module
public import MCWDClassification.NetworkSourceTargetCells
public import MCWDClassification.AnalyticComponentFrontiers

@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- The ACTUAL frontier of any cut-complement cell is supported on the
ORIGINAL outer frontier and the ORIGINAL closed cut. Empty cells are
included, and no cell-boundary regularity is assumed. -/
theorem cut_cell_frontier_subset_original_network
    {Ω K : Set ℂ} (hΩ : IsOpen Ω) (hK : IsClosed K) (a : ℂ) :
    frontier (connectedComponentIn (Ω \ K) a) ⊆ frontier Ω ∪ K := by
  intro z hz
  have hF : IsOpen (Ω \ K) := hΩ.sdiff hK
  have hnon : (connectedComponentIn (Ω \ K) a).Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    simp only [he,frontier_empty,mem_empty_iff_false] at hz
  have ha := connectedComponentIn_nonempty_iff.mp hnon
  have heq := connectedComponentIn_open_eq_compl_frontier hF ha
  rw [heq] at hz
  have hzF : z ∈ frontier (Ω \ K) := frontier_component_compl_subset isClosed_frontier a hz
  have hset : Ω \ K = Ω ∩ Kᶜ := by ext w; rfl
  rw [hset] at hzF
  rcases frontier_inter_subset Ω Kᶜ hzF with ⟨h,_⟩ | ⟨_,h⟩
  · exact Or.inl h
  · rw [frontier_compl] at h
    exact Or.inr (hK.closure_eq ▸ frontier_subset_closure h)

end MCWDClassification
