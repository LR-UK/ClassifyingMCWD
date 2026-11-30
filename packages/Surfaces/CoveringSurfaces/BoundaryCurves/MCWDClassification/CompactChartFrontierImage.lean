module
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
@[expose] public section
noncomputable section
open Set
namespace MCWDClassification
/-- A compact set contained in an actual open chart has exactly the image
of its original frontier as the frontier of its image. -/
theorem compact_chart_frontier_image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) {K : Set X} (hK : IsCompact K) (hKs : K ⊆ e.source) :
    frontier (e '' K) = e '' frontier K := by
  have hKi : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hmap : e.IsImage K (e '' K) := by
    intro x hx
    constructor
    · rintro ⟨y,hy,heq⟩
      exact (e.injOn (hKs hy) hx heq) ▸ hy
    · intro hxK
      exact ⟨x,hxK,rfl⟩
  have hfrontK : frontier K ⊆ e.source :=
    (frontier_subset_closure.trans hK.isClosed.closure_eq.subset).trans hKs
  have hfrontI : frontier (e '' K) ⊆ e.target := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hKi.isClosed.closure_eq ▸ frontier_subset_closure hy
    exact e.map_source (hKs hx)
  have hh := hmap.frontier.image_eq
  rw [inter_eq_self_of_subset_right hfrontK,inter_eq_self_of_subset_right hfrontI] at hh
  exact hh.symm
end MCWDClassification
