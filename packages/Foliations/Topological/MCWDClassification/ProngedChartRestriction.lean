module
public import MCWDClassification.ProngedPowerCharts
/-! # Restricting foliation charts and their local path components

Source: source/MCWD.pdf, the specified local leaves and uniqueness proof.
-/
@[expose] public section
open Set Filter
open scoped Topology
namespace MCWDClassification

theorem pathComponentIn_component_inter
    {X : Type*} [TopologicalSpace X] (A V : Set X) (x : X)
    (hxA : x ∈ A) (hxV : x ∈ V) :
    pathComponentIn (pathComponentIn A x ∩ V) x =
      pathComponentIn (A ∩ V) x := by
  apply Subset.antisymm
  · exact pathComponentIn_mono (inter_subset_inter_left V pathComponentIn_subset)
  · apply (isPathConnected_pathComponentIn (show x ∈ A ∩ V from ⟨hxA, hxV⟩)).subset_pathComponentIn (mem_pathComponentIn_self ⟨hxA, hxV⟩)
    intro y hy
    exact ⟨pathComponentIn_mono inter_subset_left hy, (pathComponentIn_subset hy).2⟩

theorem chart_image_restricted_pathComponentIn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (A : Set X) (V : Set Y) (x : X)
    (hxA : x ∈ A) (hxe : x ∈ e.source) (hxV : e x ∈ V) :
    e '' pathComponentIn ((A ∩ e.source) ∩ e ⁻¹' V) x =
      pathComponentIn ((e '' pathComponentIn (A ∩ e.source) x) ∩ V) (e x) := by
  rw [← pathComponentIn_component_inter (A ∩ e.source) (e ⁻¹' V) x ⟨hxA, hxe⟩ hxV]
  rw [chart_image_pathComponentIn e (pathComponentIn (A ∩ e.source) x ∩ e ⁻¹' V)
    (fun _ hz => (pathComponentIn_subset hz.1).2) x
    ⟨mem_pathComponentIn_self ⟨hxA, hxe⟩, hxV⟩]
  rw [image_inter_preimage]

end MCWDClassification
