module
public import MCWDClassification.ChartLevelNeighbourhoods

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A surface chart transports connected components of subsets of its
source exactly, not merely into the corresponding component. -/
theorem chart_image_connectedComponentIn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (A : Set X) (hA : A ⊆ e.source)
    (x : X) (hx : x ∈ A) :
    e '' connectedComponentIn A x = connectedComponentIn (e '' A) (e x) := by
  apply Subset.antisymm
  · rintro y ⟨z, hz, rfl⟩
    exact (e.continuousOn.mono hA).mapsTo_connectedComponentIn hx hz
  · intro y hy
    have hyim : y ∈ e '' A := connectedComponentIn_subset _ _ hy
    have him : e '' A ⊆ e.target := by
      rintro z ⟨w, hw, rfl⟩
      exact e.map_source (hA hw)
    have hinv : e.symm '' (e '' A) = A := by
      ext z
      constructor
      · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
        simpa only [e.left_inv (hA hv)] using hv
      · intro hz
        exact ⟨e z, ⟨z, hz, rfl⟩, e.left_inv (hA hz)⟩
    have hz := (e.symm.continuousOn.mono him).mapsTo_connectedComponentIn
      (show e x ∈ e '' A from ⟨x, hx, rfl⟩) hy
    rw [hinv, e.left_inv (hA hx)] at hz
    exact ⟨e.symm y, hz, e.right_inv (him hyim)⟩

end MCWDClassification
