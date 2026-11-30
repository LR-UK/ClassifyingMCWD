module
public import MCWDClassification.ProperLevelLeaves

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- An end as defined in the manuscript (update2 lines 1278–1280): a
compatible choice of a connected component outside every compact set.
No topology on the ends or on a compactification is imposed here. -/
structure SurfaceEnd (X : Type*) [TopologicalSpace X] where
  region : (K : Set X) → IsCompact K → Set X
  component : ∀ K hK, ∃ x ∈ Kᶜ, region K hK = connectedComponentIn Kᶜ x
  nested : ∀ K L hK hL, K ⊆ L → region L hL ⊆ region K hK

namespace SurfaceEnd
variable {X : Type*} [TopologicalSpace X]

 theorem region_nonempty (e : SurfaceEnd X) (K : Set X) (hK : IsCompact K) :
    (e.region K hK).Nonempty := by
  obtain ⟨x, hx, he⟩ := e.component K hK
  exact ⟨x, he ▸ mem_connectedComponentIn hx⟩

 theorem region_subset_compl (e : SurfaceEnd X) (K : Set X) (hK : IsCompact K) :
    e.region K hK ⊆ Kᶜ := by
  obtain ⟨x, _, he⟩ := e.component K hK
  rw [he]
  exact connectedComponentIn_subset _ _

 theorem region_isConnected (e : SurfaceEnd X) (K : Set X) (hK : IsCompact K) :
    IsConnected (e.region K hK) := by
  obtain ⟨x, hx, he⟩ := e.component K hK
  rw [he]
  exact isConnected_connectedComponentIn_iff.mpr hx

/-- Any point of the selected component may be used as its base point. -/
theorem region_eq_component (e : SurfaceEnd X) (K : Set X) (hK : IsCompact K)
    {x : X} (hx : x ∈ e.region K hK) :
    e.region K hK = connectedComponentIn Kᶜ x := by
  obtain ⟨y, _, he⟩ := e.component K hK
  rw [he] at hx ⊢
  exact connectedComponentIn_eq hx

/-- A compact space has no compatible end: its whole-space complement
has no connected component to select. -/
theorem not_nonempty_of_compact [CompactSpace X] : ¬ Nonempty (SurfaceEnd X) := by
  rintro ⟨e⟩
  obtain ⟨x, hx⟩ := e.region_nonempty univ isCompact_univ
  exact (e.region_subset_compl univ isCompact_univ hx) (mem_univ x)

end SurfaceEnd
end MCWDClassification
