module
public import MCWDClassification.WholeLeafBandFrontier
public import MCWDClassification.ConnectedCoordinateBand

@[expose] public section
open Set Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Connected slices and whole-leaf containment identify the full slice
with the connected level leaf through each point of a band. -/
theorem levelComponent_eq_slice_of_whole_leaf_band
    {X : Type*} [TopologicalSpace X] (u : X → ℝ) (A W : Set X)
    (hAW : A ⊆ W) (hsat : ∀ x ∈ A, levelComponent u x ⊆ A)
    (hfibre : ∀ t : ℝ, IsPreconnected ({x | u x = t} ∩ W))
    (x : X) (hx : x ∈ A) :
    levelComponent u x = {y | u y = u x} ∩ W := by
  apply Subset.antisymm
  · intro y hy
    exact ⟨levelComponent_subset u x hy, hAW (hsat x hx hy)⟩
  · exact (hfibre (u x)).subset_connectedComponentIn ⟨rfl, hAW hx⟩ inter_subset_left

/-- The frontier of a nondegenerate whole-leaf band with connected slices
consists of exactly its two disjoint extreme leaves. -/
theorem whole_leaf_band_frontier_two_leaves
    {X : Type*} [TopologicalSpace X] (u : X → ℝ)
    (hu : Continuous u) (ho : IsOpenMap u)
    (A W : Set X) (hA : IsClosed A) (hW : IsOpen W)
    (a b : ℝ) (hab : a < b) (hband : A = W ∩ u ⁻¹' Icc a b)
    (him : u '' A = Icc a b)
    (hsat : ∀ x ∈ A, levelComponent u x ⊆ A)
    (hfibre : ∀ t : ℝ, IsPreconnected ({x | u x = t} ∩ W)) :
    ∃ x y : X, x ∈ A ∧ y ∈ A ∧ u x = a ∧ u y = b ∧
      frontier A = levelComponent u x ∪ levelComponent u y ∧
      Disjoint (levelComponent u x) (levelComponent u y) := by
  have ha : a ∈ u '' A := him.symm ▸ (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
  have hb : b ∈ u '' A := him.symm ▸ (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
  obtain ⟨x, hx, hxa⟩ := ha
  obtain ⟨y, hy, hyb⟩ := hb
  have hAW : A ⊆ W := by rw [hband]; exact inter_subset_left
  have hxleaf := levelComponent_eq_slice_of_whole_leaf_band u A W hAW hsat hfibre x hx
  have hyleaf := levelComponent_eq_slice_of_whole_leaf_band u A W hAW hsat hfibre y hy
  have hfront := coordinate_band_frontier_eq_endpoint_levels u hu ho A W hA hW a b hab hband
  refine ⟨x, y, hx, hy, hxa, hyb, ?_, ?_⟩
  · ext z
    rw [hfront]
    constructor
    · rintro ⟨hz, hzval | hzval⟩
      · left
        rw [hxleaf]
        exact ⟨hzval.trans hxa.symm, hAW hz⟩
      · right
        rw [hyleaf]
        exact ⟨hzval.trans hyb.symm, hAW hz⟩
    · rintro (hz | hz)
      · exact ⟨hsat x hx hz, Or.inl ((levelComponent_subset u x hz).trans hxa)⟩
      · exact ⟨hsat y hy hz, Or.inr ((levelComponent_subset u y hz).trans hyb)⟩
  · apply Set.disjoint_left.mpr
    intro z hzx hzy
    have hza := (levelComponent_subset u x hzx).trans hxa
    have hzb := (levelComponent_subset u y hzy).trans hyb
    exact (ne_of_lt hab) (hza.symm.trans hzb)

/-- The same band has connected interior, is its closure, and has precisely
two disjoint boundary leaves. This does not yet assert annular topology. -/
theorem whole_leaf_band_connected_interior_and_boundary
    {X : Type*} [TopologicalSpace X] (u : X → ℝ)
    (hu : Continuous u) (ho : IsOpenMap u)
    (A W : Set X) (hA : IsClosed A) (hW : IsOpen W)
    (a b : ℝ) (hab : a < b) (hband : A = W ∩ u ⁻¹' Icc a b)
    (him : u '' A = Icc a b)
    (hsat : ∀ x ∈ A, levelComponent u x ⊆ A)
    (hfibre : ∀ t : ℝ, IsPreconnected ({x | u x = t} ∩ W)) :
    IsConnected (interior A) ∧ closure (interior A) = A ∧
      ∃ x y : X, x ∈ A ∧ y ∈ A ∧ u x = a ∧ u y = b ∧
        frontier A = levelComponent u x ∪ levelComponent u y ∧
        Disjoint (levelComponent u x) (levelComponent u y) := by
  exact ⟨isConnected_interior_coordinate_band u hu ho A W hA hW hab hband him hfibre,
    (coordinate_band_interior_and_closure u hu ho A W hA hW hab hband).2,
    whole_leaf_band_frontier_two_leaves u hu ho A W hA hW a b hab hband him hsat hfibre⟩

end MCWDClassification
