module
public import MCWDClassification.CanonicalLayerPlaqueGeometry
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification
/-- Local occupied-side geometry makes incidence with a closed boundary
constant along every genuine preconnected physical edge. The local input
is the previously derived full-or-empty frontier germ, not a global
boundary decomposition or edge-incidence premise. -/
theorem frontier_incidence_constant_on_preconnected_edge
    {X : Type*} [TopologicalSpace X] {S D A : Set X}
    (hD : IsPreconnected D) (hDS : D ⊆ S)
    (hlocal : ∀ x ∈ D,∃ O : Set X,IsOpen O ∧ x ∈ O ∧
      (frontier A ∩ O = S ∩ O ∨ frontier A ∩ O = ∅)) :
    D ⊆ frontier A ∨ Disjoint D (frontier A) := by
  let T : Set D := Subtype.val ⁻¹' frontier A
  have hTc : IsClosed T := isClosed_frontier.preimage continuous_subtype_val
  have hTo : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨O,hO,hxO,hcase⟩ := hlocal x x.property
    have heq : frontier A ∩ O = S ∩ O := by
      rcases hcase with h | h
      · exact h
      · have hh : x.val ∈ frontier A ∩ O := ⟨hx,hxO⟩
        rw [h] at hh
        exact False.elim hh
    apply Filter.mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds hxO)
    intro y hy
    have hh : y.val ∈ frontier A ∩ O := heq.symm ▸ ⟨hDS y.property,hy⟩
    exact hh.1
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD
  rcases isClopen_iff.mp (show IsClopen T from ⟨hTc,hTo⟩) with he | he
  · right
    apply disjoint_left.mpr
    intro x hx hxf
    have hh : (⟨x,hx⟩ : D) ∈ T := hxf
    rw [he] at hh
    exact hh
  · left
    intro x hx
    have hh : (⟨x,hx⟩ : D) ∈ T := he.symm ▸ mem_univ _
    exact hh
end MCWDClassification
