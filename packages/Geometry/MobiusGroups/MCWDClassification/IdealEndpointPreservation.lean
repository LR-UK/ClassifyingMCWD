module
public import MCWDClassification.ElementaryDiscData

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Boundary accumulation points of a subset of the open disc, computed in
its actual closed-disc compactification. -/
def discIdealEndpoints (S : Set unitDisc) : Set ClosedDisc :=
  closure (discIntoClosedDisc '' S) ∩ {z | ‖(z : ℂ)‖ = 1}

/-- A disc automorphism carrying a subset into another also carries their
boundary accumulation points into one another. -/
theorem discAut_mapsTo_idealEndpoints (e : DiscAut) (S T : Set unitDisc)
    (h : MapsTo e.val S T) :
    MapsTo (discAutClosedSelfMap e) (discIdealEndpoints S) (discIdealEndpoints T) := by
  have himage : MapsTo (discAutClosedSelfMap e)
      (discIntoClosedDisc '' S) (discIntoClosedDisc '' T) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [discAutClosedSelfMap_agrees]
    exact ⟨e.val z, h hz, rfl⟩
  intro z hz
  refine ⟨himage.closure (discAutClosedSelfMap e).continuous hz.1, ?_⟩
  exact discAutClosedMap_norm_eq_one e z hz.2

/-- A preserved subset with exactly two ideal endpoints yields the preserved
boundary pair required by the elementary-group argument. -/
theorem preserved_set_two_idealEndpoints (H : Subgroup DiscAut) (S : Set unitDisc)
    (a b : Circle)
    (hends : discIdealEndpoints S =
      {(⟨a, by simp⟩ : ClosedDisc), ⟨b, by simp⟩})
    (hS : ∀ e : H, MapsTo e.val.val S S) :
    ∀ e : H, MapsTo (discAutClosedSelfMap e.val)
      {(⟨a, by simp⟩ : ClosedDisc), ⟨b, by simp⟩}
      {(⟨a, by simp⟩ : ClosedDisc), ⟨b, by simp⟩} := by
  intro e
  rw [← hends]
  exact discAut_mapsTo_idealEndpoints e.val S S (hS e)

/-- This topological part of the geodesic bridge uses only the two-endpoint
property; no unproved metric classification of geodesics is built into it. -/
theorem elementaryData_of_preserved_set_two_idealEndpoints
    (H : Subgroup DiscAut) (S : Set unitDisc) (a b : Circle) (hab : a ≠ b)
    (hends : discIdealEndpoints S =
      {(⟨a, by simp⟩ : ClosedDisc), ⟨b, by simp⟩})
    (hS : ∀ e : H, MapsTo e.val.val S S) : DiscElementaryData H := by
  exact Or.inr (Or.inr ⟨a, b, hab, preserved_set_two_idealEndpoints H S a b hends hS⟩)

end MCWDClassification
