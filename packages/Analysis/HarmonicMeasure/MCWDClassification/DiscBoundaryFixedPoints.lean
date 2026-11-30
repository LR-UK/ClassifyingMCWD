module
public import MCWDClassification.DiscAutomorphismClosedAction

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Boundary fixed points, using the checked continuous closed-disc action. -/
def discBoundaryFixedPoints (e : DiscAut) : Set ClosedDisc :=
  {z | ‖(z : ℂ)‖ = 1 ∧ discAutClosedSelfMap e z = z}

/-- Commuting automorphisms preserve boundary fixed points. -/
theorem mapsTo_discBoundaryFixedPoints_of_commute (e f : DiscAut) (h : Commute e f) :
    MapsTo (discAutClosedSelfMap f) (discBoundaryFixedPoints e) (discBoundaryFixedPoints e) := by
  intro z hz
  refine ⟨discAutClosedMap_norm_eq_one f z hz.1, ?_⟩
  calc
    discAutClosedSelfMap e (discAutClosedSelfMap f z) = discAutClosedSelfMap (e * f) z :=
      (discAutClosedSelfMap_mul e f z).symm
    _ = discAutClosedSelfMap (f * e) z := by rw [h.eq]
    _ = discAutClosedSelfMap f (discAutClosedSelfMap e z) := discAutClosedSelfMap_mul f e z
    _ = discAutClosedSelfMap f z := by rw [hz.2]

/-- Invariance is equality, since the inverse also commutes. This does not
assert that the fixed-point sets of the two automorphisms are equal. -/
theorem image_discBoundaryFixedPoints_of_commute (e f : DiscAut) (h : Commute e f) :
    discAutClosedSelfMap f '' discBoundaryFixedPoints e = discBoundaryFixedPoints e := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact mapsTo_discBoundaryFixedPoints_of_commute e f h hz
  · intro z hz
    refine ⟨discAutClosedSelfMap f⁻¹ z,
      mapsTo_discBoundaryFixedPoints_of_commute e f⁻¹ (Commute.inv_right_iff.mpr h) hz, ?_⟩
    rw [← discAutClosedSelfMap_mul, mul_inv_cancel, discAutClosedSelfMap_one]

end MCWDClassification
