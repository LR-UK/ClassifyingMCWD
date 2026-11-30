module
public import MCWDClassification.ClosedDiscAmbientNormalization

@[expose] public section
open Set Metric
namespace MCWDClassification

/-- Closed topological discs include their full boundary and are the
closures of their interiors. This follows from the checked ambient disc
normalisation, with no boundary differentiability hypothesis. -/
theorem IsClosedTopologicalDisc.closure_interior {A : Set ℂ}
    (hA : IsClosedTopologicalDisc A) : closure (interior A) = A := by
  obtain ⟨F, hF⟩ := hA.exists_ambient_normalization
  have hp : F ⁻¹' closedBall (0 : ℂ) 1 = A := by rw [← hF, F.preimage_image]
  rw [← hp, ← F.preimage_interior, ← F.preimage_closure,
    interior_closedBall, closure_ball (x := (0 : ℂ)) (r := 1) (by norm_num)]; norm_num

/-- The same regular-closed fact in the complementary form used at
deleted holes. -/
theorem IsClosedTopologicalDisc.interior_compl_interior {A : Set ℂ}
    (hA : IsClosedTopologicalDisc A) : interior (interior A)ᶜ = Aᶜ := by
  rw [interior_compl, hA.closure_interior]

end MCWDClassification
