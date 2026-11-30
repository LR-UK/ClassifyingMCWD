module
public import MCWDClassification.RealDiameterEndpoints

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Ideal endpoints transform by the actual closed-disc extension. -/
theorem discIdealEndpoints_image (e : DiscAut) (S : Set unitDisc) :
    discIdealEndpoints (e.val '' S) = discAutClosedSelfMap e '' discIdealEndpoints S := by
  apply Subset.antisymm
  · intro z hz
    have hi : MapsTo e⁻¹.val (e.val '' S) S := by
      rintro _ ⟨w, hw, rfl⟩
      change e.val.symm (e.val w) ∈ S
      simpa using hw
    have hz' := discAut_mapsTo_idealEndpoints e⁻¹ (e.val '' S) S hi hz
    refine ⟨discAutClosedSelfMap e⁻¹ z, hz', ?_⟩
    exact (discAutClosedHomeomorph e).apply_symm_apply z
  · rintro _ ⟨z, hz, rfl⟩
    exact discAut_mapsTo_idealEndpoints e S (e.val '' S)
      (fun _ hw => ⟨_, hw, rfl⟩) hz

/-- Every automorphic image of the real diameter has the corresponding two
boundary endpoints. No classification of arbitrary metric geodesics is assumed. -/
theorem diameter_image_idealEndpoints (e : DiscAut) :
    discIdealEndpoints (e.val '' discRealDiameter) =
      {discAutClosedSelfMap e (⟨-1, by norm_num⟩ : ClosedDisc),
       discAutClosedSelfMap e (⟨1, by norm_num⟩ : ClosedDisc)} := by
  rw [discIdealEndpoints_image, discRealDiameter_idealEndpoints]
  simp

end MCWDClassification
