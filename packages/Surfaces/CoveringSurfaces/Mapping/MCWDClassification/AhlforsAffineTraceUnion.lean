module
public import MCWDClassification.AhlforsAffineBallTrace

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace MCWDClassification

/-- Monotonicity retains the ORIGINAL affine speed integral and parameter set. -/
theorem affineSphericalTrace_mono (x v : ℂ) (J : Set ℝ) {S T : Set ℂ} (h : S ⊆ T) :
    affineSphericalTrace x v J S ≤ affineSphericalTrace x v J T := by
  apply lintegral_mono_set
  exact fun t ht => ⟨ht.1,h ht.2⟩

/-- Existing integral subadditivity on the actual affine parameter preimages. -/
theorem affineSphericalTrace_iUnion_le {I : Type*} [Fintype I]
    (x v : ℂ) (J : Set ℝ) (S : I → Set ℂ) :
    affineSphericalTrace x v J (⋃ i,S i) ≤ ∑ i,affineSphericalTrace x v J (S i) := by
  unfold affineSphericalTrace
  have heq : J ∩ {t : ℝ | x+t • v ∈ ⋃ i,S i} = ⋃ i,J ∩ {t : ℝ | x+t • v ∈ S i} := by
    ext t
    simp only [mem_inter_iff,mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨ht,i,hi⟩; exact ⟨i,ht,hi⟩
    · rintro ⟨i,ht,hi⟩; exact ⟨ht,i,hi⟩
  rw [heq]
  simpa only [tsum_fintype] using
    (lintegral_iUnion_le (fun i => J ∩ {t : ℝ | x+t • v ∈ S i})
      (fun t => ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((x+u • v : ℂ) : OnePoint ℂ)) t‖ₑ))

end MCWDClassification
