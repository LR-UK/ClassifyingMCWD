module
public import MCWDClassification.IdealEndpointPreservation

@[expose] public section
open Set Metric Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The open real diameter, as a subset of the open unit disc. -/
def discRealDiameter : Set unitDisc :=
  {z | ∃ t ∈ Ioo (-1 : ℝ) 1, (z : ℂ) = (t : ℂ)}

/-- The underlying complex set is precisely the embedded real open interval. -/
theorem discRealDiameter_image :
    (fun z : ClosedDisc => (z : ℂ)) '' (discIntoClosedDisc '' discRealDiameter) =
      Complex.ofReal '' Ioo (-1 : ℝ) 1 := by
  ext w
  constructor
  · rintro ⟨_, ⟨z, ⟨t, ht, hz⟩, rfl⟩, rfl⟩
    exact ⟨t, ht, hz.symm⟩
  · rintro ⟨t, ht, rfl⟩
    have hm : (t : ℂ) ∈ unitDisc := by
      change (t : ℂ) ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff]
      simpa using (abs_lt.mpr ht)
    exact ⟨discIntoClosedDisc ⟨t, hm⟩, ⟨⟨t, hm⟩, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩

/-- Closing the real diameter adds just the two real endpoints. -/
theorem closure_complex_real_interval :
    closure (Complex.ofReal '' Ioo (-1 : ℝ) 1) = Complex.ofReal '' Icc (-1 : ℝ) 1 := by
  apply Subset.antisymm
  · apply closure_minimal (image_mono Ioo_subset_Icc_self)
    exact (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  · have h := image_closure_subset_closure_image Complex.continuous_ofReal
      (s := Ioo (-1 : ℝ) 1)
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at h
    exact h

/-- The real diameter has exactly the ideal endpoints -1 and 1. -/
theorem discRealDiameter_idealEndpoints : discIdealEndpoints discRealDiameter =
    {(⟨-1, by norm_num⟩ : ClosedDisc), ⟨1, by norm_num⟩} := by
  have hcl : closure (discIntoClosedDisc '' discRealDiameter) =
      (fun z : ClosedDisc => (z : ℂ)) ⁻¹' (Complex.ofReal '' Icc (-1 : ℝ) 1) := by
    rw [Topology.IsInducing.closure_eq_preimage_closure_image Topology.IsInducing.subtypeVal,
      discRealDiameter_image, closure_complex_real_interval]
  ext z
  rw [discIdealEndpoints, mem_inter_iff, hcl]
  constructor
  · rintro ⟨⟨t, ht, hz⟩, hn⟩
    have habs : |t| = 1 := by simpa [← hz] using hn
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with h | h
    · right
      apply Subtype.ext
      simpa [h] using hz.symm
    · left
      apply Subtype.ext
      simpa [h] using hz.symm
  · rintro (rfl | rfl) <;> constructor
    · exact ⟨-1, by norm_num, by norm_num⟩
    · norm_num
    · exact ⟨1, by norm_num, by norm_num⟩
    · norm_num

end MCWDClassification
