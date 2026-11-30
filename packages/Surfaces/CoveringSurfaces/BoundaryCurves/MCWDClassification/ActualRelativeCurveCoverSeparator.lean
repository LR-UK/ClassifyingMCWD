module
public import MCWDClassification.FiniteActualRelativeCurveAssembly
@[expose] public section
noncomputable section
open Set
namespace MCWDClassification
/-- Exact coverage of the relative frontier DERIVES the separator premise;
no separator or no-crossing condition is assumed. -/
theorem actual_relative_curve_cover_separator
    {Ω B : Set ℂ} (hB : IsOpen B) {ι : Type*} (c : ι → ActualRelativeCurve Ω)
    (hcover : (⋃ i,(c i).relativeCarrier) = frontier B ∩ Ω) :
    Ω \ (⋃ i,(c i).relativeCarrier) ⊆ B ∪ (Ω \ closure B) := by
  intro y hy
  by_cases hyB : y ∈ B
  · exact Or.inl hyB
  · right
    refine ⟨hy.1,?_⟩
    intro hycl
    apply hy.2
    rw [hcover]
    exact ⟨⟨hycl,fun hi => hyB (hB.interior_eq ▸ hi)⟩,hy.1⟩
end MCWDClassification
