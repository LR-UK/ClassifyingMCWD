module
public import MCWDClassification.AnalyticFibreMultiplicityMonotonicity
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
attribute [local instance] Classical.propDecidable
/-- An actual injective holomorphic branch contributes exactly its occupied
image indicator to analytic weighted valence. This is proved from the actual
fibre, not supplied as a local sheet-count certificate. -/
theorem fibreMultiplicity_eq_indicator_of_injective_source {f : ℂ → ℂ} {U S : Set ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hi : InjOn f U) (hSU : S ⊆ U) (y : ℂ) :
    fibreMultiplicity f S y = if y ∈ f '' S then 1 else 0 := by
  classical
  have hss : (S ∩ f ⁻¹' {y}).Subsingleton := by
    intro z hz w hw
    exact hi (hSU hz.1) (hSU hw.1) (hz.2.trans hw.2.symm)
  rw [fibreMultiplicity_eq_encard_of_deriv_ne_zero hss.finite (hf.mono hSU)
    (fun z hz => TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn hU hi (hSU hz.1))]
  split_ifs with hy
  · obtain ⟨z,hz,hzy⟩ := hy
    have heq : S ∩ f ⁻¹' {y} = {z} := by
      ext w
      constructor
      · intro hw; exact hss hw ⟨hz,hzy⟩
      · intro hw; exact mem_singleton_iff.mp hw ▸ ⟨hz,hzy⟩
    simp [heq]
  · have heq : S ∩ f ⁻¹' {y} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hy ⟨z,hz.1,hz.2⟩
    simp [heq]
end MCWDClassification

