module
public import MCWDClassification.FiniteCompactBankSeparation
@[expose] public section
noncomputable section
open Set Metric
namespace MCWDClassification
/-- A finite family of genuine small-radius/then-small-width constructions
has common positive windows, without changing any family member. -/
theorem finite_nested_positive_windows {ι : Type*} [Fintype ι]
    (P : ι → ℝ → ℝ → Prop)
    (hP : ∀ i,∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧
      ∀ h ∈ Ioc 0 η,P i ρ h) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧
      ∀ h ∈ Ioc 0 η,∀ i,P i ρ h := by
  classical
  choose R hR hsmall using hP
  obtain ⟨r,hr,hrle⟩ := finite_positive_family_common_lower_bound R hR
  refine ⟨r,hr,?_⟩
  intro ρ hρ
  have hex (i : ι) := hsmall i ρ ⟨hρ.1,hρ.2.trans_le (hrle i)⟩
  choose η hη hwidth using hex
  obtain ⟨w,hw,hwle⟩ := finite_positive_family_common_lower_bound η hη
  exact ⟨w,hw,fun h hh i => hwidth i h ⟨hh.1,hh.2.trans (hwle i)⟩⟩
end MCWDClassification
