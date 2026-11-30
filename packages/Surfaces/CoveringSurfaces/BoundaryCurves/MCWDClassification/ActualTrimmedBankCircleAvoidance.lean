module
public import MCWDClassification.ActualBankCompactTailAvoidance
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

/-- The ENTIRE actual retained bank after its chosen vertex-circle cut
lies outside the closed vertex disk, and meets the circle only at that
original endpoint. The compact far tail and transverse near bracket are
both controlled from the original axis data; no tail-avoidance premise. -/
theorem actual_bank_trimmed_tail_circle_intersection
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a u c b : ℝ} (hd : d ≠ 0) (hau : a < u) (huc : u < c) (hcb : c ≤ b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    (hpos : ∀ t ∈ Icc u c,0 < deriv
      (fun v => ‖inverseAxisBank e d 0 v-inverseAxisBank e d 0 a‖^2) t) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∀ η₀ : ℝ,0 < η₀ → ∀ τ : ℝ → ℝ,
      (∀ h : ℝ,|h| ≤ η₀ → τ h ∈ Icc u c ∧
        inverseAxisBank e d h (τ h) ∈ sphere (inverseAxisBank e d 0 a) ρ) →
      ∃ η : ℝ,0 < η ∧ η ≤ η₀ ∧ ∀ h : ℝ,|h| ≤ η →
        (∀ t ∈ Ioc (τ h) b,inverseAxisBank e d h t ∉ closedBall (inverseAxisBank e d 0 a) ρ) ∧
        (inverseAxisBank e d h '' Icc (τ h) b) ∩ sphere (inverseAxisBank e d 0 a) ρ =
          {inverseAxisBank e d h (τ h)} := by
  obtain ⟨R,ηt,hR,hηt,htail⟩ := actual_axis_bank_compact_tail_avoids_vertex_discs
    e hei hd (hau.trans huc) hcb htarget
  refine ⟨R,hR,?_⟩
  intro ρ hρ η₀ hη₀ τ hτ
  have htargetuc (t : ℝ) (ht : t ∈ Icc u c) : inverseAxisOffsetCoord d 0 t ∈ e.target :=
    htarget t ⟨hau.le.trans ht.1,ht.2.trans hcb⟩
  obtain ⟨ηs,hηs,hηs₀,hside⟩ := actual_bank_circle_selector_derived_sides
    e hei hd hρ.1 hη₀ (inverseAxisBank e d 0 a) htargetuc hpos τ hτ
  refine ⟨min ηs ηt,lt_min hηs hηt,(min_le_left _ _).trans hηs₀,?_⟩
  intro h hh
  have hhs := hh.trans (min_le_left ηs ηt)
  have hht := hh.trans (min_le_right ηs ηt)
  have ht := hτ h (hhs.trans hηs₀)
  have hout (t : ℝ) (htt : t ∈ Ioc (τ h) b) :
      inverseAxisBank e d h t ∉ closedBall (inverseAxisBank e d 0 a) ρ := by
    by_cases htc : t ≤ c
    · exact ((hside h hhs).1 t ⟨ht.1.1.trans htt.1.le,htc⟩).2.2.mpr htt.1
    · have hfar := (htail h hht).1 t ⟨(lt_of_not_ge htc).le,htt.2⟩
      rw [mem_closedBall,dist_eq_norm,not_le]
      exact hρ.2.trans hfar
  refine ⟨hout,?_⟩
  ext z
  constructor
  · rintro ⟨⟨t,htt,rfl⟩,hzsphere⟩
    have heq : t = τ h := by
      by_contra hne
      have hlt : τ h < t := lt_of_le_of_ne htt.1 (Ne.symm hne)
      exact hout t ⟨hlt,htt.2⟩ (sphere_subset_closedBall hzsphere)
    simp only [heq,mem_singleton_iff]
  · intro hz
    rw [mem_singleton_iff] at hz
    subst z
    exact ⟨⟨τ h,⟨le_rfl,ht.1.2.trans hcb⟩,rfl⟩,ht.2⟩
end MCWDClassification
