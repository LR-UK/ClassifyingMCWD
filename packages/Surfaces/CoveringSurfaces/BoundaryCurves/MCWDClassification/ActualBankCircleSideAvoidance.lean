module
public import MCWDClassification.AnalyticBankCircleCoherentSelectors
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

/-- A strict squared-radius crossing determines the exact physical disk
side of EVERY point in the retained bracket. -/
theorem strict_radial_circle_crossing_sides
    (γ : ℝ → ℂ) (p : ℂ) {a b t ρ : ℝ} (hρ : 0 < ρ)
    (hm : StrictMonoOn (fun u => ‖γ u-p‖^2) (Icc a b))
    (ht : t ∈ Icc a b) (hs : γ t ∈ sphere p ρ) :
    ∀ u ∈ Icc a b,(γ u ∈ ball p ρ ↔ u < t) ∧
      (γ u ∈ sphere p ρ ↔ u = t) ∧ (γ u ∉ closedBall p ρ ↔ t < u) := by
  have hn : ‖γ t-p‖ = ρ := by simpa only [mem_sphere,dist_eq_norm] using hs
  intro u hu
  have hlt : ‖γ u-p‖^2 < ρ^2 ↔ u < t := by simpa only [hn] using hm.lt_iff_lt hu ht
  have hgt : ρ^2 < ‖γ u-p‖^2 ↔ t < u := by simpa only [hn] using hm.lt_iff_lt ht hu
  have heq : ‖γ u-p‖ = ρ ↔ u = t := by
    constructor
    · intro hh
      apply hm.injOn hu ht
      change ‖γ u-p‖^2 = ‖γ t-p‖^2
      rw [hh,hn]
    · intro hh
      simpa only [hh] using hn
  refine ⟨?_,by simpa only [mem_sphere,dist_eq_norm] using heq,?_⟩
  · simpa only [mem_ball,dist_eq_norm] using ((sq_lt_sq₀ (norm_nonneg _) hρ.le).symm.trans hlt)
  · simpa only [mem_closedBall,dist_eq_norm,not_le] using ((sq_lt_sq₀ hρ.le (norm_nonneg _)).symm.trans hgt)

/-- Shrinking ONLY the common signed offset window derives exact disk-side
placement for the SAME already chosen circle selector. Positive radial
velocity is propagated from the actual original axis; no bank-side or
bank/circle-disjointness conclusion is an input. -/
theorem actual_bank_circle_selector_derived_sides
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b ρ η₀ : ℝ} (hd : d ≠ 0) (hρ : 0 < ρ) (hη₀ : 0 < η₀) (p : ℂ)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    (hpos : ∀ t ∈ Icc a b,0 < deriv (fun u => ‖inverseAxisBank e d 0 u-p‖^2) t)
    (τ : ℝ → ℝ)
    (hτ : ∀ h : ℝ,|h| ≤ η₀ → τ h ∈ Icc a b ∧ inverseAxisBank e d h (τ h) ∈ sphere p ρ) :
    ∃ η : ℝ,0 < η ∧ η ≤ η₀ ∧ ∀ h : ℝ,|h| ≤ η →
      (∀ u ∈ Icc a b,(inverseAxisBank e d h u ∈ ball p ρ ↔ u < τ h) ∧
        (inverseAxisBank e d h u ∈ sphere p ρ ↔ u = τ h) ∧
        (inverseAxisBank e d h u ∉ closedBall p ρ ↔ τ h < u)) ∧
      Disjoint (inverseAxisBank e d h '' Ico a (τ h)) (sphere p ρ) ∧
      Disjoint (inverseAxisBank e d h '' Ioc (τ h) b) (sphere p ρ) := by
  obtain ⟨η₁,hη₁,hmono⟩ := inverse_axis_banks_uniform_radial_transversality e hei hd p htarget hpos
  refine ⟨min η₀ η₁,lt_min hη₀ hη₁,min_le_left _ _,?_⟩
  intro h hh
  have hh₀ := hh.trans (min_le_left η₀ η₁)
  have hh₁ := hh.trans (min_le_right η₀ η₁)
  have ht := hτ h hh₀
  have hside := strict_radial_circle_crossing_sides (inverseAxisBank e d h) p hρ (hmono h hh₁).2 ht.1 ht.2
  refine ⟨hside,?_,?_⟩
  · apply disjoint_left.mpr
    rintro z ⟨u,hu,rfl⟩ hus
    have huI : u ∈ Icc a b := ⟨hu.1,hu.2.le.trans ht.1.2⟩
    exact hu.2.ne ((hside u huI).2.1.mp hus)
  · apply disjoint_left.mpr
    rintro z ⟨u,hu,rfl⟩ hus
    have huI : u ∈ Icc a b := ⟨ht.1.1.trans hu.1.le,hu.2⟩
    exact hu.1.ne' ((hside u huI).2.1.mp hus)
end MCWDClassification
