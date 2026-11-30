module
public import MCWDClassification.RealCurveRootConstruction

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A continuous root of a real curve can be chosen to have a prescribed
value at a specified time, provided that value has the required power. -/
theorem exists_continuous_root_real_curve_at
    (g : C(ℝ, ℂ)) (n : ℕ) (hn : n ≠ 0) (t₀ : ℝ) (a : ℂ)
    (ha : a ^ n = g t₀) :
    ∃ h : C(ℝ, ℂ), (∀ t, h t ^ n = g t) ∧ h t₀ = a := by
  obtain ⟨h, hh⟩ := exists_continuous_root_real_curve g n hn
  by_cases hz : h t₀ = 0
  · have hg0 : g t₀ = 0 := by rw [← hh t₀, hz, zero_pow hn]
    have ha0 : a = 0 := eq_zero_of_pow_eq_zero (ha.trans hg0)
    exact ⟨h, hh, hz.trans ha0.symm⟩
  · let k : C(ℝ, ℂ) := ⟨fun t => (a / h t₀) * h t, by fun_prop⟩
    have hg0 : g t₀ ≠ 0 := by rw [← hh t₀]; exact pow_ne_zero n hz
    refine ⟨k, ?_, ?_⟩
    · intro t
      change ((a / h t₀) * h t) ^ n = g t
      rw [mul_pow, div_pow, ha, hh t₀, hh t, div_self hg0, one_mul]
    · change (a / h t₀) * h t₀ = a
      exact div_mul_cancel₀ a hz

end MCWDClassification
