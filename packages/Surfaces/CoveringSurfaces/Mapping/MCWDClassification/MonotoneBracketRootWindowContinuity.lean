module
public import MCWDClassification.MonotoneBracketRootContinuity
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

/-- The same monotone-root squeezing proof works at EVERY point of an open
parameter window, retaining the original root selector. -/
theorem strictMonoOn_bracket_root_continuousAt_in_open
    (F : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) {a b c h₀ : ℝ} {H : Set ℝ}
    (hH : IsOpen H) (hh₀ : h₀ ∈ H)
    (hc : ∀ t ∈ Icc a b,ContinuousAt (fun h => F h t) h₀)
    (hm : ∀ h ∈ H,StrictMonoOn (F h) (Icc a b))
    (hr : ∀ h ∈ H,τ h ∈ Icc a b ∧ F h (τ h) = c) :
    ContinuousAt τ h₀ := by
  have hτ₀ := (hr h₀ hh₀).1
  have heq₀ := (hr h₀ hh₀).2
  have hev : ∀ᶠ h in 𝓝 h₀,h ∈ H := hH.mem_nhds hh₀
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases hla : l < a
    · filter_upwards [hev] with h hh
      exact hla.trans_le (hr h hh).1.1
    · have hli : l ∈ Icc a b := ⟨le_of_not_gt hla,hl.le.trans hτ₀.2⟩
      have hFl : F h₀ l < c := by
        rw [← heq₀]
        exact hm h₀ hh₀ hli hτ₀ hl
      have hevl := (hc l hli).eventually_lt continuousAt_const hFl
      filter_upwards [hev,hevl] with h hh hlt
      by_contra hn
      have hle := (hm h hh).monotoneOn (hr h hh).1 hli (le_of_not_gt hn)
      rw [(hr h hh).2] at hle
      exact (not_lt_of_ge hle) hlt
  · intro u hu
    by_cases hbu : b < u
    · filter_upwards [hev] with h hh
      exact (hr h hh).1.2.trans_lt hbu
    · have hui : u ∈ Icc a b := ⟨hτ₀.1.trans hu.le,le_of_not_gt hbu⟩
      have hFu : c < F h₀ u := by
        rw [← heq₀]
        exact hm h₀ hh₀ hτ₀ hui hu
      have hevu := continuousAt_const.eventually_lt (hc u hui) hFu
      filter_upwards [hev,hevu] with h hh hlt
      by_contra hn
      have hle := (hm h hh).monotoneOn hui (hr h hh).1 (le_of_not_gt hn)
      rw [(hr h hh).2] at hle
      exact (not_lt_of_ge hle) hlt
end MCWDClassification
