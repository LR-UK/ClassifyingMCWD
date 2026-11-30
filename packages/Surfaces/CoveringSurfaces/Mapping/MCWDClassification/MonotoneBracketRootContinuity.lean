module
public import MCWDClassification.AnalyticBankRadialTransversality
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

/-- Roots in a fixed compact strictly monotone bracket vary continuously at
zero whenever the defining functions do. Used only AFTER actual bank roots
have been derived by transversality and the intermediate value theorem. -/
theorem strictMonoOn_bracket_root_continuousAt
    (F : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) {a b c η : ℝ} (hη : 0 < η)
    (hc : ∀ t ∈ Icc a b,ContinuousAt (fun h => F h t) 0)
    (hm : ∀ h,|h| ≤ η → StrictMonoOn (F h) (Icc a b))
    (hr : ∀ h,|h| ≤ η → τ h ∈ Icc a b ∧ F h (τ h) = c) :
    ContinuousAt τ 0 := by
  have hzero : |(0 : ℝ)| ≤ η := by simpa using hη.le
  have hτ₀ := (hr 0 hzero).1
  have heq₀ := (hr 0 hzero).2
  have hev : ∀ᶠ h : ℝ in 𝓝 0,|h| ≤ η := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with h hh
    exact (show |h| < η by simpa only [mem_ball,Real.dist_eq,sub_zero] using hh).le
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases hla : l < a
    · filter_upwards [hev] with h hh
      exact hla.trans_le (hr h hh).1.1
    · have hli : l ∈ Icc a b := ⟨le_of_not_gt hla,hl.le.trans hτ₀.2⟩
      have hFl : F 0 l < c := by
        rw [← heq₀]
        exact hm 0 hzero hli hτ₀ hl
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
      have hFu : c < F 0 u := by
        rw [← heq₀]
        exact hm 0 hzero hτ₀ hui hu
      have hevu := continuousAt_const.eventually_lt (hc u hui) hFu
      filter_upwards [hev,hevu] with h hh hlt
      by_contra hn
      have hle := (hm h hh).monotoneOn hui (hr h hh).1 (le_of_not_gt hn)
      rw [(hr h hh).2] at hle
      exact (not_lt_of_ge hle) hlt
end MCWDClassification
