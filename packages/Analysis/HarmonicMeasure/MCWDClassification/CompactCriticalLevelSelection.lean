module
public import FunctionTheory.Analytic.CompactCriticalPoints
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- On a compact coordinate region, only finitely many scalar levels
contain images of critical points of a locally nonconstant holomorphic map. -/
theorem finite_compact_critical_coordinate_values
    (f : ℂ → ℂ) (v : ℂ → ℝ) (K : Set ℂ) (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K)
    (hnc : ∀ a ∈ K, ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ((v ∘ f) '' {a ∈ K | deriv f a = 0}).Finite :=
  (FunctionTheory.finite_critical_points_of_locally_nonconstant hK hf hnc).image (v ∘ f)

/-- Choose a scalar level in any prescribed nonempty interval that avoids
all critical images arising from the compact coordinate region. -/
theorem exists_level_avoiding_compact_critical_values
    (f : ℂ → ℂ) (v : ℂ → ℝ) (K : Set ℂ) (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K)
    (hnc : ∀ a ∈ K, ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (l r : ℝ) (hlr : l < r) :
    ∃ c ∈ Ioo l r, ∀ a ∈ K, v (f a) = c → deriv f a ≠ 0 := by
  obtain ⟨c, hc, hnot⟩ := (Ioo_infinite hlr).exists_notMem_finite
    (finite_compact_critical_coordinate_values f v K hK hf hnc)
  refine ⟨c, hc, ?_⟩
  intro a ha heq hd
  exact hnot ⟨a, ⟨ha, hd⟩, heq⟩

/-- Choose lower and upper boundary levels around a prescribed scalar
range, with both levels avoiding the compact set of critical images. -/
theorem exists_two_levels_avoiding_compact_critical_values
    (f : ℂ → ℂ) (v : ℂ → ℝ) (K : Set ℂ) (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K)
    (hnc : ∀ a ∈ K, ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (l a b r : ℝ) (hla : l < a) (hab : a ≤ b) (hbr : b < r) :
    ∃ c d : ℝ, l < c ∧ c < a ∧ b < d ∧ d < r ∧ c < d ∧
      ∀ z ∈ K, (v (f z) = c ∨ v (f z) = d) → deriv f z ≠ 0 := by
  obtain ⟨c, hc, hcreg⟩ := exists_level_avoiding_compact_critical_values f v K hK hf hnc l a hla
  obtain ⟨d, hd, hdreg⟩ := exists_level_avoiding_compact_critical_values f v K hK hf hnc b r hbr
  refine ⟨c, d, hc.1, hc.2, hd.1, hd.2, lt_trans (lt_of_lt_of_le hc.2 hab) hd.1, ?_⟩
  intro z hz heq
  rcases heq with heq | heq
  · exact hcreg z hz heq
  · exact hdreg z hz heq

end MCWDClassification
