module
public import MCWDClassification.Prop52RetainedStripComparison

@[expose] public section
open Set Function Filter Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A positive affine image of an open bounded interval with lower
endpoint0 has exactly one of the two endpoint orientations. Positivity and
approach to0 determine the intercept; they are not a normalisation assumption. -/
theorem prop52_positive_affine_interval_polarity (L α β : ℝ) (hL : 0 < L)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) L, 0 < α * t + β)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) L, α * t + β < ε) :
    (0 < α ∧ β = 0) ∨ (α < 0 ∧ β = -α * L) := by
  have hclosed : IsClosed {t : ℝ | 0 ≤ α * t + β} :=
    isClosed_le continuous_const ((continuous_const.mul continuous_id).add continuous_const)
  have hsub : closure (Ioo (0 : ℝ) L) ⊆ {t : ℝ | 0 ≤ α * t + β} :=
    closure_minimal (fun t ht => (hpos t ht).le) hclosed
  have hzero : 0 ≤ β := by
    have h := hsub (show (0 : ℝ) ∈ closure (Ioo (0 : ℝ) L) by
      rw [closure_Ioo hL.ne]; exact left_mem_Icc.mpr hL.le)
    simpa only [mem_ofPred_eq, mul_zero, zero_add] using h
  have htop : 0 ≤ α * L + β := by
    exact hsub (by rw [closure_Ioo hL.ne]; exact right_mem_Icc.mpr hL.le)
  have hαne : α ≠ 0 := by
    intro hα
    have hβ : 0 < β := by
      have h := hpos (L / 2) (by constructor <;> linarith)
      simpa only [hα, zero_mul, zero_add] using h
    obtain ⟨t, ht, h⟩ := hsmall (β / 2) (half_pos hβ)
    rw [hα, zero_mul, zero_add] at h
    linarith
  rcases lt_or_gt_of_ne hαne with hα | hα
  · right
    refine ⟨hα, ?_⟩
    have hupper : α * L + β ≤ 0 := by
      by_contra hn
      have hp : 0 < α * L + β := lt_of_not_ge hn
      obtain ⟨t, ht, hsmallt⟩ := hsmall ((α * L + β) / 2) (half_pos hp)
      have hmul : α * L < α * t := mul_lt_mul_of_neg_left ht.2 hα
      linarith
    linarith
  · left
    refine ⟨hα, ?_⟩
    have hupper : β ≤ 0 := by
      by_contra hn
      have hp : 0 < β := lt_of_not_ge hn
      obtain ⟨t, ht, hsmallt⟩ := hsmall (β / 2) (half_pos hp)
      have hmul : 0 < α * t := mul_pos hα ht.1
      linarith
    exact le_antisymm hupper hzero

end MCWDClassification
