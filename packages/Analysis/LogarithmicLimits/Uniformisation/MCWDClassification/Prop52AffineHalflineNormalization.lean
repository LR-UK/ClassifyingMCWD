module
public import MCWDClassification.Prop52RetainedHarmonicNormalization

@[expose] public section
open Set Function Filter Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Positivity on the full half-line and approach to the actual lower
endpoint0 force the affine half-plane height factor to be positive and
its intercept to vanish. -/
theorem prop52_positive_affine_halfline_normalization (α β : ℝ)
    (hpos : ∀ t : ℝ, 0 < t → 0 < α * t + β)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ α * t + β < ε) :
    0 < α ∧ β = 0 := by
  have hclosed : IsClosed {t : ℝ | 0 ≤ α * t + β} :=
    isClosed_le continuous_const ((continuous_const.mul continuous_id).add continuous_const)
  have hsub : closure (Ioi (0 : ℝ)) ⊆ {t : ℝ | 0 ≤ α * t + β} :=
    closure_minimal (fun t ht => (hpos t ht).le) hclosed
  have hβ : 0 ≤ β := by
    have h := hsub (show (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) by rw [closure_Ioi]; exact le_rfl)
    simpa only [mem_ofPred_eq, mul_zero, zero_add] using h
  have hαne : α ≠ 0 := by
    intro hα
    have hβpos : 0 < β := by simpa only [hα, zero_mul, zero_add] using hpos 1 zero_lt_one
    obtain ⟨t, ht, he⟩ := hsmall (β / 2) (half_pos hβpos)
    rw [hα, zero_mul, zero_add] at he
    linarith
  have hαpos : 0 < α := by
    by_contra hn
    have hαneg : α < 0 := lt_of_le_of_ne (le_of_not_gt hn) hαne
    let t : ℝ := (|β| + 1) / (-α)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hαneg)
    have he : α * t = -(|β| + 1) := by
      dsimp [t]
      field_simp [hαne]
    have hp := hpos t ht
    rw [he] at hp
    linarith [le_abs_self β]
  have hβupper : β ≤ 0 := by
    by_contra hn
    have hβpos : 0 < β := lt_of_not_ge hn
    obtain ⟨t, ht, he⟩ := hsmall (β / 2) (half_pos hβpos)
    have hprod : 0 < α * t := mul_pos hαpos ht
    linarith
  exact ⟨hαpos, le_antisymm hβupper hβ⟩

end MCWDClassification
