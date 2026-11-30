module
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section
namespace MCWDClassification

/-- A real interval wider than a positive translation step contains a
representative of every integer-translation class. Strict margins avoid
placing the representative on the boundary of the open rectangle. -/
theorem exists_int_shift_mem_open_interval_of_pos
    (x a b t : ℝ) (ht : 0 < t) (hw : t < b - a) :
    ∃ n : ℤ, a < x - (n : ℝ) * t ∧ x - (n : ℝ) * t < b := by
  let c := (a + b - t) / 2
  let n : ℤ := ⌊(x - c) / t⌋
  have hlow : (n : ℝ) * t ≤ x - c :=
    (le_div_iff₀ ht).mp (Int.floor_le ((x - c) / t))
  have hhigh : x - c < ((n : ℝ) + 1) * t :=
    (div_lt_iff₀ ht).mp (Int.lt_floor_add_one ((x - c) / t))
  refine ⟨n, ?_, ?_⟩ <;> dsimp [c] at hlow hhigh <;> nlinarith

/-- The reduction works for either orientation of a nonzero deck shift. -/
theorem exists_int_shift_mem_open_interval
    (x a b t : ℝ) (ht : t ≠ 0) (hw : |t| < b - a) :
    ∃ n : ℤ, a < x - (n : ℝ) * t ∧ x - (n : ℝ) * t < b := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · obtain ⟨n, hna, hnb⟩ := exists_int_shift_mem_open_interval_of_pos x a b (-t)
      (neg_pos.mpr hn) (by simpa only [abs_of_neg hn] using hw)
    refine ⟨-n, ?_⟩
    simpa only [Int.cast_neg, neg_mul, mul_neg] using And.intro hna hnb
  · apply exists_int_shift_mem_open_interval_of_pos x a b t hp
    simpa only [abs_of_pos hp] using hw

end MCWDClassification
