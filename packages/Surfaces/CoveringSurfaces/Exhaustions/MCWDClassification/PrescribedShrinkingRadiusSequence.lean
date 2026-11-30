module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace MCWDClassification
/-- Positive radii tend to zero below BOTH the fixed geometric window
and EVERY original prescribed positive stage window. No uniform lower
bound on those stage windows is needed. -/
theorem exists_positive_shrinking_radii_below_stage_windows
    (R : ℝ) (hR : 0 < R) (r : ℕ → ℝ) (hr : ∀ n,0 < r n) :
    ∃ ρ : ℕ → ℝ,(∀ n,0 < ρ n ∧ ρ n < R ∧ ρ n < r n) ∧
      Tendsto ρ atTop (𝓝 0) := by
  let ρ := fun n : ℕ => min (R/2) (min (r n/2) (1/((n : ℝ)+1)))
  have hpos (n : ℕ) : 0 < ρ n :=
    lt_min (half_pos hR) (lt_min (half_pos (hr n)) (by positivity))
  refine ⟨ρ,(fun n => ⟨hpos n,?_,?_⟩),?_⟩
  · exact (min_le_left _ _).trans_lt (half_lt_self hR)
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (hr n))
  · exact squeeze_zero (fun n => (hpos n).le)
      (fun n => (min_le_right _ _).trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
end MCWDClassification
