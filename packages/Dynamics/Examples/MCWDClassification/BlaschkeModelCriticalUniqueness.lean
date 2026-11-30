module
public import MCWDClassification.BlaschkeModelCriticalPoint

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- The quadratic numerator of the derivative has exactly the displayed
critical point in the closed disc. This supplies the unbranched restriction
used after the holes are removed in Proposition 7.1. -/
theorem modelBlaschke_critical_equation_iff
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (a : ℂ) * z ^ 2 + 2 * z + a = 0 ↔ z = (modelBlaschkeCritical a : ℂ) := by
  let c : ℂ := modelBlaschkeCritical a
  have hce : (a : ℂ) * c ^ 2 + 2 * c + a = 0 := by
    dsimp [c]
    exact_mod_cast modelBlaschkeCritical_equation ha ha1
  have hcn : ‖c‖ < 1 := modelBlaschkeCritical_norm_lt_one ha ha1
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  constructor
  · intro hze
    have hf : (z - c) * ((a : ℂ) * z + a * c + 2) = 0 := by
      linear_combination hze - hce
    rcases mul_eq_zero.mp hf with hf | hf
    · exact sub_eq_zero.mp hf
    · have hm : (a : ℂ) * (z * c - 1) = 0 := by
        linear_combination c * hf - hce
      have hzc : z * c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left ha0)
      have hn : ‖z * c‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg c) hz).trans_lt hcn
      rw [hzc, norm_one] at hn
      exact hn.false.elim
  · rintro rfl
    exact hce

/-- Away from the removed critical point the degree-two family is unbranched. -/
theorem modelBlaschkeEval_deriv_ne_zero_iff
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    deriv (modelBlaschkeEval a) z ≠ 0 ↔ z ≠ (modelBlaschkeCritical a : ℂ) := by
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  rw [(modelBlaschkeEval_hasDerivAt haa hz).deriv, div_ne_zero_iff]
  have hd := pow_ne_zero 2 (modelBlaschkeEval_den_ne_zero haa hz)
  rw [and_iff_left hd]
  exact not_congr (modelBlaschke_critical_equation_iff ha ha1 hz)

end MCWDClassification
