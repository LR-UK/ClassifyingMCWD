module
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Tactic

/-! # Topological comparison of round annuli and the punctured plane -/
@[expose] public section
noncomputable section
open Set
namespace MCWDClassificationPalomar.Implementation

/-- Radial homeomorphism from a normalised round annulus to the punctured plane. -/
def roundAnnulusHomeomorphPuncturedPlane (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} ≃ₜ {z : ℂ | z ≠ 0} where
  toFun z := ⟨(((‖z.1‖-r)/(1-‖z.1‖))/‖z.1‖) • z.1, by
    have hz : 0 < ‖z.1‖ := lt_of_le_of_lt hr z.2.1
    exact smul_ne_zero (ne_of_gt (div_pos (div_pos (sub_pos.mpr z.2.1)
      (sub_pos.mpr z.2.2)) hz)) (norm_pos_iff.mp hz)⟩
  invFun z := ⟨(((r+‖z.1‖)/(1+‖z.1‖))/‖z.1‖) • z.1, by
    have hz : 0 < ‖z.1‖ := norm_pos_iff.mpr z.2
    have hnum : 0 < r+‖z.1‖ := add_pos_of_nonneg_of_pos hr hz
    have hd : 0 < 1+‖z.1‖ := by positivity
    change r < ‖(((r+‖z.1‖)/(1+‖z.1‖))/‖z.1‖) • z.1‖ ∧
      ‖(((r+‖z.1‖)/(1+‖z.1‖))/‖z.1‖) • z.1‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (div_pos hnum hd) hz),
      div_mul_cancel₀ _ hz.ne']
    constructor
    · apply (lt_div_iff₀ hd).mpr
      nlinarith
    · apply (div_lt_iff₀ hd).mpr
      linarith⟩
  left_inv z := by
    apply Subtype.ext
    have hz : 0 < ‖z.1‖ := lt_of_le_of_lt hr z.2.1
    have hd : 0 < 1-‖z.1‖ := sub_pos.mpr z.2.2
    have ha : 0 < (‖z.1‖-r)/(1-‖z.1‖) := div_pos (sub_pos.mpr z.2.1) hd
    have hn : ‖(((‖z.1‖-r)/(1-‖z.1‖))/‖z.1‖) • z.1‖ =
        (‖z.1‖-r)/(1-‖z.1‖) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ha hz),
        div_mul_cancel₀ _ hz.ne']
    change _ • (_ • z.1) = z.1
    rw [hn,smul_smul]
    have hrad : (r+(‖z.1‖-r)/(1-‖z.1‖))/(1+(‖z.1‖-r)/(1-‖z.1‖)) = ‖z.1‖ := by
      apply (div_eq_iff (by positivity : (1+(‖z.1‖-r)/(1-‖z.1‖)) ≠ 0)).mpr
      field_simp
      ring
    rw [hrad]
    convert one_smul ℝ z.1 using 1
    congr 1
    field_simp [ha.ne',hz.ne',(sub_pos.mpr z.2.1).ne']
  right_inv z := by
    apply Subtype.ext
    have hz : 0 < ‖z.1‖ := norm_pos_iff.mpr z.2
    have hd : 0 < 1+‖z.1‖ := by positivity
    have hb : 0 < (r+‖z.1‖)/(1+‖z.1‖) := div_pos (by positivity) hd
    have hb1 : (r+‖z.1‖)/(1+‖z.1‖) < 1 := by
      apply (div_lt_iff₀ hd).mpr
      linarith
    have hn : ‖(((r+‖z.1‖)/(1+‖z.1‖))/‖z.1‖) • z.1‖ =
        (r+‖z.1‖)/(1+‖z.1‖) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hb hz),
        div_mul_cancel₀ _ hz.ne']
    change _ • (_ • z.1) = z.1
    rw [hn,smul_smul]
    have hrad : (((r+‖z.1‖)/(1+‖z.1‖))-r)/(1-((r+‖z.1‖)/(1+‖z.1‖))) = ‖z.1‖ := by
      apply (div_eq_iff (sub_pos.mpr hb1).ne').mpr
      field_simp
      ring
    rw [hrad]
    convert one_smul ℝ z.1 using 1
    congr 1
    field_simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hn : Continuous (fun z : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} => ‖z.1‖) :=
      continuous_subtype_val.norm
    have hfactor : Continuous (fun z : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} =>
        ((‖z.1‖-r)/(1-‖z.1‖))/‖z.1‖) :=
      ((hn.sub continuous_const).div (continuous_const.sub hn)
        (fun z => (sub_pos.mpr z.2.2).ne')).div hn
        (fun z => (lt_of_le_of_lt hr z.2.1).ne')
    exact hfactor.smul continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hn : Continuous (fun z : {z : ℂ | z ≠ 0} => ‖z.1‖) :=
      continuous_subtype_val.norm
    have hfactor : Continuous (fun z : {z : ℂ | z ≠ 0} =>
        ((r+‖z.1‖)/(1+‖z.1‖))/‖z.1‖) :=
      ((continuous_const.add hn).div (continuous_const.add hn)
        (fun z => (by positivity : (1+‖z.1‖) ≠ 0))).div hn
        (fun z => (norm_pos_iff.mpr z.2).ne')
    exact hfactor.smul continuous_subtype_val

end MCWDClassificationPalomar.Implementation
