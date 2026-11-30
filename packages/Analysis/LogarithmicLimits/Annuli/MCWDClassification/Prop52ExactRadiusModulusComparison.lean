module
public import MCWDClassification.Prop52ExactRadiusStripScalars
public import MCWDClassification.StripQuotientModulus

@[expose] public section
open Set Function Filter Topology
noncomputable section
namespace MCWDClassification

/-- The actual collar round-annulus estimate transfers to the EXACT
minimal inner radius once the planar connector proves rn<=r and s<=2. -/
theorem prop52_exact_log_radius_comparison
    (rn r s t L : ℝ) (hrn : 0 < rn) (hrn1 : rn < 1)
    (hr : 0 < r) (hrs : r < s) (hs : s ≤ 2) (hrnr : rn ≤ r) (_ht : 0 < t)
    (hL : 0 < L) (hmod : 1/t ≤ roundAnnulusModulus r s+L)
    (hupp : |Real.log rn| ≤ 2*Real.pi/t+Real.log 2) :
    abs (2*Real.pi/t - abs (Real.log rn)) ≤ 2*Real.pi*L+Real.log 2 := by
  have hspos : 0 < s := hr.trans hrs
  have hlogs : Real.log s ≤ Real.log 2 := Real.log_le_log hspos hs
  have hlogr : Real.log rn ≤ Real.log r := Real.log_le_log hrn hrnr
  have hmul : (1/t-L)*(2*Real.pi) ≤ Real.log s-Real.log r := by
    have hh : 1/t-L ≤ Real.log (s/r)/(2*Real.pi) := by
      unfold roundAnnulusModulus at hmod
      linarith
    have hh' := (le_div_iff₀ Real.two_pi_pos).mp hh
    rw [Real.log_div hspos.ne' hr.ne'] at hh'
    exact hh'
  have hlogneg : Real.log rn < 0 := Real.log_neg hrn hrn1
  have hmul' : 2*Real.pi/t-2*Real.pi*L ≤ Real.log s-Real.log r := by
    convert hmul using 1; ring
  rw [abs_of_neg hlogneg] at hupp ⊢
  apply abs_le.mpr
  constructor <;> nlinarith [mul_pos Real.two_pi_pos hL]

/-- A uniform bounded difference from2pi/t gives precisely the author's
normalizing ratio. No replacement radius or denominator is introduced. -/
theorem prop52_period_log_ratio_tendsto_one
    (t b : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < t n) (C : ℝ) (_hC : 0 < C)
    (hb : ∀ᶠ n in atTop, |2*Real.pi/t n-b n| ≤ C) :
    Tendsto (fun n => t n*b n/(2*Real.pi)) atTop (𝓝 1) := by
  have herr : ∀ᶠ n in atTop, |t n*b n/(2*Real.pi)-1| ≤ t n*C/(2*Real.pi) := by
    filter_upwards [hpos,hb] with n hn hbn
    have heq : t n*b n/(2*Real.pi)-1 = (t n/(2*Real.pi))*(b n-2*Real.pi/t n) := by
      field_simp [hn.ne']
    rw [heq,abs_mul,abs_of_pos (div_pos hn Real.two_pi_pos),abs_sub_comm]
    have hh := mul_le_mul_of_nonneg_left hbn (div_pos hn Real.two_pi_pos).le
    convert hh using 1; ring
  have hzero : Tendsto (fun n => t n*C/(2*Real.pi)) atTop (𝓝 0) := by
    simpa only [zero_mul,zero_div] using ht.mul_const C |>.div_const (2*Real.pi)
  have hlim : Tendsto (fun n => |t n*b n/(2*Real.pi)-1|) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) herr hzero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using hlim
end MCWDClassification
