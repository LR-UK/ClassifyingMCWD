module
public import MCWDClassification.Prop52RoundExponentialPreimages

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- Exact logarithmic height for the physical radius1/2 under the author's
negative exponential. -/
theorem prop52_negative_exp_norm_lt_half_iff (t : ℝ) (ht : 0 < t) (ζ : ℂ) :
    ‖translationExp t (-ζ)‖ < (1 : ℝ)/2 ↔
      ζ.im < t*Real.log ((1 : ℝ)/2)/(2*Real.pi) := by
  rw [norm_translationExp,Complex.neg_im,neg_mul_neg]
  have he : Real.exp ((2*Real.pi/t)*ζ.im) < (1 : ℝ)/2 ↔
      (2*Real.pi/t)*ζ.im < Real.log ((1 : ℝ)/2) := by
    calc
      Real.exp ((2*Real.pi/t)*ζ.im) < (1 : ℝ)/2 ↔
          Real.exp ((2*Real.pi/t)*ζ.im) < Real.exp (Real.log ((1 : ℝ)/2)) := by
            rw [Real.exp_log (show (0 : ℝ) < 1/2 by norm_num)]
      _ ↔ (2*Real.pi/t)*ζ.im < Real.log ((1 : ℝ)/2) := Real.exp_lt_exp
  rw [he,show (2*Real.pi/t)*ζ.im = (2*Real.pi*ζ.im)/t by ring,
    div_lt_iff₀ ht,lt_div_iff₀ Real.two_pi_pos]
  constructor <;> intro h <;> nlinarith

/-- A positive lower bound for the exact source radius follows directly
from the upper bound1 on all contained logarithmic strip heights. This
also covers a putative zero radius, without assuming positivity first. -/
theorem prop52_radius_lower_bound_of_log_strip_heights
    (r c y : ℝ) (hr : 0 ≤ r) (hc : 0 < c)
    (hh : ∀ a : ℝ, a < y → r < Real.exp (c*a) → y-a ≤ 1) :
    Real.exp (c*(y-1)) ≤ r := by
  by_contra! hbad
  let x : ℝ := (r+Real.exp (c*(y-1)))/2
  have hx : 0 < x := by dsimp only [x]; linarith [Real.exp_pos (c*(y-1))]
  have hrx : r < x := by dsimp only [x]; linarith
  have hxe : x < Real.exp (c*(y-1)) := by dsimp only [x]; linarith
  let a : ℝ := Real.log x/c
  have hca : c*a = Real.log x := by dsimp only [a]; field_simp
  have ha : a < y-1 := by
    have hlog : Real.log x < c*(y-1) := by
      simpa only [Real.log_exp] using (Real.log_lt_log hx hxe)
    exact (div_lt_iff₀ hc).mpr (by nlinarith [hlog])
  have hha := hh a (by linarith) (by rw [hca,Real.exp_log hx];exact hrx)
  linarith
end MCWDClassification
