module
public import MCWDClassification.Prop52SymmetricStripExponential

@[expose] public section
open Set Function Filter Topology
noncomputable section
namespace MCWDClassification

/-- The exact symmetric-strip source annuli eventually contain every
fixed collar around the unit circle. This uses the SAME shrinking periods. -/
theorem prop52_symmetric_strip_radii_exhaust
    (δ : ℝ) (hδ : 0 < δ) (t : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 < t n)
    (M : ℝ) (hM : 1 < M) :
    ∀ᶠ n in atTop, Real.exp (-(2*Real.pi/t n)*δ) < 1/M ∧
      M < Real.exp ((2*Real.pi/t n)*δ) := by
  have hlog : 0 < Real.log M := Real.log_pos hM
  have hMpos : 0 < M := lt_trans zero_lt_one hM
  have hh := ht.eventually (gt_mem_nhds (div_pos (mul_pos Real.two_pi_pos hδ) hlog))
  filter_upwards [hh,hpos] with n hn hp
  have hmul : t n*Real.log M < 2*Real.pi*δ := (lt_div_iff₀ hlog).mp hn
  have ha : Real.log M < (2*Real.pi/t n)*δ := by
    have hh' : Real.log M < (2*Real.pi*δ)/t n := (lt_div_iff₀ hp).mpr (by nlinarith)
    convert hh' using 1; ring
  have hb : M < Real.exp ((2*Real.pi/t n)*δ) := by
    simpa only [Real.exp_log hMpos] using Real.exp_lt_exp.mpr ha
  refine ⟨?_,hb⟩
  rw [show -(2*Real.pi/t n)*δ = -((2*Real.pi/t n)*δ) by ring,Real.exp_neg]
  simpa only [one_div] using one_div_lt_one_div_of_lt hMpos hb
end MCWDClassification
