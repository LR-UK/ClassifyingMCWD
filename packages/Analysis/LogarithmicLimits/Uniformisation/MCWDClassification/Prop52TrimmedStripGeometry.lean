module
public import MCWDClassification.TranslationExponentialImage
public import MCWDClassification.StripQuotientModulus
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- A round coordinate disc stays in a horizontal strip when its centre
has the corresponding Euclidean margin from both boundary lines. -/
theorem prop52_ball_subset_horizontal_strip (ζ : ℂ) (ρ l h : ℝ)
    (hl : l+ρ ≤ ζ.im) (hh : ζ.im ≤ h-ρ) :
    ball ζ ρ ⊆ {w : ℂ | l < w.im ∧ w.im < h} := by
  intro w hw
  have hn : ‖w-ζ‖ < ρ := by simpa only [mem_ball,dist_eq_norm] using hw
  have ha := (Complex.abs_im_le_norm (w-ζ)).trans_lt hn
  rw [Complex.sub_im,abs_lt] at ha
  exact ⟨by linarith,by linarith⟩

/-- Exact round image of the lower strip in the author's positive-period
coordinate. The source lower boundary is -1+K*t, without renormalizing it. -/
theorem prop52_lower_trimmed_strip_exponential_image
    (K t : ℝ) (ht : 0 < t) :
    translationExp t '' {ζ : ℂ | -1+K*t < ζ.im ∧ ζ.im < 0} =
      {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp ((2*Real.pi/t)*(1-K*t))} := by
  have hc : 0 < 2*Real.pi/t := div_pos Real.two_pi_pos ht
  ext w
  constructor
  · rintro ⟨ζ,hζ,rfl⟩
    rw [mem_ofPred_eq,norm_translationExp]
    constructor
    · apply Real.one_lt_exp_iff.mpr
      nlinarith [hζ.2]
    · apply Real.exp_lt_exp.mpr
      nlinarith [hζ.1]
  · intro hw
    obtain ⟨ζ,hζ⟩ := exists_translationExp_preimage t ht.ne' w
      (norm_pos_iff.mp (zero_lt_one.trans hw.1))
    refine ⟨ζ,?_,hζ⟩
    have hlo := hw.1
    have hhi := hw.2
    rw [←hζ,norm_translationExp,Real.one_lt_exp_iff] at hlo
    rw [←hζ,norm_translationExp,Real.exp_lt_exp] at hhi
    exact ⟨by nlinarith,by nlinarith⟩

/-- The lower collar loses precisely K in modulus, uniformly in the SAME
positive translation period t. -/
theorem prop52_lower_trimmed_strip_modulus (K t : ℝ) (ht : t ≠ 0) :
    roundAnnulusModulus 1 (Real.exp ((2*Real.pi/t)*(1-K*t))) = 1/t-K := by
  unfold roundAnnulusModulus
  rw [div_one,Real.log_exp]
  field_simp

end MCWDClassification
