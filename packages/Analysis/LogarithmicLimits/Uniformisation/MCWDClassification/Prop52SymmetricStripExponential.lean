module
public import MCWDClassification.Prop52TrimmedStripGeometry

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- Exact round image of a fixed symmetric coordinate strip. -/
theorem prop52_symmetric_strip_exponential_image (δ t : ℝ) (ht : 0 < t) :
    translationExp t '' {ζ : ℂ | |ζ.im| < δ} =
      {w : ℂ | Real.exp (-(2*Real.pi/t)*δ) < ‖w‖ ∧
        ‖w‖ < Real.exp ((2*Real.pi/t)*δ)} := by
  have hc : 0 < 2*Real.pi/t := div_pos Real.two_pi_pos ht
  ext w
  constructor
  · rintro ⟨ζ,hζ,rfl⟩
    change |ζ.im| < δ at hζ
    have hh := abs_lt.mp hζ
    rw [mem_ofPred_eq,norm_translationExp]
    constructor <;> apply Real.exp_lt_exp.mpr <;> nlinarith
  · intro hw
    obtain ⟨ζ,hζ⟩ := exists_translationExp_preimage t ht.ne' w
      (norm_pos_iff.mp ((Real.exp_pos _).trans hw.1))
    refine ⟨ζ,?_,hζ⟩
    change |ζ.im| < δ
    apply abs_lt.mpr
    have hlo := hw.1
    have hhi := hw.2
    rw [←hζ,norm_translationExp,Real.exp_lt_exp] at hlo hhi
    constructor <;> nlinarith
end MCWDClassification
