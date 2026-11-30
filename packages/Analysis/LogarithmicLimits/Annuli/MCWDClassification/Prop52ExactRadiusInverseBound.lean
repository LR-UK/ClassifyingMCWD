module
public import MCWDClassification.Prop52NegativeConnectedInverse
public import MCWDClassification.Prop52ExactRadiusStripScalars

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- Apply the actual inverse covering to the physical annuli below radius1/2.
A negative anchor fixes the inverse side; the checked strip-period bound
then bounds the EXACT inner radius, including proving it positive. -/
theorem prop52_exact_radius_lower_bound_of_cover_inverse
    (r t : ℝ) (hr : 0 ≤ r) (ht : 0 < t)
    (e : OpenPartialHomeomorph ℂ ℂ) (p : ℂ → ℂ)
    (hconv : Convex ℝ e.target)
    (hi : DifferentiableOn ℂ e.symm e.target)
    (hlower : ∀ ζ ∈ e.source, -1 < ζ.im)
    (hback : ∀ ζ ∈ e.target, p (e.symm ζ) = translationExp t (-ζ))
    (hreal : ∀ s : ℝ, (1 : ℝ)/2 < ‖p (s : ℂ)‖)
    (hinner : ∀ ζ : ℂ, ζ.im ≤ 0 →
      (ζ ∈ e.target ↔ r < Real.exp ((2*Real.pi/t)*ζ.im)))
    (hperiod : ∀ ζ ∈ e.target, e.symm (ζ+(t : ℂ)) = e.symm ζ+(t : ℂ))
    (a : ℂ) (ha : a ∈ e.target)
    (hanorm : ‖translationExp t (-a)‖ < (1 : ℝ)/2)
    (haim : (e.symm a).im < 0) :
    Real.exp ((2*Real.pi/t)*(t*Real.log ((1 : ℝ)/2)/(2*Real.pi)-1)) ≤ r := by
  let y : ℝ := t*Real.log ((1 : ℝ)/2)/(2*Real.pi)
  have hy : y < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg ht (Real.log_neg (by norm_num) (by norm_num))) Real.two_pi_pos
  let S : Set ℂ := e.target ∩ {ζ : ℂ | ζ.im < y}
  have hSconv : Convex ℝ S := hconv.inter ((convex_Iio y).linear_preimage Complex.imCLM.toLinearMap)
  have hSnz (ζ : ℂ) (hζ : ζ ∈ S) : (e.symm ζ).im ≠ 0 := by
    intro hz
    have heq : e.symm ζ = ((e.symm ζ).re : ℂ) := by
      apply Complex.ext <;> simp [hz]
    have hh : ‖p (e.symm ζ)‖ < (1 : ℝ)/2 := by
      rw [hback ζ hζ.1]
      exact (prop52_negative_exp_norm_lt_half_iff t ht ζ).mpr hζ.2
    rw [heq] at hh
    linarith [hreal (e.symm ζ).re]
  have hSa : a ∈ S := ⟨ha,(prop52_negative_exp_norm_lt_half_iff t ht a).mp hanorm⟩
  have hnegative : ∀ ζ ∈ S, (e.symm ζ).im < 0 :=
    prop52_negative_on_preconnected_of_anchor S hSconv.isPreconnected
      (fun ζ => (e.symm ζ).im)
      (Complex.continuous_im.comp_continuousOn (hi.continuousOn.mono inter_subset_left))
      hSnz a hSa haim
  apply prop52_radius_lower_bound_of_log_strip_heights r (2*Real.pi/t) y hr
    (div_pos Real.two_pi_pos ht)
  intro b hby hrb
  have hsub : {ζ : ℂ | b < ζ.im ∧ ζ.im < y} ⊆ e.target := by
    intro ζ hζ
    apply (hinner ζ (hζ.2.trans hy).le).mpr
    apply hrb.trans
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hζ.1 (div_pos Real.two_pi_pos ht))
  have hm : MapsTo e.symm {ζ : ℂ | b < ζ.im ∧ ζ.im < y}
      {w : ℂ | -1 < w.im ∧ w.im < 0} := by
    intro ζ hζ
    exact ⟨hlower _ (e.map_target (hsub hζ)),hnegative ζ ⟨hsub hζ,hζ.2⟩⟩
  exact prop52_lower_strip_height_le_one e.symm b y t hby ht (hi.mono hsub) hm
    (fun ζ hl hh => hperiod ζ (hsub ⟨hl,hh⟩))
end MCWDClassification
