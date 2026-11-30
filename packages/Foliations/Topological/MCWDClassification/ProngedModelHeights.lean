module
public import MCWDClassification.ProngedModels

/-! # Continuous heights in the pronged local models

Source: source/MCWD.pdf, singular-foliation preliminaries and the author's
local separation argument for uniqueness. These coordinates describe the
specified square/power models and do not assume harmonicity of competitors.
-/
@[expose] public section
open Set
noncomputable section
namespace MCWDClassification.ProngedModels

/-- A continuous transverse height for the one-pronged quotient model. -/
def quotientHeight (z : ℂ) : ℝ := ‖z‖ - z.re

theorem continuous_quotientHeight : Continuous quotientHeight :=
  continuous_norm.sub Complex.continuous_re

theorem quotientHeight_square (a : ℂ) : quotientHeight (a ^ 2) = 2 * a.im ^ 2 := by
  unfold quotientHeight
  rw [norm_pow, Complex.sq_norm, Complex.normSq_apply, pow_two, Complex.mul_re]
  ring

theorem oneProngRelated_iff_quotientHeight_eq {z w : ℂ}
    (hz : z ∈ oneProngDomain) (hw : w ∈ oneProngDomain) :
    oneProngRelated z w ↔ quotientHeight w = quotientHeight z := by
  constructor
  · rintro ⟨a, ha, b, hb, haz, hbw, hab⟩
    rw [← haz, ← hbw, quotientHeight_square, quotientHeight_square, hab]
  · intro hheight
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨b, hb, rfl⟩ := hw
    rw [quotientHeight_square, quotientHeight_square] at hheight
    have hfactor : (a.im - b.im) * (a.im + b.im) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfactor with h | h
    · exact ⟨a, ha, b, hb, rfl, rfl, by linarith⟩
    · refine ⟨a, ha, -b, neg_mem_modelSquare hb, rfl, by simp, ?_⟩
      simp only [Complex.neg_im]
      linarith

theorem rawProngLevel_eq_height (m : ℕ) {z : ℂ} (hz : z ∈ prongDomain m) :
    rawProngLevel m z =
      prongDomain m ∩ {w | quotientHeight (w ^ m) = quotientHeight (z ^ m)} := by
  ext w
  constructor
  · intro hw
    have hwD := oneProngRelated_target_mem hw
    exact ⟨hwD, (oneProngRelated_iff_quotientHeight_eq hz hwD).mp hw⟩
  · rintro ⟨hwD, hh⟩
    exact (oneProngRelated_iff_quotientHeight_eq hz hwD).mpr hh

theorem isClosed_rawProngLevel_in_model (m : ℕ) {z : ℂ} (hz : z ∈ prongDomain m) :
    IsClosed {w : prongDomain m | (w : ℂ) ∈ rawProngLevel m z} := by
  have hset : {w : prongDomain m | (w : ℂ) ∈ rawProngLevel m z} =
      {w : prongDomain m | quotientHeight ((w : ℂ) ^ m) = quotientHeight (z ^ m)} := by
    ext w
    rw [mem_ofPred_eq, rawProngLevel_eq_height m hz]
    exact and_iff_right w.property
  rw [hset]
  exact isClosed_eq (continuous_quotientHeight.comp (continuous_subtype_val.pow m))
    continuous_const

end MCWDClassification.ProngedModels
