module
public import MCWDClassification.Prop52LargeAnnulusHeightComparison
public import MCWDClassification.IntrinsicAnnulusModulus

/-! Exact radius/height and fixed-loss bookkeeping for the documented
trimmed-circle proof of the classical concentric annulus estimate. -/
@[expose] public section
open Real
noncomputable section
namespace MCWDClassification

/-- The usual logarithmic annulus modulus recovers its exact normalized
inner radius. -/
theorem prop52_exp_neg_two_pi_round_modulus (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-(2*Real.pi)*roundAnnulusModulus a b) = a/b := by
  unfold roundAnnulusModulus
  have hc : -(2*Real.pi)*(Real.log (b/a)/(2*Real.pi)) = -Real.log (b/a) := by
    field_simp
  rw [hc, Real.exp_neg, Real.exp_log (div_pos hb ha), inv_div]

/-- Trimming the two multiplicative collars M² costs exactly one fixed
additive logarithmic modulus loss. -/
theorem prop52_round_modulus_trim_identity (a b M : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    roundAnnulusModulus (a*M^2) (b/M^2) =
      roundAnnulusModulus a b - 4*Real.log M/(2*Real.pi) := by
  unfold roundAnnulusModulus
  rw [Real.log_div (div_pos hb (sq_pos_of_pos hM)).ne'
      (mul_pos ha (sq_pos_of_pos hM)).ne',
    Real.log_div hb.ne' (sq_pos_of_pos hM).ne',
    Real.log_mul ha.ne' (sq_pos_of_pos hM).ne',
    Real.log_div hb.ne' ha.ne', Real.log_pow]
  ring

/-- The enclosure between one-quarter of the inner maximum and four times
the outer minimum adds exactly the fixed log16 loss. -/
theorem prop52_round_modulus_fourfold_enclosure (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    roundAnnulusModulus (r/4) (4*s) =
      roundAnnulusModulus r s + Real.log 16/(2*Real.pi) := by
  unfold roundAnnulusModulus
  have he : (4*s)/(r/4) = 16*(s/r) := by field_simp; ring
  rw [he, Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (div_pos hs hr).ne']
  ring

/-- A fixed height threshold gives exactly the middle-radius condition
required by the proved large-source Schwarz--Pick comparison. -/
theorem prop52_middle_radius_small_of_height (H M : ℝ) (hM : 0 < M)
    (hheight : Real.log M/Real.pi < H) :
    Real.exp (-(2*Real.pi)*(H/2))*M < 1 := by
  have he : Real.exp (-(2*Real.pi)*(H/2))*M =
      Real.exp (-(2*Real.pi)*(H/2)+Real.log M) := by
    rw [Real.exp_add, Real.exp_log hM]
  rw [he, Real.exp_lt_one_iff]
  have hh := (div_lt_iff₀ Real.pi_pos).mp hheight
  nlinarith

end MCWDClassification
