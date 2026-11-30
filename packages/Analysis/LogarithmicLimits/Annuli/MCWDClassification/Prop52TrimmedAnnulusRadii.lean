module
public import MCWDClassification.Prop52FixedLossModulusAlgebra

/-! Actual source radii for the two universal multiplicative collars. -/
@[expose] public section
noncomputable section
namespace MCWDClassification

/-- Trimming by M² leaves both chosen circles deep enough for the SAME
universal collar, and removes exactly the stated fixed modulus amount. -/
theorem prop52_trimmed_annulus_radius_data (α β M : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hM : 1 < M) (hwide : α*M^4 < β) :
    0 < α*M^2 ∧ α < α*M^2 ∧ α*M^2 < β/M^2 ∧ β/M^2 < β ∧
      α < (α*M^2)/M ∧ (α*M^2)*M < β ∧
      α < (β/M^2)/M ∧ (β/M^2)*M < β ∧
      roundAnnulusModulus (α*M^2) (β/M^2) =
        roundAnnulusModulus α β - 4*Real.log M/(2*Real.pi) := by
  have hM₀ : 0 < M := zero_lt_one.trans hM
  have hM₂ : 1 < M^2 := by nlinarith
  have hM₂₀ : 0 < M^2 := pow_pos hM₀ _
  have hM₃₄ : M^3 < M^4 := by
    have hh := mul_lt_mul_of_pos_left hM (pow_pos hM₀ 3)
    simpa only [mul_one,← pow_succ] using hh
  have hwide₃ : α*M^3 < β := (mul_lt_mul_of_pos_left hM₃₄ hα).trans hwide
  refine ⟨mul_pos hα hM₂₀, ?_, ?_, div_lt_self hβ hM₂, ?_, ?_, ?_, ?_,
    prop52_round_modulus_trim_identity α β M hα hβ hM₀⟩
  · simpa only [mul_one] using mul_lt_mul_of_pos_left hM₂ hα
  · apply (lt_div_iff₀ hM₂₀).mpr
    convert hwide using 1; ring
  · apply (lt_div_iff₀ hM₀).mpr
    have hh := mul_lt_mul_of_pos_left hM hM₀
    have hh' := mul_lt_mul_of_pos_left hh hα
    nlinarith
  · simpa only [pow_succ, mul_assoc] using hwide₃
  · apply (lt_div_iff₀ hM₀).mpr
    apply (lt_div_iff₀ hM₂₀).mpr
    convert hwide₃ using 1; ring
  · have he : (β/M^2)*M = β/M := by field_simp
    rw [he]
    exact div_lt_self hβ hM

/-- A large logarithmic modulus supplies the exact multiplicative width
used by the explicit trimmed radii. -/
theorem prop52_wide_of_modulus_trim_threshold (α β M : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hM : 0 < M)
    (hlarge : 4*Real.log M/(2*Real.pi) < roundAnnulusModulus α β) :
    α*M^4 < β := by
  have hh : 4*Real.log M < Real.log (β/α) := by
    exact (div_lt_div_iff_of_pos_right Real.two_pi_pos).mp hlarge
  have hl : Real.log (M^4) < Real.log (β/α) := by simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hratio : M^4 < β/α := (Real.log_lt_log_iff (pow_pos hM _) (div_pos hβ hα)).mp hl
  have hfinal := (lt_div_iff₀ hα).mp hratio
  simpa only [mul_comm] using hfinal

end MCWDClassification


