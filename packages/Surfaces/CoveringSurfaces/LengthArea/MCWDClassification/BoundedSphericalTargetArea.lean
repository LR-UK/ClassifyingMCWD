module
public import MCWDClassification.MeromorphicInjectiveSphericalArea
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- The SAME unit-sphere target density used in the actual area formula
is measurable, using the existing measurable real quotient API. -/
theorem measurable_unit_spherical_plane_density :
    Measurable (fun w : ℂ => ENNReal.ofReal (4/(1+‖w‖^2)^2)) := by
  have h : Measurable (fun w : ℂ => (4 : ℝ)/(1+‖w‖^2)^2) :=
    measurable_const.div ((measurable_const.add (measurable_id.norm.pow_const 2)).pow_const 2)
  exact ENNReal.continuous_ofReal.measurable.comp h

/-- Pointwise strict positivity and the uniform bound4 for the fixed
unit-sphere area density in the plane chart. -/
theorem unit_spherical_plane_density_pos_le_four (w : ℂ) :
    0 < ENNReal.ofReal (4/(1+‖w‖^2)^2) ∧
      ENNReal.ofReal (4/(1+‖w‖^2)^2) ≤ 4 := by
  have hd : (1 : ℝ) ≤ (1+‖w‖^2)^2 := by nlinarith [sq_nonneg ‖w‖]
  have hpos : 0 < (1+‖w‖^2)^2 := lt_of_lt_of_le zero_lt_one hd
  refine ⟨ENNReal.ofReal_pos.mpr (div_pos (by norm_num) hpos),?_⟩
  have h : (4 : ℝ)/(1+‖w‖^2)^2 ≤ 4 := (div_le_iff₀ hpos).mpr (by nlinarith)
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h

/-- The actual bounded nonempty open target has finite positive spherical
area. No total-plane sphere-area evaluation or target-area premise is used. -/
theorem bounded_open_spherical_area_pos_finite
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hK : IsCompact (closure Ω)) :
    0 < (∫⁻ w in Ω, ENNReal.ofReal (4/(1+‖w‖^2)^2)) ∧
      (∫⁻ w in Ω, ENNReal.ofReal (4/(1+‖w‖^2)^2)) < ∞ := by
  have hsupport : Function.support (fun w : ℂ => ENNReal.ofReal (4/(1+‖w‖^2)^2)) = univ := by
    ext w
    simp only [Function.mem_support,mem_univ,iff_true]
    exact (unit_spherical_plane_density_pos_le_four w).1.ne'
  have hmeasure : volume Ω < ∞ := lt_of_le_of_lt (measure_mono subset_closure) hK.measure_lt_top
  constructor
  · rw [setLIntegral_pos_iff measurable_unit_spherical_plane_density,hsupport,univ_inter]
    exact hΩ.measure_pos volume hne
  · have hle : (∫⁻ w in Ω, ENNReal.ofReal (4/(1+‖w‖^2)^2)) ≤ ∫⁻ _w in Ω, (4 : ℝ≥0∞) :=
      lintegral_mono (fun w => (unit_spherical_plane_density_pos_le_four w).2)
    apply lt_of_le_of_lt hle
    simp only [lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (by norm_num) hmeasure

/-- The real denominator in the actual mean-sheet normalization is
strictly positive; finiteness was proved before taking toReal. -/
theorem bounded_open_spherical_area_toReal_pos
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hK : IsCompact (closure Ω)) :
    0 < (∫⁻ w in Ω, ENNReal.ofReal (4/(1+‖w‖^2)^2)).toReal := by
  obtain ⟨hpos,hfinite⟩ := bounded_open_spherical_area_pos_finite hΩ hne hK
  exact ENNReal.toReal_pos hpos.ne' hfinite.ne

end MCWDClassification
