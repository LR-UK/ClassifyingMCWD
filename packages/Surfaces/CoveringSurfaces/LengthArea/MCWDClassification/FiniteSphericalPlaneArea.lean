module
public import MCWDClassification.BoundedSphericalTargetArea
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- The fixed unit-sphere density is integrable on the whole affine chart.
This reuses Mathlib's Japanese-bracket integrability in real dimension two;
no exact evaluation of the total area is needed for Bolsch's outer limit. -/
theorem integrable_unit_spherical_plane_density :
    Integrable (fun w : ℂ => (4 : ℝ)/(1+‖w‖^2)^2) := by
  have h : Integrable (fun w : ℂ => ((1 : ℝ)+‖w‖^2)^(-(4 : ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [Complex.finrank_real_complex])
  convert h.const_mul 4 using 1
  ext w
  norm_num [Real.rpow_neg, Real.rpow_two, div_eq_mul_inv]

/-- The SAME spherical area used for every target exhaustion stage has a
finite total mass, independent of the stage or its Euclidean diameter. -/
theorem unit_spherical_plane_area_lt_top :
    (∫⁻ w : ℂ, ENNReal.ofReal (4/(1+‖w‖^2)^2)) < ∞ := by
  exact integrable_unit_spherical_plane_density.lintegral_lt_top

/-- Uniform domination for all exhaustion targets, using the original
unit-sphere density rather than a target-dependent Euclidean bound. -/
theorem spherical_target_area_le_finite_total (Ω : Set ℂ) :
    (∫⁻ w in Ω, ENNReal.ofReal (4/(1+‖w‖^2)^2)) ≤
        (∫⁻ w : ℂ, ENNReal.ofReal (4/(1+‖w‖^2)^2)) ∧
      (∫⁻ w : ℂ, ENNReal.ofReal (4/(1+‖w‖^2)^2)) < ∞ := by
  exact ⟨lintegral_mono' Measure.restrict_le_self le_rfl,
    unit_spherical_plane_area_lt_top⟩

end MCWDClassification
