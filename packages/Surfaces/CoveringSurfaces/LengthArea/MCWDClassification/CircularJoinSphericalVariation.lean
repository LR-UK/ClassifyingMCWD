module
public import MCWDClassification.AnalyticSphericalUnitPath
public import Mathlib.MeasureTheory.Integral.CircleIntegral
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- Literal circular interpolation over less than one full turn has an
explicit factor-two spherical variation bound. Its centre and endpoints
are unchanged; this bound does not follow merely from connectedness. -/
theorem circle_angular_join_spherical_variation (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (α β : ℝ) (hwidth : |β-α| ≤ 2*Real.pi) :
    ∃ q : Path (circleMap p ρ α) (circleMap p ρ β),
      (∀ t : unitInterval,q t = circleMap p ρ (α+(β-α)*(t : ℝ))) ∧
      (∀ t,q t ∈ sphere p ρ) ∧
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (q t : OnePoint ℂ)) univ ≤
        ENNReal.ofReal (4*Real.pi*ρ) := by
  let B : ℝ → ℂ := fun t => circleMap p ρ (α+(β-α)*t)
  have ha : AnalyticOnNhd ℝ B univ := by
    intro t _
    have hl : AnalyticAt ℝ (fun s : ℝ => α+(β-α)*s) t :=
      analyticAt_const.add ((analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => β-α) t).mul analyticAt_id)
    exact (analyticOnNhd_circleMap p ρ (α+(β-α)*t) (mem_univ _)).comp (f := fun s : ℝ => α+(β-α)*s) hl
  let q : Path (circleMap p ρ α) (circleMap p ρ β) := {
    toFun := fun t => B t
    continuous_toFun := ha.continuous.comp continuous_subtype_val
    source' := by simp [B]
    target' := by simp [B] }
  refine ⟨q,fun _ => rfl,fun t => circleMap_mem_sphere p hρ.le _,?_⟩
  have hdn (t : ℝ) : ‖deriv B t‖ = |β-α| *ρ := by
    have hl : HasDerivAt (fun s : ℝ => α+(β-α)*s) (β-α) t := by
      simpa using ((hasDerivAt_id t).const_mul (β-α)).const_add α
    have hh := (hasDerivAt_circleMap p ρ (α+(β-α)*t)).scomp t hl
    change HasDerivAt B _ t at hh
    rw [hh.deriv]
    rw [norm_smul,norm_mul,Complex.norm_I,mul_one,norm_circleMap_zero,Real.norm_eq_abs,abs_of_pos hρ]
  have hb : eVariationOn (fun t => NoWanderingDomains.stereoEmbed (B t : OnePoint ℂ))
      (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (4*Real.pi*ρ) := by
    apply (analytic_spherical_edge_variation_le_speed_integral (by norm_num) (ha.mono (subset_univ _))).trans
    calc
      (∫⁻ t in Ioo (0 : ℝ) 1,ENNReal.ofReal (2*‖deriv B t‖/(1+‖B t‖^2))) ≤
          ∫⁻ t in Ioo (0 : ℝ) 1,ENNReal.ofReal (4*Real.pi*ρ) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro t _
        apply ENNReal.ofReal_le_ofReal
        rw [hdn]
        calc
          2*(|β-α| *ρ)/(1+‖B t‖^2) ≤ 2*(|β-α| *ρ) :=
            div_le_self (by positivity) (by nlinarith [sq_nonneg ‖B t‖])
          _ ≤ 4*Real.pi*ρ := by nlinarith [mul_le_mul_of_nonneg_right hwidth hρ.le]
      _ = ENNReal.ofReal (4*Real.pi*ρ) := by simp [lintegral_const,Real.volume_Ioo]
  have heq := affine_unit_interval_eVariationOn_eq
    (fun t => NoWanderingDomains.stereoEmbed (B t : OnePoint ℂ)) (show (0 : ℝ)<1 by norm_num)
  change eVariationOn (fun t : unitInterval => NoWanderingDomains.stereoEmbed (B t : OnePoint ℂ)) univ ≤ _
  simpa only [zero_add,sub_zero,one_mul] using heq.le.trans hb
end MCWDClassification
