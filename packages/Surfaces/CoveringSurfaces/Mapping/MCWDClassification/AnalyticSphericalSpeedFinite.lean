module
public import MCWDClassification.AnalyticSphericalUnitPath
@[expose] public section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal unitInterval
namespace MCWDClassification

/-- The retained analytic ambient edge has a FINITE original factor-two
spherical speed integral. Compact-interval continuity gives ordinary
integrability before any ENNReal.toReal is used. -/
theorem analytic_spherical_speed_integral_lt_top
    {β : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hβ : AnalyticOnNhd ℝ β (Icc a b)) :
    (∫⁻ t in Ioo a b,ENNReal.ofReal (2*‖deriv β t‖/(1+‖β t‖^2))) < ∞ := by
  let B : ℝ → ℝ := fun t => 2*‖deriv β t‖/(1+‖β t‖^2)
  have hB : ContinuousOn B (Icc a b) :=
    (continuousOn_const.mul hβ.deriv.continuousOn.norm).div
      (continuousOn_const.add (hβ.continuousOn.norm.pow 2)) (fun _ _ => by positivity)
  have hBi : IntervalIntegrable B volume a b := hB.intervalIntegrable_of_Icc hab
  have hBnonneg : ∀ t,0 ≤ B t := fun _ => by dsimp [B];positivity
  have hcast : ENNReal.ofReal (∫ t in a..b,B t) = ∫⁻ t in Ioo a b,ENNReal.ofReal (B t) := by
    rw [intervalIntegral.integral_of_le hab]
    have hi : IntegrableOn B (Ioc a b) volume := by
      simpa only [uIoc_of_le hab] using hBi.1
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hBnonneg)]
    exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
  change (∫⁻ t in Ioo a b,ENNReal.ofReal (B t)) < ∞
  rw [←hcast]
  exact ENNReal.ofReal_lt_top

/-- An ACTUAL unit path has a derived finite nonnegative REAL length bound
computed from the retained ambient speed integral. The original path,
closed/open images and endpoints remain unchanged; no clamp is differentiated. -/
theorem analytic_spherical_unit_path_finite_speed_bound
    {S : Set ℂ} (δ : ℝ → S) {β : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn δ (Icc a b)) (hi : InjOn δ (Icc a b))
    (hβ : AnalyticOnNhd ℝ β (Icc a b))
    (hsame : ∀ t ∈ Icc a b,β t = (δ t : ℂ)) :
    ∃ (γ : Path (δ a : ℂ) (δ b : ℂ)) (L : ℝ),
      (∀ t : I,γ t = (δ (a+(b-a)*(t : ℝ)) : ℂ)) ∧ Injective γ ∧
      range γ = (fun t => (δ t : ℂ)) '' Icc a b ∧
      γ '' Ioo (0 : I) 1 = (fun t => (δ t : ℂ)) '' Ioo a b ∧
      0 ≤ L ∧ ENNReal.ofReal L =
        ∫⁻ t in Ioo a b,ENNReal.ofReal (2*‖deriv β t‖/(1+‖β t‖^2)) ∧
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) univ ≤
        ENNReal.ofReal L := by
  obtain ⟨γ,hγ,hinj,hclosed,hopen,hvar⟩ := analytic_spherical_interval_unit_path δ hab hc hi hβ hsame
  let Λ := ∫⁻ t in Ioo a b,ENNReal.ofReal (2*‖deriv β t‖/(1+‖β t‖^2))
  have hΛ : Λ ≠ ∞ := (analytic_spherical_speed_integral_lt_top hab.le hβ).ne
  refine ⟨γ,Λ.toReal,hγ,hinj,hclosed,hopen,ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hΛ,?_⟩
  rw [ENNReal.ofReal_toReal hΛ]
  exact hvar
end MCWDClassification
