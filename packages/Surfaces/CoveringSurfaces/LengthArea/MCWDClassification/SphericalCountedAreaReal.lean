module
public import MCWDClassification.MeromorphicSphericalMultiplicityArea
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
open Set Function MeasureTheory Filter
open scoped ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Restrict the actual FULL fibre-count area formula to the actual target.
Outside the target every source fibre is empty; no image-area/Hausdorff
substitution or finite-degree premise is made. -/
theorem spherical_area_eq_integral_fibre_count_on_target
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S Ω : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hΩ : MeasurableSet Ω) (hmap : MapsTo f.representative S Ω) :
    (∫⁻ z in S, ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2)) =
      ∫⁻ y in Ω, ({z ∈ S | f.representative z = y}.encard : ℝ≥0∞) *
        ENNReal.ofReal (4/(1+‖y‖^2)^2) := by
  rw [f.spherical_area_eq_integral_fibre_count hn U hU hS hSU,←lintegral_indicator hΩ]
  apply lintegral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ Ω
  · simp only [indicator_of_mem hy]
  · have he : {z ∈ S | f.representative z = y} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hy (hz.2 ▸ hmap hz.1)
    simp [hy,he]

/-- If the ACTUAL source squared spherical derivative is integrable, the
counted spherical target area is the finite ofReal of that real integral. -/
theorem counted_spherical_integral_on_target_eq_ofReal_area
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S Ω : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hΩ : MeasurableSet Ω) (hmap : MapsTo f.representative S Ω)
    (hI : IntegrableOn (fun z => (NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2) S) :
    (∫⁻ y in Ω, ({z ∈ S | f.representative z = y}.encard : ℝ≥0∞) *
      ENNReal.ofReal (4/(1+‖y‖^2)^2)) =
      ENNReal.ofReal (∫ z in S, (NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) z)^2) := by
  rw [←f.spherical_area_eq_integral_fibre_count_on_target hn U hU hS hSU hΩ hmap]
  exact (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _ => sq_nonneg _))).symm

/-- Real/extended-real normalization for the actual finite counted area. -/
theorem real_spherical_area_eq_integral_fibre_count_on_target
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S Ω : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hΩ : MeasurableSet Ω) (hmap : MapsTo f.representative S Ω)
    (hI : IntegrableOn (fun z => (NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2) S) :
    (∫ z in S, (NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2) =
      (∫⁻ y in Ω, ({z ∈ S | f.representative z = y}.encard : ℝ≥0∞) *
        ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal := by
  rw [f.counted_spherical_integral_on_target_eq_ofReal_area hn U hU hS hSU hΩ hmap hI]
  exact (ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))).symm

/-- Finiteness is established BEFORE taking toReal, so no infinite-area
junk value can be mistaken for an actual finite mean-sheet value. -/
theorem counted_spherical_integral_on_target_lt_top
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S Ω : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hΩ : MeasurableSet Ω) (hmap : MapsTo f.representative S Ω)
    (hI : IntegrableOn (fun z => (NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2) S) :
    (∫⁻ y in Ω, ({z ∈ S | f.representative z = y}.encard : ℝ≥0∞) *
      ENNReal.ofReal (4/(1+‖y‖^2)^2)) < ∞ := by
  rw [f.counted_spherical_integral_on_target_eq_ofReal_area hn U hU hS hSU hΩ hmap hI]
  exact ENNReal.ofReal_lt_top

end WanderingDynamics.PlaneMeromorphicMap
