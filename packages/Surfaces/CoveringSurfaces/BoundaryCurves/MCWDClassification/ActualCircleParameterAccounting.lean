module
public import MCWDClassification.AnalyticBoundaryParameterTransition
public import MCWDClassification.MeromorphicSphericalCircleLength
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification

/-- Analyticity of the actual source circle parameter, by the existing
complex exponential power series and the genuine circleMap definition. -/
theorem analyticAt_circleMap_real_parameter (c : ℂ) (R t : ℝ) :
    AnalyticAt ℝ (circleMap c R) t := by
  have hline : AnalyticAt ℝ (fun s : ℝ => (s : ℂ)*Complex.I) t :=
    (Complex.ofRealCLM.analyticAt _).mul analyticAt_const
  have he : AnalyticAt ℝ Complex.exp ((t : ℂ)*Complex.I) :=
    (analyticAt_cexp (z := (t : ℂ)*Complex.I)).restrictScalars (𝕜 := ℝ)
  change AnalyticAt ℝ (fun s : ℝ => c + (R : ℂ)*Complex.exp ((s : ℂ)*Complex.I)) t
  exact analyticAt_const.add (analyticAt_const.mul (he.comp (f := fun s : ℝ => (s : ℂ)*Complex.I) hline))

/-- Concrete source-circle specialization of the derived local coordinate
and true-fibre spherical-speed equality. Circle analyticity and its
nonvanishing tangent are DERIVED from R>0, not additional inputs. -/
theorem exists_local_spherical_circle_parameter_accounting
    {F : ℂ → ℂ} (c : ℂ) {R t₀ : ℝ} (hR : 0 < R)
    (hF : AnalyticAt ℂ F (circleMap c R t₀))
    (hFd : deriv F (circleMap c R t₀) ≠ 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : AnalyticOnNhd ℂ e e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target) (hp : F (circleMap c R t₀) ∈ e.source)
    (haxis : ∀ᶠ t in 𝓝 t₀, (e (F (circleMap c R t))).re = 0) :
    let h : ℝ → ℝ := fun t => (e (F ((circleMap c R) t))).im
    let β : ℝ → ℂ := fun y => e.symm ((y : ℂ)*Complex.I)
    ∃ I : Set ℝ, IsOpen I ∧ t₀ ∈ I ∧ AnalyticOnNhd ℝ h I ∧
      (∀ t ∈ I, deriv h t ≠ 0) ∧
      (∀ t ∈ I, F ((circleMap c R) t) = β (h t)) ∧
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ I →
        (∫⁻ t in S, ‖deriv (fun s => NoWanderingDomains.stereoEmbed (F ((circleMap c R) s) : OnePoint ℂ)) t‖ₑ) =
          ∫⁻ y, ({t ∈ S | h t = y}.encard : ℝ≥0∞) *
            ENNReal.ofReal (2 * ‖deriv β y‖ / (1 + ‖β y‖ ^ 2)) := by
  have hd : deriv (circleMap c R) t₀ ≠ 0 := by
    intro hzero
    have hh := congrArg norm hzero
    rw [(hasDerivAt_circleMap c R t₀).deriv, norm_mul, norm_circleMap_zero,
      Complex.norm_I, mul_one, norm_zero] at hh
    exact (abs_pos.mpr hR.ne').ne' hh
  exact exists_local_spherical_boundary_parameter_accounting
    (analyticAt_circleMap_real_parameter c R t₀) hd hF hFd e he hei hp haxis

end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Local accounting for the EXACT original spherical density on an
actual meromorphic source circle. The real transition, its nonzero
Jacobian, source regularity and true parameter fibre formula are derived.
This is ready for the existing circleL restricted-angular speed identity;
no global target edge partition or total layer-length equality is claimed. -/
theorem exists_local_actual_circle_density_parameter_accounting
    (f : PlaneMeromorphicMap) (c : ℂ) {R t₀ : ℝ} (hR : 0 < R)
    (hreg : circleMap c R t₀ ∈ f.regularSet)
    (hFd : deriv f.representative (circleMap c R t₀) ≠ 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : AnalyticOnNhd ℂ e e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (hp : f.representative (circleMap c R t₀) ∈ e.source)
    (haxis : ∀ᶠ t in 𝓝 t₀, (e (f.representative (circleMap c R t))).re = 0) :    let h : ℝ → ℝ := fun t => (e ((f.representative) ((circleMap c R) t))).im
    let β : ℝ → ℂ := fun y => e.symm ((y : ℂ)*Complex.I)
    ∃ I : Set ℝ, IsOpen I ∧ t₀ ∈ I ∧ AnalyticOnNhd ℝ h I ∧
      (∀ t ∈ I, deriv h t ≠ 0) ∧
      (∀ t ∈ I, (f.representative) ((circleMap c R) t) = β (h t)) ∧
      (∀ t ∈ I, circleMap c R t ∈ f.regularSet) ∧
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ I →
        (∫⁻ t in S, ENNReal.ofReal |R| * ENNReal.ofReal (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) (circleMap c R t))) =
          ∫⁻ y, ({t ∈ S | h t = y}.encard : ℝ≥0∞) *
            ENNReal.ofReal (2 * ‖deriv β y‖ / (1 + ‖β y‖ ^ 2)) := by
  let h : ℝ → ℝ := fun t => (e (f.representative (circleMap c R t))).im
  let β : ℝ → ℂ := fun y => e.symm ((y : ℂ)*Complex.I)
  obtain ⟨I₀, hIo, htI, hh, hd, hcoords, haccount⟩ :=
    MCWDClassification.exists_local_spherical_circle_parameter_accounting
      c hR (f.analyticOnNhd_regularSet _ hreg) hFd e he hei hp haxis
  let I := I₀ ∩ circleMap c R ⁻¹' f.regularSet
  have hIopen : IsOpen I := hIo.inter (f.isOpen_regularSet.preimage (continuous_circleMap c R))
  refine ⟨I, hIopen, ⟨htI, hreg⟩, hh.mono inter_subset_left,
    (fun t ht => hd t ht.1), (fun t ht => hcoords t ht.1), (fun _ ht => ht.2), ?_⟩
  intro S hS hSI
  calc
    _ = ∫⁻ t in S, ‖deriv (fun s => NoWanderingDomains.stereoEmbed
        (f.representative (circleMap c R s) : OnePoint ℂ)) t‖ₑ := by
      apply setLIntegral_congr_fun hS
      intro t ht
      have htreg : circleMap c R t ∈ f.regularSet := (hSI ht).2
      have hsame : (fun s => NoWanderingDomains.stereoEmbed
          (FunctionTheory.meromorphicSphereValue f.representative (circleMap c R s))) =ᶠ[𝓝 t]
          fun s => NoWanderingDomains.stereoEmbed
            (f.representative (circleMap c R s) : OnePoint ℂ) := by
        filter_upwards [(continuous_circleMap c R).continuousAt.preimage_mem_nhds
          (f.isOpen_regularSet.mem_nhds htreg)] with s hs
        rw [FunctionTheory.meromorphicSphereValue_of_analytic hs]
      have hspeed := f.enorm_deriv_stereoSphereValue_circle c R t htreg
      rw [hsame.deriv_eq] at hspeed
      exact hspeed.symm
    _ = _ := haccount S hS (fun t ht => (hSI ht).1)

end WanderingDynamics.PlaneMeromorphicMap

