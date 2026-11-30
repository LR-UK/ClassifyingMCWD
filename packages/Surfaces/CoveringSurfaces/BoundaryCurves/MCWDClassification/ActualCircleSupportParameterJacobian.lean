module
public import MCWDClassification.ActualCirclePhysicalMultiplicityLength
@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- One retained physical target chart accounts for an ARBITRARY measurable
actual circle support, even across many source branches. Its real analytic
transition and nonzero Jacobian are derived pointwise from the existing
local circle theorem, then the checked noninjective 1D substitution counts
actual source points. No interval atlas or parameter partition is assumed. -/
theorem circle_density_measurable_support_physical_accounting
    (f : PlaneMeromorphicMap) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (S : Set ℝ) (hS : MeasurableSet S) (hSang : S ⊆ Ioo (-Real.pi) Real.pi)
    (hreg : ∀ t ∈ S,circleMap c R t ∈ f.regularSet)
    (hFd : ∀ t ∈ S,deriv f.representative (circleMap c R t) ≠ 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : AnalyticOnNhd ℂ e e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (hsource : ∀ t ∈ S,f.representative (circleMap c R t) ∈ e.source)
    (haxis : ∀ t ∈ S,∀ᶠ u in 𝓝 t,(e (f.representative (circleMap c R u))).re = 0) :
    let h : ℝ → ℝ := fun t => (e (f.representative (circleMap c R t))).im
    let β : ℝ → ℂ := fun v => e.symm ((v : ℂ)*Complex.I)
    let J : Set ℝ := {v | (v : ℂ)*Complex.I ∈ e.target}
    AnalyticOnNhd ℝ h S ∧ (∀ t ∈ S,deriv h t ≠ 0) ∧
    (∫⁻ t in S,ENNReal.ofReal |R| * ENNReal.ofReal
      (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) (circleMap c R t))) =
      ∫⁻ v in J,({p ∈ circleMap c R '' S | f.representative p = β v}.encard : ℝ≥0∞) *
        ENNReal.ofReal (2 * ‖deriv β v‖ / (1 + ‖β v‖^2)) := by
  classical
  let h : ℝ → ℝ := fun t => (e (f.representative (circleMap c R t))).im
  let β : ℝ → ℂ := fun v => e.symm ((v : ℂ)*Complex.I)
  let J : Set ℝ := {v | (v : ℂ)*Complex.I ∈ e.target}
  have hlocal (t : ℝ) (ht : t ∈ S) :=
    f.exists_local_actual_circle_density_parameter_accounting c hR (hreg t ht) (hFd t ht)
      e he hei (hsource t ht) (haxis t ht)
  have hh : AnalyticOnNhd ℝ h S := by
    intro t ht
    obtain ⟨I,_,htI,hh,_,_,_,_⟩ := hlocal t ht
    exact hh t htI
  have hd : ∀ t ∈ S,deriv h t ≠ 0 := by
    intro t ht
    obtain ⟨I,_,htI,_,hd,_,_,_⟩ := hlocal t ht
    exact hd t htI
  have haxs (t : ℝ) (ht : t ∈ S) : (e (f.representative (circleMap c R t))).re = 0 :=
    (haxis t ht).self_of_nhds
  have hcoord (t : ℝ) (ht : t ∈ S) :
      e (f.representative (circleMap c R t)) = (h t : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [h,haxs t ht]
  have hβ : ∀ t ∈ S,DifferentiableAt ℝ β (h t) := by
    intro t ht
    have htarget : (h t : ℂ)*Complex.I ∈ e.target := hcoord t ht ▸ e.map_source (hsource t ht)
    have hline : AnalyticAt ℝ (fun v : ℝ => (v : ℂ)*Complex.I) (h t) :=
      (Complex.ofRealCLM.analyticAt _).mul analyticAt_const
    exact (((hei _ htarget).restrictScalars (𝕜 := ℝ)).comp
      (f := fun v : ℝ => (v : ℂ)*Complex.I) hline).differentiableAt
  have haccount := MCWDClassification.spherical_curve_speed_lintegral_eq_parameter_fibre_count hS hh hd β hβ
  have hreal :
      (∫⁻ t in S,ENNReal.ofReal |R| * ENNReal.ofReal
        (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) (circleMap c R t))) =
      ∫⁻ v,({t ∈ S | h t = v}.encard : ℝ≥0∞) *
        ENNReal.ofReal (2 * ‖deriv β v‖ / (1 + ‖β v‖^2)) := by
    refine (setLIntegral_congr_fun hS ?_).trans haccount
    intro t ht
    obtain ⟨I,hIo,htI,_,_,hcoords,hregs,_⟩ := hlocal t ht
    have hsame : (fun u => NoWanderingDomains.stereoEmbed
        (FunctionTheory.meromorphicSphereValue f.representative (circleMap c R u))) =ᶠ[𝓝 t]
        (fun u => NoWanderingDomains.stereoEmbed (β (h u) : OnePoint ℂ)) := by
      filter_upwards [hIo.mem_nhds htI] with u hu
      rw [FunctionTheory.meromorphicSphereValue_of_analytic (hregs u hu),hcoords u hu]
    exact (f.enorm_deriv_stereoSphereValue_circle c R t (hreg t ht)).symm.trans
      (congrArg (fun v => ‖v‖ₑ) hsame.deriv_eq)
  refine ⟨hh,hd,?_⟩
  have hJm : MeasurableSet J :=
    (e.open_target.preimage (show Continuous (fun v : ℝ => (v : ℂ)*Complex.I) by fun_prop)).measurableSet
  rw [hreal,← lintegral_indicator hJm]
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ J
  · rw [indicator_of_mem hv]
    rw [MCWDClassification.circle_parameter_fibre_encard_eq_actual_source_fibre c hR
      f.representative S hSang e hsource haxs v hv]
  · rw [indicator_of_notMem hv]
    have hempty : {t ∈ S | h t = v} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have htarget : (h t : ℂ)*Complex.I ∈ e.target := hcoord t ht.1 ▸ e.map_source (hsource t ht.1)
      exact hv (ht.2 ▸ htarget)
    change ({t ∈ S | h t = v}.encard : ℝ≥0∞) * _ = 0
    simp only [hempty,encard_empty,ENat.toENNReal_zero,zero_mul]

end WanderingDynamics.PlaneMeromorphicMap
