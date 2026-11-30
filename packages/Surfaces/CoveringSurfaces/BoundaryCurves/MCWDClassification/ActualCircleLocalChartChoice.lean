module
public import MCWDClassification.ActualCirclePhysicalMultiplicityLength
public import MCWDClassification.NoncriticalAnalyticBoundaryImages

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Construct a genuine analytic target chart for the ACTUAL mapped source
circle at a noncritical regular point. Both the chart and the mapped-axis
germ are derived from the source circle and the actual conformal inverse;
no target curve/chart/axis-germ hypothesis is supplied. -/
theorem exists_actual_mapped_circle_analytic_chart
    (f : PlaneMeromorphicMap) (c : ℂ) {R t₀ : ℝ} (hR : 0 < R)
    (hreg : circleMap c R t₀ ∈ f.regularSet)
    (hFd : deriv f.representative (circleMap c R t₀) ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      f.representative (circleMap c R t₀) ∈ e.source ∧
      e (f.representative (circleMap c R t₀)) = 0 ∧
      ∀ᶠ t in 𝓝 t₀, (e (f.representative (circleMap c R t))).re = 0 := by
  let p := circleMap c R t₀
  have hf : AnalyticAt ℂ f.representative p := f.analyticOnNhd_regularSet _ hreg
  have hfK : AnalyticOnNhd ℂ f.representative {p} := by
    intro z hz
    simpa only [mem_singleton_iff.mp hz] using hf
  have hi : InjOn f.representative {p} := by
    intro z hz w hw _
    exact (mem_singleton_iff.mp hz).trans (mem_singleton_iff.mp hw).symm
  have hdK : ∀ z ∈ ({p} : Set ℂ), deriv f.representative z ≠ 0 := by
    intro z hz
    simpa only [mem_singleton_iff.mp hz] using hFd
  obtain ⟨q, hpq, hqf, hqa, hqi⟩ :=
    FunctionTheory.exists_conformal_neighbourhood_of_compact_injective
      isCompact_singleton hfK hi hdK
  have hcircle : FunctionTheory.HasRegularAnalyticArcAt (Metric.sphere c R) p :=
    FunctionTheory.hasRegularAnalyticArcAt_sphere hR (circleMap_mem_sphere c hR.le t₀)
  have hG := MCWDClassification.hasRegularAnalyticArcAt_image_conformal_chart
    q (hpq (mem_singleton p)) hqa hqi hcircle
  rw [hqf] at hG
  obtain ⟨e, hpe, he, hei, he0, haxis⟩ := hG
  refine ⟨e, he, hei, hpe, he0, ?_⟩
  have hsource : ∀ᶠ t in 𝓝 t₀, circleMap c R t ∈ q.source :=
    (continuous_circleMap c R).continuousAt.preimage_mem_nhds
      (q.open_source.mem_nhds (hpq (mem_singleton p)))
  have htarget : ∀ᶠ t in 𝓝 t₀, f.representative (circleMap c R t) ∈ e.source :=
    (hf.continuousAt.comp (f := circleMap c R) (continuous_circleMap c R).continuousAt).preimage_mem_nhds
      (e.open_source.mem_nhds hpe)
  filter_upwards [hsource, htarget] with t htq hte
  exact (haxis _ hte).mp ⟨circleMap c R t, ⟨circleMap_mem_sphere c hR.le t, htq⟩, rfl⟩

/-- A fully derived LOCAL actual original-density/physical-multiplicity
accounting chart. Starting only with the actual noncritical regular circle
point, construct the target chart, axis germ, analytic real transition,
source partition, exact Jacobian and parameter/source-point fibre bijection.
The global coherent target-edge partition and total side sum remain separate. -/
theorem exists_actual_circle_local_physical_accounting_chart
    (f : PlaneMeromorphicMap) (c : ℂ) {R t₀ : ℝ} (hR : 0 < R)
    (ht₀ : t₀ ∈ Ioo (-Real.pi) Real.pi)
    (hreg : circleMap c R t₀ ∈ f.regularSet)
    (hFd : deriv f.representative (circleMap c R t₀) ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      f.representative (circleMap c R t₀) ∈ e.source ∧
      e (f.representative (circleMap c R t₀)) = 0 ∧
    let h : ℝ → ℝ := fun t => (e (f.representative (circleMap c R t))).im
    let β : ℝ → ℂ := fun y => e.symm ((y : ℂ)*Complex.I)
    let J : Set ℝ := {y | (y : ℂ)*Complex.I ∈ e.target}
    ∃ I : Set ℝ, IsOpen I ∧ t₀ ∈ I ∧ I ⊆ Ioo (-Real.pi) Real.pi ∧
      AnalyticOnNhd ℝ h I ∧ (∀ t ∈ I, deriv h t ≠ 0) ∧
      (∀ t ∈ I, f.representative (circleMap c R t) = β (h t)) ∧
      (∀ t ∈ I, circleMap c R t ∈ f.regularSet ∧
        f.representative (circleMap c R t) ∈ e.source ∧
        (e (f.representative (circleMap c R t))).re = 0) ∧
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ I →
        (∫⁻ t in S, ENNReal.ofReal |R| * ENNReal.ofReal
          (NoWanderingDomains.sphericalDeriv
            (FunctionTheory.meromorphicSphereValue f.representative) (circleMap c R t))) =
          ∫⁻ y in J,
            ({z ∈ circleMap c R '' S | f.representative z = β y}.encard : ℝ≥0∞) *
              ENNReal.ofReal (2 * ‖deriv β y‖ / (1 + ‖β y‖ ^ 2)) := by
  obtain ⟨e, he, hei, hp, he0, haxis⟩ :=
    f.exists_actual_mapped_circle_analytic_chart c hR hreg hFd
  refine ⟨e, he, hei, hp, he0, ?_⟩
  exact f.exists_local_actual_circle_physical_multiplicity_accounting
    c hR ht₀ hreg hFd e he hei hp haxis

end WanderingDynamics.PlaneMeromorphicMap

