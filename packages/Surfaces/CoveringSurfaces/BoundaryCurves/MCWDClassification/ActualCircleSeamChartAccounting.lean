module
public import MCWDClassification.ActualCircleLocalChartChoice

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Extend the checked local physical formula to ANY chart centre, including
both angular seam endpoints. Only the actual measurable SOURCE piece S is
restricted to the original fundamental interval; no seam neighbourhood is
removed. The retained target chart and density normalization are unchanged. -/
theorem exists_local_circle_physical_accounting_arbitrary_centre
    (f : PlaneMeromorphicMap) (c : ℂ) {R t₀ : ℝ} (hR : 0 < R)
    (hreg : circleMap c R t₀ ∈ f.regularSet)
    (hFd : deriv f.representative (circleMap c R t₀) ≠ 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : AnalyticOnNhd ℂ e e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (hp : f.representative (circleMap c R t₀) ∈ e.source)
    (haxis : ∀ᶠ t in 𝓝 t₀, (e (f.representative (circleMap c R t))).re = 0) :
    let h : ℝ → ℝ := fun t => (e (f.representative (circleMap c R t))).im
    let β : ℝ → ℂ := fun y => e.symm ((y : ℂ)*Complex.I)
    let J : Set ℝ := {y | (y : ℂ)*Complex.I ∈ e.target}
    ∃ I : Set ℝ, IsOpen I ∧ t₀ ∈ I ∧
      AnalyticOnNhd ℝ h I ∧ (∀ t ∈ I, deriv h t ≠ 0) ∧
      (∀ t ∈ I, f.representative (circleMap c R t) = β (h t)) ∧
      (∀ t ∈ I, circleMap c R t ∈ f.regularSet ∧
        f.representative (circleMap c R t) ∈ e.source ∧
        (e (f.representative (circleMap c R t))).re = 0) ∧
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ I → S ⊆ Ioo (-Real.pi) Real.pi →
        (∫⁻ t in S, ENNReal.ofReal |R| * ENNReal.ofReal
          (NoWanderingDomains.sphericalDeriv
            (FunctionTheory.meromorphicSphereValue f.representative) (circleMap c R t))) =
          ∫⁻ y in J,
            ({z ∈ circleMap c R '' S | f.representative z = β y}.encard : ℝ≥0∞) *
              ENNReal.ofReal (2 * ‖deriv β y‖ / (1 + ‖β y‖ ^ 2)) := by
  let h : ℝ → ℝ := fun t => (e (f.representative (circleMap c R t))).im
  let β : ℝ → ℂ := fun y => e.symm ((y : ℂ)*Complex.I)
  let J : Set ℝ := {y | (y : ℂ)*Complex.I ∈ e.target}
  obtain ⟨I₀, hIo, htI, hh, hd, hcoords, hregI, haccount⟩ :=
    f.exists_local_actual_circle_density_parameter_accounting c hR hreg hFd e he hei hp haxis
  have hmap : ∀ᶠ t in 𝓝 t₀, f.representative (circleMap c R t) ∈ e.source :=
    ((f.analyticOnNhd_regularSet _ hreg).continuousAt.comp
      (continuous_circleMap c R).continuousAt).preimage_mem_nhds (e.open_source.mem_nhds hp)
  have hnear : ∀ᶠ t in 𝓝 t₀, f.representative (circleMap c R t) ∈ e.source ∧
      (e (f.representative (circleMap c R t))).re = 0 := by
    filter_upwards [hmap, haxis] with t htm hta
    exact ⟨htm, hta⟩
  obtain ⟨V, hV, hVo, htV⟩ := mem_nhds_iff.mp hnear
  let I := I₀ ∩ V
  have hIopen : IsOpen I := hIo.inter hVo
  refine ⟨I, hIopen, ⟨htI, htV⟩, hh.mono inter_subset_left,
    (fun t ht => hd t ht.1), (fun t ht => hcoords t ht.1), ?_, ?_⟩
  · intro t ht
    exact ⟨hregI t ht.1, (hV ht.2).1, (hV ht.2).2⟩
  · intro S hS hSI hSang
    have hsrc : ∀ t ∈ S, f.representative (circleMap c R t) ∈ e.source :=
      fun t ht => (hV (hSI ht).2).1
    have haxs : ∀ t ∈ S, (e (f.representative (circleMap c R t))).re = 0 :=
      fun t ht => (hV (hSI ht).2).2
    have hJm : MeasurableSet J := (e.open_target.preimage
      (Complex.continuous_ofReal.mul continuous_const)).measurableSet
    rw [haccount S hS (fun t ht => (hSI ht).1), ← lintegral_indicator hJm]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ J
    · rw [indicator_of_mem hy]
      have hcard := MCWDClassification.circle_parameter_fibre_encard_eq_actual_source_fibre
        c hR f.representative S hSang e hsrc haxs y hy
      rw [hcard]
    · rw [indicator_of_notMem hy]
      have hempty : {t ∈ S | h t = y} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have hcoord : e (f.representative (circleMap c R t)) = (h t : ℂ)*Complex.I := by
          apply Complex.ext <;> simp [h, haxs t ht.1]
        have htarget : (h t : ℂ)*Complex.I ∈ e.target :=
          hcoord ▸ e.map_source (hsrc t ht.1)
        exact hy (ht.2 ▸ htarget)
      change ({t ∈ S | h t = y}.encard : ℝ≥0∞) *
        ENNReal.ofReal (2 * ‖deriv β y‖ / (1 + ‖β y‖ ^ 2)) = 0
      simp only [hempty, encard_empty, ENat.toENNReal_zero, zero_mul]

/-- At any regular noncritical circle point, CONSTRUCT a local accounting
chart, even when the centre lies at ±pi. Source pieces remain restricted
to (-pi,pi), ensuring actual source-point fibre counting without duplicate
angular representatives. -/
theorem exists_actual_circle_physical_chart_arbitrary_centre
    (f : PlaneMeromorphicMap) (c : ℂ) {R t₀ : ℝ} (hR : 0 < R)
    (hreg : circleMap c R t₀ ∈ f.regularSet)
    (hFd : deriv f.representative (circleMap c R t₀) ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      f.representative (circleMap c R t₀) ∈ e.source ∧
      e (f.representative (circleMap c R t₀)) = 0 ∧    let h : ℝ → ℝ := fun t => (e (f.representative (circleMap c R t))).im
    let β : ℝ → ℂ := fun y => e.symm ((y : ℂ)*Complex.I)
    let J : Set ℝ := {y | (y : ℂ)*Complex.I ∈ e.target}
    ∃ I : Set ℝ, IsOpen I ∧ t₀ ∈ I ∧
      AnalyticOnNhd ℝ h I ∧ (∀ t ∈ I, deriv h t ≠ 0) ∧
      (∀ t ∈ I, f.representative (circleMap c R t) = β (h t)) ∧
      (∀ t ∈ I, circleMap c R t ∈ f.regularSet ∧
        f.representative (circleMap c R t) ∈ e.source ∧
        (e (f.representative (circleMap c R t))).re = 0) ∧
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ I → S ⊆ Ioo (-Real.pi) Real.pi →
        (∫⁻ t in S, ENNReal.ofReal |R| * ENNReal.ofReal
          (NoWanderingDomains.sphericalDeriv
            (FunctionTheory.meromorphicSphereValue f.representative) (circleMap c R t))) =
          ∫⁻ y in J,
            ({z ∈ circleMap c R '' S | f.representative z = β y}.encard : ℝ≥0∞) *
              ENNReal.ofReal (2 * ‖deriv β y‖ / (1 + ‖β y‖ ^ 2)) := by
  obtain ⟨e, he, hei, hp, he0, haxis⟩ :=
    f.exists_actual_mapped_circle_analytic_chart c hR hreg hFd
  refine ⟨e, he, hei, hp, he0, ?_⟩
  exact f.exists_local_circle_physical_accounting_arbitrary_centre
    c hR hreg hFd e he hei hp haxis

end WanderingDynamics.PlaneMeromorphicMap
