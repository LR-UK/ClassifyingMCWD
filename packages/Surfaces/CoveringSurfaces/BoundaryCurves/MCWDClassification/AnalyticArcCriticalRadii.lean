module
public import MCWDClassification.AnalyticArcCountableCharts
public import MCWDClassification.AnalyticParameterRadialSard

@[expose] public section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A set which is locally a regular analytic arc EVERYWHERE has one null
set of bad radii. At every intersection with a good circle, an ACTUAL
constructed chart parameterises the same arc with nonzero radial derivative.
The countable atlas is proved by Lindelof, never assumed. -/
theorem exists_null_critical_radii_of_regular_analytic_arcs
    {S : Set ℂ} (hS : ∀ p ∈ S, FunctionTheory.HasRegularAnalyticArcAt S p) :
    ∃ N : Set ℝ, volume N = 0 ∧ (0 : ℝ) ∈ N ∧
      ∀ r : ℝ, r ∉ N → ∀ p ∈ S, ‖p‖ = r →
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ),
        p ∈ e.source ∧ AnalyticOnNhd ℂ e e.source ∧
        AnalyticOnNhd ℂ e.symm e.target ∧
        (∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0) ∧
        (t : ℂ)*Complex.I ∈ e.target ∧ e.symm ((t : ℂ)*Complex.I) = p ∧
        DifferentiableAt ℝ (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ∧
        deriv (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0 := by
  classical
  obtain ⟨C,hC,hcover,hcharts⟩ := exists_countable_regular_analytic_arc_charts hS
  let T : OpenPartialHomeomorph ℂ ℂ → Set ℝ :=
    fun e => {t : ℝ | (t : ℂ)*Complex.I ∈ e.target}
  let α : OpenPartialHomeomorph ℂ ℂ → ℝ → ℂ :=
    fun e t => e.symm ((t : ℂ)*Complex.I)
  let ψ : OpenPartialHomeomorph ℂ ℂ → ℝ → ℝ :=
    fun e t => dist (α e t) (0 : ℂ)
  let Z : OpenPartialHomeomorph ℂ ℂ → Set ℝ :=
    fun e => ψ e '' {t ∈ T e | α e t ≠ 0 ∧ deriv (ψ e) t = 0}
  let N : Set ℝ := {0} ∪ ⋃ e ∈ C, Z e
  have hparam (e : OpenPartialHomeomorph ℂ ℂ) (he : e ∈ C) :
      AnalyticOnNhd ℝ (α e) (T e) :=
    (analytic_arc_chart_axis_parameterisation e (hcharts e he).2.1 (hcharts e he).2.2).1
  have hbad : volume (⋃ e ∈ C, Z e) = 0 := by
    apply (measure_biUnion_null_iff hC).mpr
    intro e he
    exact analytic_parameter_radial_critical_values_null (α e) (T e) (hparam e he)
  refine ⟨N,measure_union_null (by simp) hbad,Or.inl (mem_singleton 0),?_⟩
  intro r hr p hp hpr
  have hr0 : r ≠ 0 := by
    intro hz
    exact hr (Or.inl (mem_singleton_iff.mpr hz))
  have hp0 : p ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hpr
    exact hr0 hpr.symm
  obtain ⟨e,he,hpe⟩ := mem_iUnion₂.mp (hcover hp)
  obtain ⟨ha,hai,haxis⟩ := hcharts e he
  let t : ℝ := (e p).im
  have hre : (e p).re = 0 := (haxis p hpe).mp hp
  have hept : e p = (t : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [t,hre]
  have ht : t ∈ T e := by
    change (t : ℂ)*Complex.I ∈ e.target
    rw [←hept]
    exact e.map_source hpe
  have hα : α e t = p := by
    change e.symm ((t : ℂ)*Complex.I) = p
    rw [←hept]
    exact e.left_inv hpe
  have hα0 : α e t ≠ 0 := hα.symm ▸ hp0
  have hψ : ψ e t = r := by
    change dist (α e t) (0 : ℂ) = r
    rw [hα,dist_zero_right,hpr]
  have hdiff : DifferentiableAt ℝ (ψ e) t :=
    analytic_parameter_radial_distance_differentiableAt (hparam e he t ht) hα0
  have hderiv : deriv (ψ e) t ≠ 0 := by
    intro hz
    apply hr
    apply Or.inr
    exact mem_iUnion₂.mpr ⟨e,he,t,⟨ht,hα0,hz⟩,hψ⟩
  exact ⟨e,t,hpe,ha,hai,haxis,ht,hα,hdiff,hderiv⟩
end MCWDClassification
