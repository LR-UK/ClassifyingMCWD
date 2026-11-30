module
public import MCWDClassification.RealChartClosedArcGeometry
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Tactic.Ring

@[expose] public section
open Set Function Metric Topology
noncomputable section
namespace MCWDClassification

/-- The actual inverse-chart interval has its literal unit-interval
parametrisation. Both the closed carrier and its open interior are
retained exactly; the endpoints are not replaced by abstract witnesses. -/
theorem real_chart_closed_interval_unit_parameterisation
    {K : Type*} [TopologicalSpace K]
    (e : OpenPartialHomeomorph K ℝ) (a b : ℝ) (hab : a < b)
    (hI : Icc a b ⊆ e.target) :
    let γ : ℝ → K := fun t => e.symm (a+(b-a)*t)
    ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ 0 = e.symm a ∧ γ 1 = e.symm b ∧
      γ '' Icc 0 1 = e.symm '' Icc a b ∧
      γ '' Ioo 0 1 = e.symm '' Ioo a b := by
  let L : ℝ → ℝ := fun t => a+(b-a)*t
  have hL : L = (AffineMap.lineMap a b : ℝ → ℝ) := by
    funext t
    simp only [L,AffineMap.lineMap_apply_module]
    ring
  have hLI : L '' Icc 0 1 = Icc a b := by
    rw [hL,←segment_eq_image_lineMap,segment_eq_Icc hab.le]
  have hLO : L '' Ioo 0 1 = Ioo a b := by
    rw [hL,←openSegment_eq_image_lineMap,openSegment_eq_Ioo hab]
  have hLm : MapsTo L (Icc 0 1) (Icc a b) := by
    rw [mapsTo_iff_image_subset,hLI]
  have hLc : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  refine ⟨e.symm.continuousOn.comp hLc.continuousOn (fun _ ht => hI (hLm ht)),?_,?_,?_,?_,?_⟩
  · intro s hs t ht hst
    have hval : L s = L t := e.symm.injOn (hI (hLm hs)) (hI (hLm ht)) hst
    exact mul_left_cancel₀ (sub_pos.mpr hab).ne' (add_left_cancel hval)
  · simp only [mul_zero,add_zero]
  · have heq : a+(b-a)*(1 : ℝ) = b := by ring
    change e.symm (a+(b-a)*(1 : ℝ)) = e.symm b
    rw [heq]
  · change (e.symm ∘ L) '' Icc 0 1 = e.symm '' Icc a b
    rw [image_comp,hLI]
  · change (e.symm ∘ L) '' Ioo 0 1 = e.symm '' Ioo a b
    rw [image_comp,hLO]
end MCWDClassification
