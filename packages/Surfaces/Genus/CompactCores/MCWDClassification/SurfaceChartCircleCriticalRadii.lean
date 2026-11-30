module
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import MCWDClassification.ProperSurfaceRegularChartDiscs
public import MCWDClassification.RealAnalyticCriticalValueSelection
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The parametrized boundary of a closed round chart disc is continuous
on the entire real parameter line. -/
theorem continuous_surface_chart_circle
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    (y : N) (r : ℝ) (hr : 0 ≤ r)
    (ht : closedBall (chartAt ℂ y y) r ⊆ (chartAt ℂ y).target) :
    Continuous (fun t : ℝ => (chartAt ℂ y).symm (circleMap (chartAt ℂ y y) r t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((chartAt ℂ y).continuousAt_symm
    (ht (sphere_subset_closedBall (circleMap_mem_sphere _ hr t)))).comp
      (continuous_circleMap _ _).continuousAt

/-- Squared radius in a second surface chart is real analytic along a
round chart circle wherever that second chart applies. -/
theorem analyticAt_surface_chart_circle_squared_radius
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (a b : N) (r : ℝ) (hr : 0 ≤ r)
    (ht : closedBall (chartAt ℂ a a) r ⊆ (chartAt ℂ a).target)
    (t : ℝ)
    (hb : (chartAt ℂ a).symm (circleMap (chartAt ℂ a a) r t) ∈ (chartAt ℂ b).source) :
    AnalyticAt ℝ (fun θ : ℝ =>
      Complex.normSq ((chartAt ℂ b) ((chartAt ℂ a).symm
        (circleMap (chartAt ℂ a a) r θ)) - chartAt ℂ b b)) t := by
  have hcircle : AnalyticAt ℝ (circleMap (chartAt ℂ a a) r) t :=
    analyticOnNhd_circleMap _ _ t (mem_univ t)
  have hcoord := analyticOnNhd_fixed_surface_coordinates (id : N → N)
    mdifferentiable_id a b (circleMap (chartAt ℂ a a) r t)
    ⟨ht (sphere_subset_closedBall (circleMap_mem_sphere _ hr t)), hb⟩
  have hc : AnalyticAt ℝ (fun θ : ℝ => (chartAt ℂ b)
      ((chartAt ℂ a).symm (circleMap (chartAt ℂ a a) r θ))) t := by
    simpa only [Function.comp_def, id_eq] using hcoord.restrictScalars.comp hcircle
  have hs := hc.sub (analyticAt_const (v := chartAt ℂ b b))
  have hre := (Complex.reCLM.analyticAt _).comp hs
  have him := (Complex.imCLM.analyticAt _).comp hs
  convert (hre.mul hre).add (him.mul him) using 1
  rfl

/-- Critical squared radii along the part of a chart circle inside another
closed chart disc form a finite set on a compact parameter interval.
This is actual chart data for choosing transverse circle intersections;
it does not presuppose transversality or a finite bordered core. -/
theorem finite_surface_chart_circle_critical_radii
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (a b : N) (r R : ℝ) (hr : 0 ≤ r)
    (ht : closedBall (chartAt ℂ a a) r ⊆ (chartAt ℂ a).target)
    (hT : closedBall (chartAt ℂ b b) R ⊆ (chartAt ℂ b).target)
    (l u : ℝ) :
    let p := fun t : ℝ => (chartAt ℂ a).symm (circleMap (chartAt ℂ a a) r t)
    let D := (chartAt ℂ b).symm '' closedBall (chartAt ℂ b b) R
    let K := Icc l u ∩ p ⁻¹' D
    let v := fun t : ℝ => Complex.normSq ((chartAt ℂ b) (p t) - chartAt ℂ b b)
    (v '' {t ∈ K | deriv v t = 0}).Finite := by
  let p := fun t : ℝ => (chartAt ℂ a).symm (circleMap (chartAt ℂ a a) r t)
  let D := (chartAt ℂ b).symm '' closedBall (chartAt ℂ b b) R
  let K := Icc l u ∩ p ⁻¹' D
  let v := fun t : ℝ => Complex.normSq ((chartAt ℂ b) (p t) - chartAt ℂ b b)
  have hpc : Continuous p := continuous_surface_chart_circle a r hr ht
  have hDc : IsCompact D := (isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ b).continuousOn_symm.mono hT)
  have hK : IsCompact K := isCompact_Icc.inter_right (hDc.isClosed.preimage hpc)
  apply finite_real_analytic_critical_values_on_compact v K hK
  intro t htk
  obtain ⟨z, hz, hze⟩ := htk.2
  have hbs : p t ∈ (chartAt ℂ b).source :=
    hze ▸ (chartAt ℂ b).map_target (hT hz)
  exact analyticAt_surface_chart_circle_squared_radius a b r hr ht t hbs

#print axioms continuous_surface_chart_circle
#print axioms analyticAt_surface_chart_circle_squared_radius
#print axioms finite_surface_chart_circle_critical_radii
end MCWDClassification
