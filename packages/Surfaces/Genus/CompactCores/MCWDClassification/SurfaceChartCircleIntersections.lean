module
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import MCWDClassification.SurfaceChartCircleCriticalRadii
public import MCWDClassification.RealAnalyticRegularLevelFiniteness

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The noncritical squared-radius condition gives finitely many actual
intersection points of the two chart circles. The proof uses compact
parameter intervals and the existing full-circle parametrization. -/
theorem finite_surface_chart_circle_intersection_of_regular_radius
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (a b : N) (r s : ℝ) (hr : 0 ≤ r)
    (ht : closedBall (chartAt ℂ a a) r ⊆ (chartAt ℂ a).target)
    (hS : closedBall (chartAt ℂ b b) s ⊆ (chartAt ℂ b).target)
    (hreg : ∀ t ∈ Icc 0 (2 * Real.pi),
      (chartAt ℂ a).symm (circleMap (chartAt ℂ a a) r t) ∈
        (chartAt ℂ b).symm '' sphere (chartAt ℂ b b) s →
      deriv (fun θ : ℝ => Complex.normSq ((chartAt ℂ b)
        ((chartAt ℂ a).symm (circleMap (chartAt ℂ a a) r θ)) - chartAt ℂ b b)) t ≠ 0) :
    (((chartAt ℂ a).symm '' sphere (chartAt ℂ a a) r) ∩
      ((chartAt ℂ b).symm '' sphere (chartAt ℂ b b) s)).Finite := by
  let p := fun t : ℝ => (chartAt ℂ a).symm (circleMap (chartAt ℂ a a) r t)
  let C := (chartAt ℂ b).symm '' sphere (chartAt ℂ b b) s
  let K := Icc 0 (2 * Real.pi) ∩ p ⁻¹' C
  let v := fun t : ℝ => Complex.normSq ((chartAt ℂ b) (p t) - chartAt ℂ b b)
  have hpc : Continuous p := continuous_surface_chart_circle a r hr ht
  have hCc : IsCompact C := (isCompact_sphere _ _).image_of_continuousOn
    ((chartAt ℂ b).continuousOn_symm.mono (sphere_subset_closedBall.trans hS))
  have hK : IsCompact K := isCompact_Icc.inter_right (hCc.isClosed.preimage hpc)
  have hv (t : ℝ) (htK : t ∈ K) : AnalyticAt ℝ v t := by
    obtain ⟨w, hw, hwe⟩ := htK.2
    have hpS : p t ∈ (chartAt ℂ b).source :=
      hwe ▸ (chartAt ℂ b).map_target (hS (sphere_subset_closedBall hw))
    exact analyticAt_surface_chart_circle_squared_radius a b r hr ht t hpS
  have hvalue (t : ℝ) (htK : t ∈ K) : v t = s ^ 2 := by
    obtain ⟨w, hw, hwe⟩ := htK.2
    change Complex.normSq ((chartAt ℂ b) (p t) - chartAt ℂ b b) = s ^ 2
    rw [← hwe, (chartAt ℂ b).right_inv (hS (sphere_subset_closedBall hw)),
      Complex.normSq_eq_norm_sq, ← dist_eq_norm, mem_sphere.mp hw]
  have hfin := finite_real_analytic_regular_level_on_compact v K hK hv (s ^ 2)
    (fun t htK _ => hreg t htK.1 htK.2)
  have hKfin : K.Finite := hfin.subset (fun t htK => ⟨htK, hvalue t htK⟩)
  apply (hKfin.image p).subset
  rintro z ⟨⟨w, hw, hwz⟩, hzC⟩
  have hwIm : w ∈ circleMap (chartAt ℂ a a) r '' Ioc 0 (2 * Real.pi) := by
    rw [image_circleMap_Ioc, abs_of_nonneg hr]
    exact hw
  obtain ⟨t, htI, htw⟩ := hwIm
  have hpt : p t = z := by
    change (chartAt ℂ a).symm (circleMap (chartAt ℂ a a) r t) = z
    rw [htw]
    exact hwz
  refine ⟨t, ⟨⟨htI.1.le, htI.2⟩, ?_⟩, hpt⟩
  change p t ∈ C
  rw [hpt]
  exact hzC

#print axioms finite_surface_chart_circle_intersection_of_regular_radius
end MCWDClassification
