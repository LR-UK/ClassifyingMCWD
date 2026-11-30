module
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import MCWDClassification.RoundCircleTransverseLevelCoordinate
public import MCWDClassification.ProperSurfaceFiniteChartCircleFamily
public import MCWDClassification.SurfaceChartDiscHalfPlaneCoordinate
public import MCWDClassification.HalfPlaneUnionCornerCoordinate

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Complex
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- At an actual transverse intersection of two selected chart circles,
the two chart-disc sides have a common real coordinate. The regularity
premise is exactly the circle-parametrized condition used in the
finite selection, not a supplied local corner chart. -/
theorem exists_surface_two_chart_disc_coordinate
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (a b x : N) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (ht : closedBall (chartAt ℂ a a) r ⊆ (chartAt ℂ a).target)
    (hT : closedBall (chartAt ℂ b b) s ⊆ (chartAt ℂ b).target)
    (hxa : x ∈ surfaceChartCircle a r) (hxb : x ∈ surfaceChartCircle b s)
    (hreg : surfaceChartCircleRegularValue a r b s) :
    ∃ q : OpenPartialHomeomorph N ℂ, x ∈ q.source ∧ q x = 0 ∧
      ∀ z ∈ q.source,
        (z ∈ (chartAt ℂ a).symm '' ball (chartAt ℂ a a) r ↔ 0 < (q z).re) ∧
        (z ∈ (chartAt ℂ b).symm '' ball (chartAt ℂ b b) s ↔ 0 < (q z).im) := by
  let c := chartAt ℂ a
  let d := chartAt ℂ b
  have hxc : x ∈ c.source := by
    obtain ⟨v, hv, rfl⟩ := hxa
    exact c.map_target (ht (sphere_subset_closedBall hv))
  have hxd : x ∈ d.source := by
    obtain ⟨v, hv, rfl⟩ := hxb
    exact d.map_target (hT (sphere_subset_closedBall hv))
  have hcx : c x ∈ sphere (c a) r := by
    obtain ⟨v, hv, he⟩ := hxa
    rw [← he, c.right_inv (ht (sphere_subset_closedBall hv))]
    exact hv
  have hdx : d x ∈ sphere (d b) s := by
    obtain ⟨v, hv, he⟩ := hxb
    rw [← he, d.right_inv (hT (sphere_subset_closedBall hv))]
    exact hv
  have hcxt : c x ∈ c.target := c.map_source hxc
  have hdxnorm : ‖d x - d b‖ = s := by
    simpa only [mem_sphere, dist_eq_norm] using hdx
  obtain ⟨θ, hθ, hθx⟩ : ∃ θ ∈ Ioc 0 (2 * Real.pi), circleMap (c a) r θ = c x := by
    have hmem : c x ∈ circleMap (c a) r '' Ioc 0 (2 * Real.pi) := by
      rw [image_circleMap_Ioc, abs_of_pos hr]
      exact hcx
    exact hmem
  let g := fun z : ℂ => s^2 - normSq (d (c.symm z) - d b)
  have hH : AnalyticAt ℂ (fun z : ℂ => d (c.symm z)) (c x) := by
    have hcoord := analyticOnNhd_fixed_surface_coordinates (id : N → N)
      mdifferentiable_id a b (c x) ⟨hcxt, by
        change c.symm (c x) ∈ d.source
        rw [c.left_inv hxc]
        exact hxd⟩
    simpa only [Function.comp_def, id_eq, c, d] using hcoord
  have hnorm : AnalyticAt ℝ (fun z : ℂ => normSq (d (c.symm z) - d b)) (c x) := by
    have hsub := (hH.restrictScalars (𝕜 := ℝ)).sub (analyticAt_const (v := d b))
    have hre := (Complex.reCLM.analyticAt _).comp hsub
    have him := (Complex.imCLM.analyticAt _).comp hsub
    convert (hre.mul hre).add (him.mul him) using 1
    rfl
  have hg : AnalyticAt ℝ g (c x) := analyticAt_const.sub hnorm
  have hg0 : g (c x) = 0 := by
    dsimp only [g]
    rw [c.left_inv hxc, normSq_eq_norm_sq, hdxnorm, sub_self]
  let v := fun t : ℝ => normSq (d (c.symm (circleMap (c a) r t)) - d b)
  have hrv : deriv v θ ≠ 0 := hreg θ ⟨hθ.1.le, hθ.2⟩
    (by
      change c.symm (circleMap (c a) r θ) ∈ surfaceChartCircle b s
      rw [hθx, c.left_inv hxc]
      exact hxb)
  have hrg : deriv (fun t : ℝ => g (circleMap (c a) r t)) θ ≠ 0 := by
    change deriv (fun t : ℝ => s^2 - v t) θ ≠ 0
    rw [deriv_const_sub]
    exact neg_ne_zero.mpr hrv
  obtain ⟨e, hxe, he0, he⟩ :=
    exists_round_circle_transverse_level_coordinate (c a) (c x) r θ hr hcx hθx g hg hg0 hrg
  let q0 := c.trans e
  let q := q0.restrOpen d.source d.open_source
  have hxq : x ∈ q.source := ⟨⟨hxc, hxe⟩, hxd⟩
  refine ⟨q, hxq, he0, ?_⟩
  intro z hz
  have hza : z ∈ c.source := hz.1.1
  have hzb : z ∈ d.source := hz.2
  have hze : c z ∈ e.source := hz.1.2
  have hba : z ∈ c.symm '' ball (c a) r ↔ c z ∈ ball (c a) r := by
    rw [c.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans ht)]
    exact and_iff_right hza
  have hbb : z ∈ d.symm '' ball (d b) s ↔ d z ∈ ball (d b) s := by
    rw [d.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans hT)]
    exact and_iff_right hzb
  refine ⟨hba.trans (he (c z) hze).1, ?_⟩
  change z ∈ d.symm '' ball (d b) s ↔ 0 < (e (c z)).im
  rw [(he (c z) hze).2, hbb]
  change dist (d z) (d b) < s ↔ 0 < s^2 - normSq (d (c.symm (c z)) - d b)
  rw [c.left_inv hza, normSq_eq_norm_sq, dist_eq_norm]
  constructor <;> intro h <;> nlinarith [norm_nonneg (d z - d b)]

/-- The union of two actual transversely meeting chart discs has a
half-plane coordinate on the ambient surface. -/
theorem exists_surface_two_chart_disc_union_halfplane_coordinate
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (a b x : N) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (ht : closedBall (chartAt ℂ a a) r ⊆ (chartAt ℂ a).target)
    (hT : closedBall (chartAt ℂ b b) s ⊆ (chartAt ℂ b).target)
    (hxa : x ∈ surfaceChartCircle a r) (hxb : x ∈ surfaceChartCircle b s)
    (hreg : surfaceChartCircleRegularValue a r b s) :
    ∃ q : OpenPartialHomeomorph N ℂ, x ∈ q.source ∧
      ∀ z ∈ q.source,
        z ∈ ((chartAt ℂ a).symm '' ball (chartAt ℂ a a) r ∪
          (chartAt ℂ b).symm '' ball (chartAt ℂ b b) s) ↔ 0 < (q z).re := by
  obtain ⟨e, hxe, he0, he⟩ :=
    exists_surface_two_chart_disc_coordinate a b x r s hr hs ht hT hxa hxb hreg
  obtain ⟨q, hxq, _, _, hq⟩ := exists_right_halfplane_coordinate_of_positive_union e
    ((chartAt ℂ a).symm '' ball (chartAt ℂ a a) r ∪
      (chartAt ℂ b).symm '' ball (chartAt ℂ b b) s) x hxe he0
    (fun z hz => or_congr (he z hz).1 (he z hz).2)
  exact ⟨q, hxq, hq⟩

#print axioms exists_surface_two_chart_disc_coordinate
#print axioms exists_surface_two_chart_disc_union_halfplane_coordinate
end MCWDClassification
