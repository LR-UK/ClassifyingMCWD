module
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import MCWDClassification.ProperSurfaceRegularChartDiscs
public import MCWDClassification.External.DifferentialGeometry.Topology.Homology.Punctures.ChartDiskRetract

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- The actual round complex chart disc is an actual chart disk in
the reused real-manifold retraction API. The global real atlas is
obtained by the fixed real linear isometry from the complex plane to
Euclidean two-space. The images and centre are identified explicitly. -/
theorem exists_surface_chart_disc_chartDisk
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    (a : N) (r : ℝ) (hr : 0 < r)
    (ht : closedBall (chartAt ℂ a a) r ⊆ (chartAt ℂ a).target) :
    ∃ A : ChartedSpace (EuclideanSpace ℝ (Fin 2)) N,
      ∃ e : Disk 2 → N,
        @isChartDisk 2 N _ A e ∧
        range e = (chartAt ℂ a).symm '' closedBall (chartAt ℂ a a) r ∧
        e '' diskInterior 2 = (chartAt ℂ a).symm '' ball (chartAt ℂ a a) r ∧
        e (diskCenter 2) = a := by
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let φ := fun x : N => (chartAt ℂ x).trans L.toHomeomorph.toOpenPartialHomeomorph
  let A : ChartedSpace (EuclideanSpace ℝ (Fin 2)) N := {
    atlas := range φ
    chartAt := φ
    mem_chart_source := fun x => ⟨mem_chart_source ℂ x, mem_univ _⟩
    chart_mem_atlas := fun x => mem_range_self x }
  let := A
  let c := chartAt ℂ a
  let z0 := L (c a)
  have hEt : closedBall z0 r ⊆ (φ a).target := by
    intro w hw
    have hwc : L.symm w ∈ closedBall (c a) r := by
      rw [mem_closedBall, ← L.dist_map, L.apply_symm_apply]
      exact hw
    exact ⟨mem_univ _, ht hwc⟩
  let e : Disk 2 → N := fun v => (φ a).symm (z0 + r • (v : EuclideanSpace ℝ (Fin 2)))
  have he : isChartDisk e := ⟨φ a, z0, r, mem_range_self a, hr, hEt, fun _ => rfl⟩
  have hφs : (φ a).source = c.source := by
    ext z
    simp only [φ, c, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
  have hRange : range e = c.symm '' closedBall (c a) r := by
    ext z
    rw [mem_range_chartDisk_iff hr hEt (fun _ => rfl),
      c.symm_image_eq_source_inter_preimage ht]
    change (z ∈ (φ a).source ∧ ‖L (c z) - L (c a)‖ ≤ r) ↔
      z ∈ c.source ∧ dist (c z) (c a) ≤ r
    rw [hφs, ← L.map_sub, L.norm_map, dist_eq_norm]
  have hInt : e '' diskInterior 2 = c.symm '' ball (c a) r := by
    ext z
    rw [mem_image_diskInterior_iff hr hEt (fun _ => rfl),
      c.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans ht)]
    change (z ∈ (φ a).source ∧ ‖L (c z) - L (c a)‖ < r) ↔
      z ∈ c.source ∧ dist (c z) (c a) < r
    rw [hφs, ← L.map_sub, L.norm_map, dist_eq_norm]
  refine ⟨A, e, he, hRange, hInt, ?_⟩
  change c.symm (L.symm (z0 + r • (0 : EuclideanSpace ℝ (Fin 2)))) = a
  rw [smul_zero, add_zero, L.symm_apply_apply, c.left_inv (mem_chart_source ℂ a)]

#print axioms exists_surface_chart_disc_chartDisk
end MCWDClassification
