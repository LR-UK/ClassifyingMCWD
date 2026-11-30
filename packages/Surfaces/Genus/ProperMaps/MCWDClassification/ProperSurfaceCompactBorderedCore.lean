module
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import MCWDClassification.SurfaceTwoChartDiscCoordinates
public import MCWDClassification.SelectedChartDiscFrontierLocalStructure
public import MCWDClassification.AmbientHalfPlaneClosureCharts
public import MCWDClassification.ProperSurfaceRegularFiniteChartCover

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The actual selected finite disc union has ambient half-plane
coordinates at every frontier point: one circle uses its Cayley
coordinate, while two circles use the proved transverse corner chart. -/
theorem selected_chart_disc_union_boundary_halfplane_coordinates
    {M N ι : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    {f : M → N} {center : ι → N} {lower upper : ι → ℝ} {s : Finset ι}
    (S : SurfaceChartCircleSelection f center lower upper s)
    (hlo : ∀ i ∈ s, 0 ≤ lower i)
    (ht : ∀ i ∈ s, closedBall (chartAt ℂ (center i) (center i)) (upper i) ⊆
      (chartAt ℂ (center i)).target) :
    let Ω := ⋃ i ∈ s, (chartAt ℂ (center i)).symm ''
      ball (chartAt ℂ (center i) (center i)) (S.radius i)
    ∀ x ∈ frontier Ω, ∃ e : OpenPartialHomeomorph N ℂ, x ∈ e.source ∧
      ∀ z ∈ e.source, z ∈ Ω ↔ 0 < (e z).re := by
  classical
  let B := fun i => (chartAt ℂ (center i)).symm ''
    ball (chartAt ℂ (center i) (center i)) (S.radius i)
  let Ω := ⋃ i ∈ s, B i
  have hpos (i : ι) (hi : i ∈ s) : 0 < S.radius i :=
    lt_of_le_of_lt (hlo i hi) (S.bounds i hi).1
  have htarget (i : ι) (hi : i ∈ s) :
      closedBall (chartAt ℂ (center i) (center i)) (S.radius i) ⊆
        (chartAt ℂ (center i)).target :=
    (closedBall_subset_closedBall (S.bounds i hi).2.le).trans (ht i hi)
  change ∀ x ∈ frontier Ω, ∃ e : OpenPartialHomeomorph N ℂ, x ∈ e.source ∧
    ∀ z ∈ e.source, z ∈ Ω ↔ 0 < (e z).re
  intro x hx
  obtain ⟨J, hJs, hJne, hJcard, hJcircle, V, hVo, hxV, hV⟩ :=
    selected_chart_disc_frontier_local_one_or_two S hlo ht x hx
  have hcases : J.card = 1 ∨ J.card = 2 := by
    have hposJ := Finset.card_pos.mpr hJne
    omega
  rcases hcases with hJone | hJtwo
  · obtain ⟨i, hJi⟩ := Finset.card_eq_one.mp hJone
    have hiJ : i ∈ J := by simp [hJi]
    have his : i ∈ s := hJs hiJ
    obtain ⟨e, hxe, _, _, he⟩ := exists_surface_chart_disc_halfplane_coordinate
      (center i) x (S.radius i) (hpos i his) (htarget i his) (hJcircle i hiJ)
    let q := e.restrOpen V hVo
    refine ⟨q, ⟨hxe, hxV⟩, ?_⟩
    intro z hz
    have hVi : z ∈ Ω ↔ z ∈ B i := by simpa only [hJi, Finset.mem_singleton, exists_eq_left] using hV z hz.2
    exact hVi.trans (he z hz.1).1
  · obtain ⟨i, j, hij, hJij⟩ := Finset.card_eq_two.mp hJtwo
    have hiJ : i ∈ J := by simp [hJij]
    have hjJ : j ∈ J := by simp [hJij]
    have his := hJs hiJ
    have hjs := hJs hjJ
    have hcoords : ∃ e : OpenPartialHomeomorph N ℂ, x ∈ e.source ∧
        ∀ z ∈ e.source, z ∈ B i ∪ B j ↔ 0 < (e z).re := by
      rcases S.regularPair i his j hjs hij with hregular | hregular
      · exact exists_surface_two_chart_disc_union_halfplane_coordinate
          (center i) (center j) x (S.radius i) (S.radius j) (hpos i his) (hpos j hjs)
          (htarget i his) (htarget j hjs) (hJcircle i hiJ) (hJcircle j hjJ) hregular
      · obtain ⟨e, hxe, he⟩ := exists_surface_two_chart_disc_union_halfplane_coordinate
          (center j) (center i) x (S.radius j) (S.radius i) (hpos j hjs) (hpos i his)
          (htarget j hjs) (htarget i his) (hJcircle j hjJ) (hJcircle i hiJ) hregular
        exact ⟨e, hxe, fun z hz => by simpa only [union_comm] using he z hz⟩
    obtain ⟨e, hxe, he⟩ := hcoords
    let q := e.restrOpen V hVo
    refine ⟨q, ⟨hxe, hxV⟩, ?_⟩
    intro z hz
    have hVij : z ∈ Ω ↔ z ∈ B i ∪ B j := by
      simpa only [hJij, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, mem_union] using hV z hz.2
    exact hVij.trans (he z hz.1)

/-- The closure of the actual selected disc union, rather than an
assumed or unrelated compact set, carries a bordered surface atlas. -/
theorem selected_chart_disc_union_closure_chartedSpace
    {M N ι : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    {f : M → N} {center : ι → N} {lower upper : ι → ℝ} {s : Finset ι}
    (S : SurfaceChartCircleSelection f center lower upper s)
    (hlo : ∀ i ∈ s, 0 ≤ lower i)
    (ht : ∀ i ∈ s, closedBall (chartAt ℂ (center i) (center i)) (upper i) ⊆
      (chartAt ℂ (center i)).target) :
    let Ω := ⋃ i ∈ s, (chartAt ℂ (center i)).symm ''
      ball (chartAt ℂ (center i) (center i)) (S.radius i)
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) (closure Ω)) := by
  let Ω := ⋃ i ∈ s, (chartAt ℂ (center i)).symm ''
    ball (chartAt ℂ (center i) (center i)) (S.radius i)
  have hΩo : IsOpen Ω := isOpen_iUnion (fun i => isOpen_iUnion (fun hi =>
    (surface_chart_disc_closure_frontier (center i) (S.radius i)
      (lt_of_le_of_lt (hlo i hi) (S.bounds i hi).1)
      ((closedBall_subset_closedBall (S.bounds i hi).2.le).trans (ht i hi))).1))
  exact exists_chartedSpace_closure_of_boundary_halfplane_coordinates Ω hΩo
    (selected_chart_disc_union_boundary_halfplane_coordinates S hlo ht)

/-- Construct the actual connected compact bordered target core in the
author's finite-target-subsurface reduction. Its boundary avoids all
branch values of the proper open holomorphic surface map. No genus or
boundary-component count is assumed or concluded at this stage. -/
theorem exists_connected_compact_bordered_surface_core
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (K W : Set N) (hK : IsCompact K) (hc : IsConnected K)
    (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ Ω : Set N, IsOpen Ω ∧ IsConnected Ω ∧ K ⊆ Ω ∧
      IsCompact (closure Ω) ∧ closure Ω ⊆ W ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) (closure Ω)) ∧
      ∀ x, f x ∈ frontier Ω →
        deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨R, s, S, hR, hΩo, hΩc, hKΩ, hcompact, hclW, hunramified⟩ :=
    exists_connected_regular_finite_chart_cover f hf ho hp K W hK hc hW hKW
  refine ⟨_, hΩo, hΩc, hKΩ, hcompact, hclW, ?_, hunramified⟩
  exact selected_chart_disc_union_closure_chartedSpace S
    (fun y hy => (half_pos (hR y hy).1).le) (fun y hy => (hR y hy).2.1)

#print axioms selected_chart_disc_union_boundary_halfplane_coordinates
#print axioms selected_chart_disc_union_closure_chartedSpace
#print axioms exists_connected_compact_bordered_surface_core
end MCWDClassification
