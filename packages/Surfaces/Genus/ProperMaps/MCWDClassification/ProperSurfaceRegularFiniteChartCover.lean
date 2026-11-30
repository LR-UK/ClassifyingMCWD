module
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import MCWDClassification.ProperSurfaceFiniteChartCircleFamily

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A compact connected target set is contained in a connected finite
union of actual chart discs with relatively compact closure inside the
prescribed open set. The circles are selected with regular pairwise
crossings, no triple points and no branch values. The compact bordered
atlas on the closure is a subsequent construction, not an assumption. -/
theorem exists_connected_regular_finite_chart_cover
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (K W : Set N) (hK : IsCompact K) (hc : IsConnected K)
    (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ (R : K → ℝ) (s : Finset K)
      (S : SurfaceChartCircleSelection f (fun y : K => y.val) (fun y => R y / 2) R s),
      (∀ y ∈ s, 0 < R y ∧
        closedBall (chartAt ℂ y.val y.val) (R y) ⊆ (chartAt ℂ y.val).target ∧
        (chartAt ℂ y.val).symm '' closedBall (chartAt ℂ y.val y.val) (R y) ⊆ W) ∧
      let Ω := ⋃ y ∈ s, (chartAt ℂ y.val).symm '' ball (chartAt ℂ y.val y.val) (S.radius y)
      IsOpen Ω ∧ IsConnected Ω ∧ K ⊆ Ω ∧ IsCompact (closure Ω) ∧
        closure Ω ⊆ W ∧
        ∀ x, f x ∈ frontier Ω →
          deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
  classical
  have hchoice (y : K) :
      ∃ R : ℝ, 0 < R ∧ closedBall (chartAt ℂ y.val y.val) R ⊆ (chartAt ℂ y.val).target ∧
        (chartAt ℂ y.val).symm '' closedBall (chartAt ℂ y.val y.val) R ⊆ W := by
    obtain ⟨R, hR, ht, hRW, _⟩ :=
      exists_small_regular_surface_chart_disc f hf ho hp y.val W hW (hKW y.property)
    exact ⟨R, hR, ht, hRW⟩
  choose R hR ht hRW using hchoice
  let B₀ (y : K) := (chartAt ℂ y.val).symm '' ball (chartAt ℂ y.val y.val) (R y / 2)
  have hB₀ (y : K) : IsOpen (B₀ y) :=
    (surface_chart_disc_closure_frontier y.val (R y / 2) (half_pos (hR y))
      ((closedBall_subset_closedBall (half_le_self (hR y).le)).trans (ht y))).1
  have hyB₀ (y : K) : y.val ∈ B₀ y :=
    (surface_chart_disc_closure_frontier y.val (R y / 2) (half_pos (hR y))
      ((closedBall_subset_closedBall (half_le_self (hR y).le)).trans (ht y))).2.1
  have hcover : K ⊆ ⋃ y : K, B₀ y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hyB₀ ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover B₀ hB₀ hcover
  obtain ⟨S⟩ := exists_surfaceChartCircleSelection f hf ho hp (fun y : K => y.val)
    (fun y => R y / 2) R (fun y => (half_pos (hR y)).le)
    (fun y => half_lt_self (hR y)) ht s
  let B (y : K) := (chartAt ℂ y.val).symm '' ball (chartAt ℂ y.val y.val) (S.radius y)
  let Ω := ⋃ y ∈ s, B y
  have hpos (y : K) (hy : y ∈ s) : 0 < S.radius y :=
    lt_trans (half_pos (hR y)) (S.bounds y hy).1
  have htarget (y : K) (hy : y ∈ s) :
      closedBall (chartAt ℂ y.val y.val) (S.radius y) ⊆ (chartAt ℂ y.val).target :=
    (closedBall_subset_closedBall (S.bounds y hy).2.le).trans (ht y)
  have hBo (y : K) (hy : y ∈ s) : IsOpen (B y) :=
    (surface_chart_disc_closure_frontier y.val (S.radius y) (hpos y hy) (htarget y hy)).1
  have hyB (y : K) (hy : y ∈ s) : y.val ∈ B y :=
    (surface_chart_disc_closure_frontier y.val (S.radius y) (hpos y hy) (htarget y hy)).2.1
  have hBc (y : K) (hy : y ∈ s) : IsCompact (closure (B y)) :=
    (surface_chart_disc_closure_frontier y.val (S.radius y) (hpos y hy) (htarget y hy)).2.2.2.1
  have hBW (y : K) (hy : y ∈ s) : closure (B y) ⊆ W := by
    rw [(surface_chart_disc_closure_frontier y.val (S.radius y) (hpos y hy) (htarget y hy)).2.2.1]
    exact (image_mono (closedBall_subset_closedBall (S.bounds y hy).2.le)).trans (hRW y)
  have hKB : K ⊆ Ω := by
    intro z hz
    obtain ⟨y, hys, hzy⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion₂.mpr ⟨y, hys,
      image_mono (ball_subset_ball (S.bounds y hys).1.le) hzy⟩
  have hBΩ (y : K) (hy : y ∈ s) : B y ⊆ Ω :=
    fun _ hz => mem_iUnion₂.mpr ⟨y, hy, hz⟩
  have hBpre (y : K) (hy : y ∈ s) : IsPreconnected (B y) :=
    (convex_ball (chartAt ℂ y.val y.val) (S.radius y)).isPreconnected.image
      (chartAt ℂ y.val).symm
      ((chartAt ℂ y.val).continuousOn_symm.mono
        (ball_subset_closedBall.trans (htarget y hy)))
  obtain ⟨a, ha⟩ := hc.nonempty
  have hKcomp : K ⊆ connectedComponentIn Ω a :=
    hc.isPreconnected.subset_connectedComponentIn ha hKB
  have hΩcomp : Ω ⊆ connectedComponentIn Ω a := by
    intro z hz
    obtain ⟨y, hys, hzy⟩ := mem_iUnion₂.mp hz
    have hpart := (hBpre y hys).subset_connectedComponentIn (hyB y hys) (hBΩ y hys)
    rw [← connectedComponentIn_eq (hKcomp y.property)] at hpart
    exact hpart hzy
  have hΩconn : IsConnected Ω := by
    refine ⟨⟨a, hKB ha⟩, ?_⟩
    have heq : Ω = connectedComponentIn Ω a :=
      hΩcomp.antisymm (connectedComponentIn_subset _ _)
    exact heq.symm ▸ isPreconnected_connectedComponentIn
  have hcl : closure Ω = ⋃ y ∈ s, closure (B y) := s.closure_biUnion B
  refine ⟨R, s, S, fun y hy => ⟨hR y, ht y, hRW y⟩,
    isOpen_iUnion (fun y => isOpen_iUnion (fun hy => hBo y hy)),
    hΩconn, hKB, ?_, ?_, ?_⟩
  · rw [hcl]
    exact s.isCompact_biUnion hBc
  · rw [hcl]
    exact iUnion₂_subset hBW
  · intro x hx
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (s.frontier_biUnion_subset B hx)
    apply S.unramified y hys x
    rw [(surface_chart_disc_closure_frontier y.val (S.radius y) (hpos y hys)
      (htarget y hys)).2.2.2.2.1] at hxy
    exact hxy

#print axioms exists_connected_regular_finite_chart_cover
end MCWDClassification
