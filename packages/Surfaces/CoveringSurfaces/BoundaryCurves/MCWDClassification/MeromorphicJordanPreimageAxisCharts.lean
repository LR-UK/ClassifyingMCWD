module
public import MCWDClassification.JordanCurveAxisCharts
public import MCWDClassification.NoncriticalTopologicalAxisPullbacks
public import MCWDClassification.MeromorphicPolygonalCriticalRadii
public import MCWDClassification.RadialCutAnalyticFrontiers

@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The actual full compact-target Fatou preimage has an ambient axis chart
at EVERY frontier point, including target-corner preimages. No properness
or exclusion of polygon vertices is assumed. -/
theorem forwardComponent_compact_jordan_preimage_frontier_axis_chart
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    {p : ℂ} (hp : p ∈ frontier
      ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      ∀ w ∈ e.source, w ∈ frontier
        ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ↔ (e w).re = 0 := by
  have hFW := f.forwardComponent_compact_target_preimage_frontier hn hz n Ω hΩ hΩk hΩV
  have hpU : p ∈ (f.forwardComponent z n : Set ℂ) ∩
      f.representative ⁻¹' frontier Ω := hFW ▸ hp
  have hd : deriv f.representative p ≠ 0 := by
    intro hd
    exact disjoint_left.mp havoid hpU.2 ⟨p,⟨hpU.1,hd⟩,rfl⟩
  have hreg : (f.forwardComponent z n : Set ℂ) ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  obtain ⟨q,hpq,hzero,haxis⟩ := MCWDClassification.exists_finite_jordan_family_axis_coordinate
    s hJ hdis (hfront ▸ hpU.2)
  obtain ⟨e,hpe,hze,heaxis⟩ := MCWDClassification.exists_axis_coordinate_restricted_preimage_noncritical
    (f.forwardComponent z n).isOpen (f.analyticOnNhd_regularSet.mono hreg)
    hpU.1 hd q hpq hzero (by simpa only [←hfront] using haxis)
  refine ⟨e,hpe,hze,?_⟩
  intro w hw
  rw [hFW]
  exact heaxis w hw

/-- For actual radial-cut component frontiers, ALL target-corner preimages
are now covered. Only intersections with the cutting circle are excluded
from this topological chart conclusion. -/
theorem forwardComponent_radial_cut_frontier_axis_chart_off_circle
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) (R : ℝ) {p : ℂ}
    (hp : p ∈ frontier (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a))
    (hpS : p ∉ sphere (0 : ℂ) R) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      ∀ w ∈ e.source, w ∈ frontier (connectedComponentIn
        (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a)
        ↔ (e w).re = 0 := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hpcl : p ∈ closure C := frontier_subset_closure hp
  have hpclW : p ∈ closure W :=
    closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_left) hpcl
  have hpclB : p ∈ closedBall (0 : ℂ) R :=
    closure_minimal ((connectedComponentIn_subset _ _).trans
      (inter_subset_right.trans ball_subset_closedBall)) isClosed_closedBall hpcl
  have hpB : p ∈ ball (0 : ℂ) R := by
    rcases lt_or_eq_of_le (mem_closedBall.mp hpclB) with hlt | heq
    · exact hlt
    · exact (hpS (mem_sphere.mpr heq)).elim
  have hpW : p ∉ W := by
    intro h
    exact hpS (MCWDClassification.bolsch_radial_cut_relative_frontier_subset_sphere hW a 0 R ⟨hp,h⟩)
  have hpf : p ∈ frontier W := by
    rw [hW.frontier_eq]
    exact ⟨hpclW,hpW⟩
  obtain ⟨e,hpe,hzero,haxis⟩ :=
    f.forwardComponent_compact_jordan_preimage_frontier_axis_chart hn hz n hΩ hΩk hΩV
      s hJ hdis hfront havoid hpf
  obtain ⟨q,hpq,hqz,hqaxis⟩ := MCWDClassification.exists_axis_coordinate_frontier_inter_open
    isOpen_ball hpB e hpe hzero haxis
  exact MCWDClassification.exists_axis_coordinate_frontier_connectedComponentIn
    (hW.inter isOpen_ball) a hp q hpq hqz hqaxis

end WanderingDynamics.PlaneMeromorphicMap
