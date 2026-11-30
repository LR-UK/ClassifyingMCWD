module
public import MCWDClassification.AnalyticComponentFrontiers
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification

/-- A flat actual frontier with a genuine exterior side occupies exactly
one of the two coordinate half-balls. The exterior condition is the regular
boundary condition p∉int(clO), not a chart or Jordan conclusion. -/
theorem one_sided_half_ball_of_flat_frontier
    {O : Set ℂ} (hO : IsOpen O) {p : ℂ} {r : ℝ} (hr : 0 < r)
    (hp : p ∈ frontier O) (hexterior : p ∉ interior (closure O))
    (hflat : ∀ w ∈ ball p r, w ∈ frontier O ↔ w.re = 0) :
    (∀ w ∈ ball p r, w ∈ O ↔ w.re < 0) ∨
      (∀ w ∈ ball p r, w ∈ O ↔ 0 < w.re) := by
  let L := ball p r ∩ {w : ℂ | w.re < 0}
  let R := ball p r ∩ {w : ℂ | 0 < w.re}
  have hLc : IsPreconnected L := ((convex_ball p r).inter (convex_halfSpace_re_lt 0)).isPreconnected
  have hRc : IsPreconnected R := ((convex_ball p r).inter (convex_halfSpace_re_gt 0)).isPreconnected
  have hfill {D : Set ℂ} (hDc : IsPreconnected D) (hDb : D ⊆ ball p r)
      (hDn : ∀ w ∈ D, w.re ≠ 0) {x : ℂ} (hxD : x ∈ D) (hxO : x ∈ O) : D ⊆ O := by
    have hav : D ⊆ (frontier O)ᶜ := fun w hw h => hDn w hw ((hflat w (hDb hw)).mp h)
    exact (hDc.subset_connectedComponentIn hxD hav).trans
      ((connectedComponentIn_compl_frontier_subset_interior O
        (hO.interior_eq.symm ▸ hxO)).trans interior_subset)
  have hboth (hl : L ⊆ O) (hright : R ⊆ O) : False := by
    have hsub : ball p r ⊆ closure O := by
      intro w hw
      rcases lt_trichotomy w.re 0 with h | h | h
      · exact subset_closure (hl ⟨hw,h⟩)
      · exact frontier_subset_closure ((hflat w hw).mpr h)
      · exact subset_closure (hright ⟨hw,h⟩)
    exact hexterior (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr)) hsub))
  have hOaxis {w : ℂ} (hw : w ∈ ball p r) (hwO : w ∈ O) : w.re ≠ 0 := by
    intro h
    exact ((hflat w hw).mpr h).2 (hO.interior_eq.symm ▸ hwO)
  by_cases hl : L ⊆ O
  · have hRnone : ∀ w ∈ R, w ∉ O := by
      intro w hw hwO
      exact hboth hl (hfill hRc inter_subset_left (fun _ hx => ne_of_gt hx.2) hw hwO)
    left
    intro w hw
    constructor
    · intro hwO
      by_contra hnot
      have hwR : w ∈ R := ⟨hw,lt_of_le_of_ne (le_of_not_gt hnot) (hOaxis hw hwO).symm⟩
      exact hRnone w hwR hwO
    · intro h
      exact hl ⟨hw,h⟩
  · have hLnone : ∀ w ∈ L, w ∉ O := by
      intro w hw hwO
      exact hl (hfill hLc inter_subset_left (fun _ hx => ne_of_lt hx.2) hw hwO)
    obtain ⟨w,hw,hwO⟩ := mem_closure_iff.mp hp.1 (ball p r) isOpen_ball (mem_ball_self hr)
    have hwR : w ∈ R := by
      refine ⟨hw,?_⟩
      have hnot : ¬ w.re < 0 := fun h => hLnone w ⟨hw,h⟩ hwO
      exact lt_of_le_of_ne (le_of_not_gt hnot) (hOaxis hw hwO).symm
    have hright : R ⊆ O := hfill hRc inter_subset_left (fun _ hx => ne_of_gt hx.2) hwR hwO
    right
    intro w hw
    constructor
    · intro hwO
      by_contra hnot
      have hwL : w ∈ L := ⟨hw,lt_of_le_of_ne (le_of_not_gt hnot) (hOaxis hw hwO)⟩
      exact hLnone w hwL hwO
    · intro h
      exact hright ⟨hw,h⟩

/-- Relate an arbitrary chosen frontier-axis coordinate to the actual
occupied side. Both the point and the original coordinate are preserved;
only its source neighbourhood is shrunk. The exterior condition can be
transported from the actual Jordan-domain open half-plane certificate. -/
theorem exists_one_sided_neighbourhood_of_frontier_axis
    {W : Set ℂ} (hW : IsOpen W) (e : OpenPartialHomeomorph ℂ ℂ) (p : ℂ)
    (hp : p ∈ e.source) (hre : (e p).re = 0)
    (hfront : ∀ w ∈ e.source, w ∈ frontier W ↔ (e w).re = 0)
    (hexterior : p ∉ interior (closure W)) :
    ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ V ⊆ e.source ∧
      ((∀ w ∈ V, w ∈ W ↔ (e w).re < 0) ∨
       (∀ w ∈ V, w ∈ W ↔ 0 < (e w).re)) := by
  let O : Set ℂ := e.target ∩ e.symm ⁻¹' W
  have hO : IsOpen O := e.symm.isOpen_inter_preimage hW
  have hImage : e.IsImage W O := by
    intro w hw
    change (e w ∈ e.target ∧ e.symm (e w) ∈ W) ↔ w ∈ W
    simp only [e.map_source hw,e.left_inv hw,true_and]
  have hpO : e p ∈ frontier O := (hImage.frontier.apply_mem_iff hp).mpr ((hfront p hp).mpr hre)
  have hnotO : e p ∉ interior (closure O) := fun h => hexterior
    ((hImage.closure.interior.apply_mem_iff hp).mp h)
  obtain ⟨r,hr,hrT⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  have hflat : ∀ w ∈ ball (e p) r, w ∈ frontier O ↔ w.re = 0 := by
    intro w hw
    have hwt := hrT hw
    have hh := (hImage.frontier.symm_apply_mem_iff hwt).symm
    exact hh.trans ((hfront (e.symm w) (e.map_target hwt)).trans (by rw [e.right_inv hwt]))
  obtain hleft | hright := one_sided_half_ball_of_flat_frontier hO hr hpO hnotO hflat
  · refine ⟨e.source ∩ e ⁻¹' ball (e p) r,e.isOpen_inter_preimage isOpen_ball,
      ⟨hp,mem_ball_self hr⟩,inter_subset_left,Or.inl ?_⟩
    intro w hw
    exact (hImage.apply_mem_iff hw.1).symm.trans (hleft (e w) hw.2)
  · refine ⟨e.source ∩ e ⁻¹' ball (e p) r,e.isOpen_inter_preimage isOpen_ball,
      ⟨hp,mem_ball_self hr⟩,inter_subset_left,Or.inr ?_⟩
    intro w hw
    exact (hImage.apply_mem_iff hw.1).symm.trans (hright (e w) hw.2)

end MCWDClassification

