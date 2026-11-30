module
public import MCWDClassification.AnalyticArcRealCharts

@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- An actual ambient axis coordinate restricts to any set with the same
local germ. No analytic smoothness is asserted at a polygon corner. -/
theorem exists_axis_coordinate_of_eventually_eq
    {S T : Set ℂ} {p : ℂ} (e : OpenPartialHomeomorph ℂ ℂ)
    (hp : p ∈ e.source) (hzero : e p = 0)
    (haxis : ∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0)
    (hgerm : ∀ᶠ w in 𝓝 p, w ∈ S ↔ w ∈ T) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ, p ∈ c.source ∧ c p = 0 ∧
      ∀ w ∈ c.source, w ∈ T ↔ (c w).re = 0 := by
  obtain ⟨V,hV,hVo,hpV⟩ := mem_nhds_iff.mp hgerm
  let c := (OpenPartialHomeomorph.ofSet V hVo).trans e
  refine ⟨c,⟨hpV,hp⟩,hzero,?_⟩
  intro w hw
  exact (hV hw.1).symm.trans (haxis w hw.2)

/-- Actual topological axis coordinates give two-sided plaques, just as
analytic coordinates do. This forgets smoothness and retains the SAME set. -/
theorem nonempty_twoSidedCurvePlaque_of_axis_coordinate
    {S : Set ℂ} {p : ℂ} (e : OpenPartialHomeomorph ℂ ℂ)
    (hp : p ∈ e.source) (hzero : e p = 0)
    (haxis : ∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0) :
    Nonempty (TwoSidedCurvePlaque S p) := by
  let R := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
  let q := e.trans R.toOpenPartialHomeomorph
  have hpq : p ∈ q.source := ⟨hp,mem_univ _⟩
  apply nonempty_twoSidedCurvePlaque_of_coordinate q S p hpq
  intro w hw
  change w ∈ S ↔ (Complex.I*e w).im = (Complex.I*e p).im
  simpa [Complex.mul_im,hzero] using haxis w hw.1

/-- A topological chart on the frontier of an open set is also an actual
chart on the frontier of each component that approaches that point. -/
theorem exists_axis_coordinate_frontier_connectedComponentIn
    {F : Set ℂ} (hF : IsOpen F) (a : ℂ) {p : ℂ}
    (hp : p ∈ frontier (connectedComponentIn F a))
    (e : OpenPartialHomeomorph ℂ ℂ) (hpe : p ∈ e.source) (hzero : e p = 0)
    (haxis : ∀ w ∈ e.source, w ∈ frontier F ↔ (e w).re = 0) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ, p ∈ c.source ∧ c p = 0 ∧
      ∀ w ∈ c.source, w ∈ frontier (connectedComponentIn F a) ↔ (c w).re = 0 := by
  have hnon : (connectedComponentIn F a).Nonempty := by
    by_contra hn
    have he : connectedComponentIn F a = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp [he] at hp
  have ha := connectedComponentIn_nonempty_iff.mp hnon
  have heq := connectedComponentIn_open_eq_compl_frontier hF ha
  have hsub : frontier (connectedComponentIn F a) ⊆ frontier F := by
    rw [heq]
    exact frontier_component_compl_subset isClosed_frontier a
  obtain ⟨P⟩ := nonempty_twoSidedCurvePlaque_of_axis_coordinate e hpe hzero haxis
  have hpD : p ∈ frontier (connectedComponentIn (frontier F)ᶜ a) := heq ▸ hp
  have hprop := P.frontier_propagates isClosed_frontier hpD
  rw [←heq] at hprop
  apply exists_axis_coordinate_of_eventually_eq e hpe hzero haxis
  filter_upwards [P.neighborhood_open.mem_nhds P.mem_neighborhood] with w hw
  exact ⟨fun h => hprop ⟨h,hw⟩,fun h => hsub h⟩

/-- Intersecting with an open neighbourhood preserves an actual ambient
axis chart of the frontier. -/
theorem exists_axis_coordinate_frontier_inter_open
    {F V : Set ℂ} {p : ℂ} (hV : IsOpen V) (hpV : p ∈ V)
    (e : OpenPartialHomeomorph ℂ ℂ) (hp : p ∈ e.source) (hzero : e p = 0)
    (haxis : ∀ w ∈ e.source, w ∈ frontier F ↔ (e w).re = 0) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ, p ∈ c.source ∧ c p = 0 ∧
      ∀ w ∈ c.source, w ∈ frontier (F ∩ V) ↔ (c w).re = 0 := by
  apply exists_axis_coordinate_of_eventually_eq e hp hzero haxis
  filter_upwards [hV.mem_nhds hpV] with q hqV
  have h := Set.ext_iff.mp (frontier_inter_open_inter (s := F) hV) q
  simpa only [mem_inter_iff, hqV, and_true] using h.symm

end MCWDClassification
